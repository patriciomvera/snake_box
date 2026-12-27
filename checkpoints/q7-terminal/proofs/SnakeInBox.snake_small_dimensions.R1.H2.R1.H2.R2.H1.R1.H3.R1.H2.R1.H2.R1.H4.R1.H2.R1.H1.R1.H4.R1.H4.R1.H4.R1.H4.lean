import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 11545744547843) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699)))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 7527046280383705464964) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 18143082815497) (.fork (leaf 44531361882121) (leaf 44532435656717)))) (.fork (.fork (leaf 44532435656713) (leaf 82209907429036952849072140)) (.fork (leaf 114908697059469) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 99516071190675))))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 7822230218758660702340)))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 47830836371475))))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 18143619751945)) (.fork (leaf 48930482233365) (leaf 48930482233353))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 101715631349911) (.fork (leaf 101715094462601) (leaf 119309428007063)))) (.fork (.fork (leaf 101715631349909) (leaf 101715094446217)) (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (leaf 85232590957989897477251082) (leaf 87421711769747)) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611))))) (.fork (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (leaf 1286173) (leaf 18143888187405)) (.fork (leaf 51129505521685) (.fork (leaf 51129505521677) (leaf 88521223397525)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 103914654638229)) (.fork (leaf 121508719763613) (.fork (leaf 103914386137229) (leaf 121506572181645))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52229017165851) (.fork (leaf 52228882915343) (leaf 52228882882575)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 106113677910173) (.fork (leaf 123705863954589) (leaf 106113677910169)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 98417499201667) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (leaf 29139809902627) (leaf 55528088969251)) (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526040113556504708)) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 56628003282983)))) (.fork (.fork (leaf 56628540153895) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (leaf 1384489) (leaf 57728185999397)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 97318121824393) (.fork (leaf 101716168335497) (leaf 128105521160359)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (.fork (leaf 33538393350181) (leaf 59926672416805)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 61027123585067)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403519221931) (.fork (leaf 97318524477583) (leaf 96218744414351)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416622121)) (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 106114751783057) (.fork (leaf 132503030849681) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)) (.fork (leaf 8855301943827497320592) (.fork (leaf 8855301943827363070096) (leaf 63225610018867)))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133603213615283)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 101716973740181)))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 134702859460773) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (leaf 105015777091735) (leaf 135802505339063)) (.fork (leaf 101717107859607) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 31339772813353) (leaf 35737953558569)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 9150449853405299277976)))) (.fork (.fork (leaf 1531963) (leaf 105016045559979)) (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 105015911211163))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 68723570860085)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 106115557187765) (leaf 106115557187741)) (.fork (leaf 139101174472891) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (leaf 103916399599773) (leaf 139100906021021)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 139100905971869) (leaf 1564735)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 105015911309487)))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866527) (leaf 105015642808479)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 1581121) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 141300197744829))))) (.fork (.fork (.fork (leaf 141300197728441) (leaf 141300197728433)) (.fork (leaf 141300197695649) (.fork (leaf 7121298999747529801888) (leaf 1613893)))) (.fork (.fork (leaf 55531042054213) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 48933703852103))))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128107668906183)))))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 7181279307) (leaf 5167996939)) (.fork (leaf 6107521035) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987)))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 1712209) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605092909203) (leaf 133605361344659)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 51132995625029)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 117112149942421) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 119311441748167) (leaf 135804250415303)))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150562459341049888920)))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955)))))) (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725718605909) (leaf 68725718605853)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977949) (leaf 139103053766869)))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 9371950412022486253726)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332555735073) (.fork (leaf 141302345490653) (leaf 141302345490649)))) (.fork (.fork (leaf 141302345490593) (leaf 141302345474265)) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345441489))))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 8302034753247350751392) (.fork (leaf 1859683) (leaf 63228831637603)))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435250403) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 57731139264581) (leaf 107598678076773038304280644)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 134706081112293) (.fork (leaf 130307766132901) (leaf 134705812644037)))) (.fork (.fork (leaf 134705812644005) (leaf 128108474179749)) (.fork (leaf 134706081079493) (.fork (leaf 134706081079461) (leaf 130307497435301)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 132506789404901)))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104127639781)))) (.fork (.fork (leaf 130307900350637) (leaf 132507057823949)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 9298240007368016167084)))))) (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 110621361574202983892762670) (leaf 140203773485287))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695729)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 114)))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679219))))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))))) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 136905775538359) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 141303956054201) (leaf 9187586568371679461560)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224719037) (leaf 141304224653501)))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358887647) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304359002361) (.fork (leaf 141304359002337) (leaf 141304359002305))))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (.fork (leaf 141304358772929) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 9482770506747171700928) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3211529)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244301) (.fork (leaf 3244303) (leaf 3457297)))) (.fork (.fork (leaf 3358995) (leaf 3391763)) (.fork (leaf 3178773) (.fork (leaf 3195157) (leaf 3227925))))) (.fork (.fork (.fork (leaf 3277077) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (leaf 3277083) (leaf 3162407)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3309863)))))) (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3522857)))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (.fork (leaf 3457327) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3211583)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244351) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3227973))))) (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3244369)))) (.fork (.fork (leaf 3391829) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3490135) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3211609) (leaf 3277145)) (.fork (leaf 3178845) (.fork (leaf 3244381) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3211631) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))) (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3473791) (leaf 67)))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12885426183))))) (.fork (.fork (.fork (leaf 12886007872) (leaf 1695751)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 1695755) (leaf 1695883)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136)))))) (.fork (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 125354526933016) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 105563719991326))))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 136350046027806)))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677589550)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (leaf 105565196386356)) (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12885549120)))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 125357211287616) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) (.fork (.fork (.fork (.fork (leaf 139650862661696) (leaf 14228774996)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16643981391)))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 45] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 29, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩,⟨(m.upC 36 0 [44, 4] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 57] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 33] (by decide)),⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 47, 31] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 1 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 9 1 (by decide)),(m.bitC 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 18 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 30 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 45 2 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,9395408898,5100507139,9395474436,5100638213,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,28589718409232,46181904453649,46182978195474,151736094461971,81369497767956,151738241945621,151742536912918,310099059052567,327691245096984,362875617185817,433244361363482,327692318838811,362876690927644,433245435105309,362878838411294,433247582588959,433251877556256,332092513292323,340888606314532,464033908625446,340889143185447,464034445496360,393666775060521,464035519238186,85771840229419,94567933251628,94568470122541,367281180872750,376077273894959,499222576205872,376077810765873,393669996810290,499224186818611,27651248180,19596021813,23354118198,27649085495,55572729913,57720213562,62015180859,53959954492,57720410173,62015377470,62015639615,57718050880,62013018177,178140481753155,230917039886404,195734815412293,230919187501126,178140479787079,230921334984776,195732665831497,459649822396490,477242008440907,442056560644173,459649820430414,512430675628111,477242006474832,512426378563665,28725121106,20669894739,24427991124,398961164933269543421546582,55572861015,58794086488,63089053785,55033827418,58794152027,63089119324,63089512541,63086891102,34536232497912903700576,178141555495009,204530908565602,178141553660003,169343313154148,239718501879909,204529832726630,459650896138343,521224621297768,459650894303337,486039175204970,521223547293803,450852653797484,521227842523245,486039173369966,521223545458799,21745864817,25503961203,29798928501,21206896759,56109797497,59867893883,64162861181,55570829439,32174977212080062009472,208931102888065,477245766996098,543217001664643,477245765030020,490439906529413,472846644777094,543218612277383,490439904563336,543216462696585,208932176760970,486042933760139,486042931925132,490440980271245,481642737930382,34536448719079703908495,244119770468496,230925091967121,244119231500434,512434434576531,525629111111828,543221297156245,512434432610454,525628574109847,508035312357528,543222907768985,525628572143770,244120844341403,239722258862236,244120305373341,525630184984734,521231601340575,521231599505568,525629647851681,525629646016674,516831405510819,552017925083300,31947657381,33021399206,31410196647,31408623784,33021464745,31947067562,31946543275,31945494700,33020809389,33020285102,33019236527,26577834160,26576785585,22281818290,66311590067,67385331892,65774129333,65773605046,65772556471,67385397432,66311000249,66310475962,66309427387,67384742076,67384217789,67383169214,60941766847,60940718272,56645750977,302267762492004626020765890,274910391472323,266113224184004,266113223659717,266113222611142,274909317206215,274909316681928,274909315633353,257312835670218,257312834621643,257308539654348,547622564827341,547622564303054,547622563254479,556418657849552,556418657325265,556418656276690,538822176313555,538822175264980,538817880297685,279308438048982,266113761120471,266113760596184,279307900653785,279307900129498,547623100190939,560817240772828,560817239724253,543220758712542,543216463745247,279309511921888,274910928015585,274910927491298,274910926442723,279308974002404,560818852565221,556420268658918,556420268134631,556420267086056,560818315170025,560818314645738,560818313597163,552017925607660,552013630640365,218839483159155665702949104,4107749085576597746,30507002302834934255472677865918707,2317670402008590994683928187126,275657520292919820109484279,295012731564574974149791993,196734912055399041382967610202922291451,2416686261896018120986900336892,2505885644570463920013420826877,305884946454854524398768389,218841106616742743149580552,2476109802223759500190707257609,2476109802223759511185823535371,275658258667057333818495245,295005647204103767823323408,3367337155829698736959615799574,25962752021863695240977312612389143,311907879299243541086212377,23909610725211147211034,2416152860,4026765598,6174249247,10469216544,36780085538,38390698276,40538181926,44833149224,3490025770,4026896684,7248122158,11543089456,37853958450,38390829364,41612054838,45907022136,120960507810105,129756600832314,116561923903803,116561923379516,402469848453437,411265941475646,398071264547135,398071264022848,411266478346561,402469311058242,402469310533955,411265404080452,411265403556165,391704363136410020340699462,391706724319651455163306311,31289353326164871090504,394124871286943072905269577,33945864629959086248266,191337842970955,472847183614284,481643276636493,468448598135118,472846644646223,481642737668432,226526510551377,235322603573586,222127925072211,508035851194708,516831944216917,503637265715542,2525699939344351588937154597209,25962752079892577304348280902127963,101210296669,26714110299565811962207,257527913381994995692802401,2079965361398734984301899256163,276870726549865660946780517,104431063398,19797899952565706490440786109403497,111947714922,86177911148,110876397933,3050432971794649084212494340462,139587144321126226558567657786004550357399794487663,3733767402735228284338795843955,114094936436,4209126706414113260082641113461,461828554846805744978694519,473913975381508598435877240,2476177510334555939557612818809,494455678061052546466845051,115708039548,3723878398829110705291095970173,295012731600610359648588166,2060145022143449308805405741447,117296390357397353511685126152612004619517305622920,2476152119350389026202514690441,2476152119350389026210031047050,2139382855178826834701491671435,113021456780,82956423565,102822875534,7356691043136901280877927794681389498147117191735974957458,116243075475,301056917940763964056211861,2060145021258005580073207730582,291385511383846930658562458,228513546299462681098326428,461828554846805749273661854,295010370147117758516138400,85080409585223917500413821525277938081,278084965896596592349352355,19797493857452180284986300823703976,3268312835528038054057002471850,3060342529211794655077981491627,102823137709,102286266798,113023685039,2436495720376259463441191375280,297423793991242605182685617,28042366043830084112819,229723062631056051436032436,30550979072081988686263,33208120860016988361144,102284431801,3773395991840173693419877044666,696981374102783336584288512231770890441147,30551231273664879989182,2466273990020326973536880857536,110337495489,478750269027835068952154562,304682514663746579754258883,484784271504135513069195717,3819501137640591815,27894846077250054394313,696981373615926277934134157719443315626442,27894305440766277947852,295004909280271238586569167,301050571450086497807700432,27894846077233947873746,308304126367774272855937491,2525627403204806843238224007636,2198811231504886504404969624021,27747218134252147839447,3783299521305122794240196153816,2466236504464184582819367490015,470287788290532664729211361,1812540086078109516275227169250,105505984995,8600633083084023788327799076557285,470277161668759962972721638,67797605706495997883648211980384342506,301055294375075096216506861,302266286590364541470970351,102283776496,680645826161727554313344698854611398824434,24015571433298488652639064568369651,233350725533615477018628597,302266581756288517379789302,461828407236833154376339959,3763492480381354750471275680248,308312980858972846821282298,111948763643,302259497323744320362975740,301056475002715806500065790,301058541308290038167736831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1771308887122363214381695080348549031587532051960429910876828306850820619239989979697950890700463395010697254670054704338343952185428019430703088409378475272166678811841791659755145246333858413331759088975788441512161449309074175801368009584534595921477817938279107088307568227415099110916137871494390099709576066325330991459790050588496334581819105163271923327991309691419486979823394634934949460730431915791789589020178138237761484751842152991936315012319248971976306116391493490506158154209454983647149898920820003011476062626788002433103067514931570946225091297332095529053300912433770434595284384829867832151178882557913567493468734234789717785402374573605054468343729915829520269973714450663352662017656288643144575906792624677583582723288426192924458533522248713592593796561638655418087361244136141226011149448699209639697707079552841605980875046717792093139265819319834091059910621579621161842914167237298105237913378677322317778611224261419325911280124333526974874120301128798787168197160697837304852544559270103045467278883397212294757724055632345074354613788432738297095897565147631203666842500727837256166358183296997920161518402893861902166115788043976692569544020929020044982301255674849817578064878132525254309586577501671153112278464610198893179005949603687297011476999720954130667576662163354747491916070723717267910541774815589284708971410699374760849339099940548028206437949971011165871575621438682144512711921625678428031578412212772371133475787662562060588632673968975274921605565282982132416033217728959535674366815653490540323926680967760124605125365278327216350847729569996548174146123256689600517955394609820294604669041279279198351228911983897612077604670960158858446260131536220226945545741014791296626646313297825631912504488856545073923249809713810303465963086159773574775803194947954337039306831611559438299346245026509254575911599051748356143339057633908023407649844613072349635427514833390212033504780998626847535015217979714505221218878142703525301926283636828411979633226089642385455262280656859465345229818663153613086921342999624313985906942927164552382209991567619098559376754088256956832942958089801770117094594549260029351367742069839634526565207174094361979379262122956390277253000530165336535875761660512114317668960621416449198570880393426051166554280427639140366625853685126706510871072282691742500192176342654898686594251270291207324320605072572703432378246694490300000077878905643191030428122280514808967866133222114826430629315432808584574934826908068217541523155929584107640211366347130197429580738976707441839979194609148302449457294445209790223114828978773299972050234562947108536873565274522300513822299500016308678115703278697757660246614577381018988978213167360026916815227875607344163941143635898451318046059873075424041920828411021512949670178458202248607140024125257895709116316947319486789469617521993485356628941267428940307777586284428656197561625878058605518987085520598763640316317693043516188231988013279132449890415279823361031562373496099201559339100282172616224724293368788308539367407678246115679162630815980039951321521125350052238465372976785575889134708353774260567920875830286912722643104148418807812403216346663258532336816141590515408805221700755184960798305203792768613439479007305063176121050141951829353968007965497514341333610553385872951566663462557455182618634845142936984056127833099234906879402954671528872520818772115772393758842194285322542679496739785695077157804353429132392019302620127057813849431724122386243749363935152395898012897798617065462757367313774968808256463871443134933174656543982901164858889260771631655839578714802524088501605319465495950978661392036369896923192138348560358533844646061289116235081376102702268472872421401419519569672036434199355585440032990742856983827918964423799576795168740715687778675182033490453152163987588799495030533448414259612908038506533913022785863137193818083584906620148908455976436317041856015482459800770633611669936904022981493306076108348557614797243970238316834280676736963666967778231155616155637522418122884002430040815215187172723661373442140296367548910209121213308014121733663750272817705939829939205204932096234015111666881071099186569548012255185831152660627747959721718635365183502083806733640235168184713962600967098039136016036540171625195045276380944232111242533327781323940274405891400159882228044097180593662459906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102286004738,106577957379,111950074372,102284038663,3773381483992414502928971338248,3525797111177821447951515521545,37634727005355653272074,301050276302176920407773711,114095002128,37339687195366940021266,116242289171,299846811385288063056613908,3723878399419406515654096589333,1881880445346907620353327534614,33208120860027728302615,299841498110505285383361048,308304126367774272855413273,299841498110505284307391002,37930991895589754737181,302259054529800367040696864,297430878405763610013012513,3050428136091370625695795515941,24339961183164980636176186984206887,2436495720376259463441191572008,2466273982050450724810612576809,36749283289814641971756,1355828521284892002967007269873095306056237,302259202175839138057359919,308303240906033336071000625,37634654943360616010291,114094805556,101209903669,295011697718145550341771830,696981374102783336584288512231770889916984,3763492480381408740881655829049,302266581756288516842918458,33650104160455031427644,2476152119350389026202514788926,36602664210315653419584,101212262977,29856974740725743986936139547644482,29856974740725743986936144111047235,696982703330798953933988280747377105998408,30830530399284500837764638853993033,5397395638355251557166957296275062692178432586,308312391481982579375968843,301058836456188620449813069,84416119848346442007584596206913098322,4594126867935236698,24989077542822864908519858592584283,3773395991840173693417729036892,70456386216624323759461067773664432772,30551177281039104840326,372358007887384040822149771,388074043542374220093330060,43204940494870398008804077117526119053,297423351269384840449135249,461828554846790351815905939,3050356800613450082208637424277,37635916008439206875801,30992789678531565876414272769594010,30992789678531565930457468298039963,116242420380,479948568225676996370371230,301058541254246842370396833,3733781910583041524623105069758,16795578380566678380604088841638626,297423793991242607867564781,250275687080264684822008562,101210690291,24989077512599129068293976579412758,250275244286140389312664343,479958604479581744309408561,400169500385016218778800946,70457359891139638563532955323616924469,110873776962,86177715011,301055737186998254549373765,696975387951878086046353748768250269406035,631607277945756658586032111525664624612181,11463808186156088590796539611170890638135956375,3733781910583005487027845075864,3050424501049680358194627777434,116242682779,3773381483992360453135567295390,1911609144309554032844085171104,30551285376234841641890,1938453072505124126963317885607733932200867,696982703574227489305465605738508566008747,30830530399284500837764636974945197,2069054381149924479160080175715860891472814,10304662541229516724192954207572917,308312981777792938081489900,37635861965243678430190,1911609144309572047243131655151,30506011848043778176258150432543728,302259497341767518455141361,769332279674993782611983029019381993311854926274794483,3733752895034952956850416653300,30506011848043778176258149627237365,3783299521304960605267365434359,295005647204108173386585080,114097165305,4209150892753042071183292896250,29856974740725743986936139279012860,201914964208226052352381949,2047375332365407694500056957029573159162878,2276058375216236191106173731294324200707071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 99838855441733496720018530345113437853265546996945684737940794214379701856724674959650080079325216408725899267727417161491840468364779247531140453072334575437697778215050908231969283383872126423362493635011539048637054203140876871860897602665245721067678889983574161845657746994404344586877304755721315397365337185750104841296606440693519247852571920417151518494317053028336291018349525120708218140401087855784838239192772344201091451070456854815105335126493205927288102402582977151890687167307219822179891689045021233856934957675174290619782280454945115764429815374369423056294297630337348347664590067897517497670152860545651199420151002379188409641964657713764684560772628274244405438933564252753736822190901274087019439750571852214390723471463099923911542049625415113783714992330787172837536226336554586404266276892623784409816540557827138395704787760044298984764786455434497834479617808358938680092359382022865089381234257801654472955796309737521097630722513678259589053179758980096868492785178521156722931571746499918351623486173551440992584134997274303309525758203394466668746816372338495762693037994244157279696858205879122389267669133816408773109881232867480119753106800828672756921223126929250998950315153459096714900572727198649953467258164391298962351474215096377389348694145804799928021795269108566474798117294069330374705752238782647738027393102134700588377408103587629708519717123361356077134657487042285452443897350495479208284942173053296032204135887339729685428419559199444586347971289464205566067117108526424069194350848933002803034539394656189899248767204958745591308331085676691496895869172174830201539649022458624392726703383844019798471532381576442004015166922262978133638070212182634978804711986643396530945766220028070210625531289683063165501713340911664671497190436837440265015116421774122861235406501034286696896946983232738307664821263789887495035243668608618200468624446724773024807587334904698945693472456373826753682924509110378889837210334795577804835715723305890231543130838913640204808064215722333977908620948343017940345483191806604594593965352581162869060419330578421757291498346020591372439887939969925226866150343991855633960227789986482251516862552963396983289671605196271230956183056851171998363312140471794107111506483077974378093309780821221405003292215331108756897807328828727502726657423449836614571385488397177727263043829670568318593178797093283154120059704405548670670607103425024671912743688744901270027771054126574508394488474388783243866971812852144547061040413105549048222441969329806712320198564477384023009735455596566381892897555698597899831322983956338412712649760309124435119493108782940697969503209067033165508077889253899234091599179910008704917540843199214078026703588214643236403112168711927082472855727261168935925503103819446135074224854795933774088657387714149675250606654065966112850758339678434671083054570423125100246157353384346466558379944916341243560423990024914188154275710693805674709340510745828810372844680014981450093926006502404926508592874821372811897687311908872736036119810127897492950612275511534396885752593381455920681316323313259125075790058558815233967180447402871501058776525628506272369191490285807445898591127998099848654021205546)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [253228318989209752806616308309103350788,2416686262338794028548527789061,2436488466673677722497690833926,696978715322273227601225813210044405650439,691534197451419366315262964140858274223113,2416686261896054156380989068299,2416716485631858346873209000972,195868859424670205243167768,227305210955793596409877569,27585315141253940271372237661836388,3724034350850136802817633686631,276871759909884336914338921,3723878398533908723922275439745,3723878398533908688737902826628,1911606725867618993227567109253,30830530399284500837764638585558150,30586745259800272914017127693325450,2416692306967892101700038825099,3763492480676610742045980365964,2466271564641623431916009690253,297422908529501671078990990,1792746345404554734455266415759,2416716485631858351272060949651,2436495720376259463445486867604,115169989781,3773381488715303467134850045079,1399390647724171522137474931995114888008857,3060318349957280364977865233563,25962752021863695313052498836362396,30992789678531565876414272769594525,1399390647724112096176048239774784887755936,11463955200103110731768458170412413868248962315,301050571432061101766022412,102821303565,3783299521305122770042350048537,301049685988345562901714202,301058541308290038167606555,3763492480381408725488492254492,2466271570988042082564615312669,30551069137479882511646,2069166696128345225447508863902661367043493,2292419178002394448254877134422637060822441,213351479155282403686396023352931915179,30506011840789780536712618435155378,111947453913,86177650138,3179160593728676871368181159387,11463955200103110731768459942092610420178458106,577178715886586468701461814261532128843259,113021064700,86177519101,957903624557841525822149925310323430313717061123347966,2416681425749963730719318251007]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2206553056276389266116665342329513392323687712958938898405313596436192484999754492477782181620854994675224406206330603920138532694171018579528022442475469116363115542233887788854455573019358498027213171054559201283329712946514597621353165086251999386087958563040188484270050894759166166208973316389254492440567392846312058256668956827390053814624669755716967705151268870003986992721512771196746669617738087525370435155207405347110216701600112104830590265999021570515182855093632884974303114154998156578417188532838516033617810494959882910566239445835310990138774314541412313030017402822928345216328566435396636317692519197971040786509350293746311595436933890565658522090400405930090868209081472534054296710609818695339329711004265450936796767276965447355920021337381841530623996552200426097961820001497895003745933106364326631918848100042873212548646264727575238033963705520309163517904665009267687675298826665701639012310315461157024750348006465518144390057091815383315672780459379810873371144117915547141767532569455456942265913106508472103908086710648704260119646750501334505022648807040859645404070748175842543406762285584295132039978737999121325299330648941135067175315459172351485438879135754671722150179783478928551419534996609331857811277572685664688181254178470041830653068367894210238809652772443725485485850047155731481743699265518133741099641792998540533335147364787798800627246082584170684573876570408883862147519810053278887777454482210524696479248133144830732570330039013910745707624578774534426760923277491555829338585086302398043027202918902748896288301857684467802432308875819919025062165236237472438266865380744459876114021195929224527593913655174512657721015471127036757082433950753964008308021688947726965660966710049122614112365394314892958034066296176863158489057868027002816421520198385691477838056348524564032277054661122925177580881841894376889300113737958255242261878848377510119657297895151769148402757232513359035726383441827853328820988632244922386888077094931143525899443682258264489608456022616339531468451142686815671648969895059444171657617329394529446137582462084852541547813222813254147454245752069902490816259645998805063546902638619194872064963763524669544504731229746964402244640179895462023728440689549224933508643095133891568253386453970221982443311606417199719077197247849127311897703551081035504364704058620414453388457702592406493159223910615367907649552645273821042040757087374041019642004541825253988781195920248510083217526017816531552712205601428298387877206510457997455256937901038305391656974757236653849094078966236298033919096282906391848933460259676519616599759288265646366459746494892110892672954454414310884275251521367596278790303453259949852525374816584326195073843763283075400873038891308498901501255813637883037663182116289472709871397546444673847288413740478539129338837042207744001818654385174419347048485283604117945931336975430044382864751938842074246226524456539544292941384761000255909964357850297925454634148464338488306261628983641616499847357530908)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3763492480381408776077034001972,36749337333016075900590,2079965361398698948907810526934,1399408593762586759249079366505419467167450,11463808186156088590796538578153222510401066716,6302295199636068272676462850397198770334421845381733291768,1399410587604580436622888722216009887684345,2476177510334501825987165656828,305885979580639835958941441,75532390375372179018744882172866320050218038147411560191268614,114094020359,305894981663805400258057992,113020540681,3179136414621700494063458064139,295005647186089369313842956,24015403004543193405159708329285389,302259497341767517918795534,93911516660989348183271098417303002156980157847323,11463971533656722936814707069517482683111085855,305885979634683029876971296,302259202175810550217938722,109799773987,461828554846790343225612068,2416716485041508486718147041061,1822468994867658184605565196070,4169536812676645655884194387752,37339633152170875229995,696967412583903376551116235834102146799405,24015571418791378817272311907096369,24015403004543193405155310282774322,3723878399419406482655862363955,93911516660990013121807361245701303845098102232889,2436488466673677744486849550227,372366714822651027402135446,372367305118461386107787159,1399390647724112096177967493899737237854128,1399390647724112096176048239772585864501195,422939871440232749822926893587532657760782906374068839794133473233,11463808186155926291903208189983096621799610330,3733781910583041515824864040923,2466199027616526871086307973085,295005647150053944082470879,769323144486824740982133174657392156200266133589497828,116241766373,15603934666950336410804542929914680995168999562070018902805448189929286365784719726591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 80653904963479433652235901835553460963629117973626014090627577846957900564213527429930302912633518358610545291200838129327054986707238366553765516421218588802855041880842869617320987123669155886295412402573704262241314768910112173442586450131305313397623574353953335399417246200036024260755292592626288240667520789853667159879387954195407753842038907207640551726646254491988379453755499292910456064222166201831684322277698608682725805311718109635796023552323532730578315581567033885471126193977321304758493708592685380870672988321999113254932144000313015492202729646172409516002102641440923756694057572687055414012885848866842389892860852803741702363683747244555849093579386903675328521862680350685908300912562546242297549618168377787247778050770647695102902600572717210441552229528027331186795005734330362074752512620381315259781654346303202617006153831448301270196872867570943351654246126781976809637848536388854019995537353292195986569683103206032610578936093639984952395102733754148951940632660826029287351844973614970178150263471508450761046448237755982887761669575011804475086933928064626699059723158847439235111569736005209392457915704074706607339342480088164914048033359586037532852294045408471165802533005013619143290946714571335988117790990506556754417147727177807653415820112104569406668235694490434187308030773574623006358200994415049322683641376658376233130722049153780972162887274789626247911821737390693238774739923625279831072241703407213421027164061371359766566780426114813865008348610697777009706747292074539941453327501485301442718785544843551079677503149221657829900470497131417993346723912406779742702680171747979023645512050012488948331112517077948714069340718768927359752594452905736983825278370219820452383467302642402995378123163968643175662895388681247452730412150734591442600973005487447391894449673944350646869383379304793143741052843290784311679146104048877754019281374446575037552396011976030800044446116537555478077440137712134494942485856479993038463830770271848930068497475477769773692647579893732021291398088250161403702238140622675246771855157084918509560780908420385460597905793349260201870487238730288989873001458845025526517849255573539494961002031722458666471040585649936210904965551435118838530857121411317734406590127874135826795854756452432217748199406084228387258595108589796748851449764946612214970120615399297245794444037395877037054991013277337730840705813488860600704819250850304939724695889687149925130386441541338957610584236248190297625407679813913336004773348097955223242648839904418479518335610611599393372919576992870143465511687926425570013313468633248237714763261252134407146439362378468899109097234664331517865750422569164886842718449185380422342721137468925866523492708845524491577961880001758817855705044263698339247592259114404476773198026344984371067945800697948038662969317520998078011616206079198431695637952442388374661992677648523860868707536712500115012501118784186091029610744653291023163692102820104241391316466909686182068408)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36749283289818937464996,170824053677259777365240263639282522320,3819512132756871377,34831632655246777522387,422943688727398177869026512498126126877664633954212482725189032151,111949289688,2466271563903663596975080741081,2416744296976998214634350713050,156867484428278604078075700368811661534,2416744296976998197031158061279,696981374102783355927101626065837685217505,301057360662648111433390309,489630011036498777707059433,84415795448678549124482310457865509099,3723878399124258614864468777198,361484464525216039005657329,32470161148251430590707,2228553225847625515833628432629,696973397761173752458366480077895551162616,1377629194593440915545604265296652741777657,30992789678531565876407676504611066,2047375332365407684828060050179816663685373,84415795448678549124518348053125011710,454574999821002989960435969,36602447773617727248644,37192743583977506773254,3783299521304906568672933288199,26043881735241000870702729293338894,10304662526724178028491843487176975,696971400267890731298734947268478200387857,696981374102783361978372380764608531011859,29938104371886057809117016161917210,696978714916565614411619260651752140183837,696978714916565619247766071640161929795870,3763492480381354750475570649375,138859426403806446360785379593646256199461228419364,277154422952952319776017004200585206057,114096773418,3733767409819642805337719970092,2228558062879159615250573433140,696978714916565619247766071659951260047670,36749391385007697303865,2436495720376259463439580764475,19959772940113096557003625862895933,23909826915584906828095,297423793991242611088890176,28337117550869238257986,302267467254038449236810052,422944894029011084169076088534037284919705279431598207065702832460,2545476756236518946122540259662,33649779844097590303057,36601258895891119216979,23909718829193849739605,2476109802223759500190170061142,2505820363166608626787749042519,166172485690399667443894345174160054618,2545476756826886822871376992604,20852545587093990983670891913943389,34684040540910610684257,3773371812585659403318149388642,2476113429001218344082526771555,1361288325845743537990507529104133618473316,4540129834176256358,23909772878986988362087,32321614270791040506217,232139437269527187454073199,3763492480381300700669818607984,1399390646182648963881408310904562674506097,2436525943521749829172438079858,25962752079892577412450068075026803,2436488466673677744489534003572,37191554706249824999798,3763492480676610709047746140535,32026394321216353147257,165508845783011474051887919428822178170,25962752021863695313034906650319227,37486702611429177891197,470287197922664710911760767,459410703171527897864083841,2505892906980809658449489992068,276872350151616307126081926,295012731564574974148909448,680637185043761743939122031412482794527113,30506011840789780536690616122513802,304684728561435151883966859,3773396000105323967916474636684,276872497779647279658539407,2416724952245188739340851321233,1911606726310358863196350618003,15659872394787220599591808007346583,85080734133502650030519274997690800536,244598398151462392337370587051221883290,25962752094399687247816819125557660,769331914522689919143725460649237790301921090649495965,93911918172424848145434429651598466271434908146078,769333741176718242418130051584257058525707331616151967,769333741845827721295102922909547256125126643725670816,769328625920911351701994263039311003944543581438777761,769328626545468347489612272551970489204938124786178466,93911739766460601119939173875679678629672241109411,769328991653241511919658255212820114105621639266081188,769331914656516173725494662582485546671660951131167141,769324972166861586568135890037770147473728723018357158,391706724409732243803740583,769331914522689919145834870893531482763971118803229097,2228553225847157128276899797418,3644650234838908650420291541420,85080409446555291025279223808734009773,10385831803405642649075439992347063,33945143970446965807544,34535439789602838223289,29517817271173190392250,31583672463447323908539,29517817253581004347836,30108185121534821669309,36750039967126250625470,36159672105764133968321,302259202175839138057460162,340930363831959589909010883,442485446296811935570008516,360275538129070279925766597,319167042135229309839874502,324003335781555780356020679,355439244482743809409620424,423138205676134613663029705,272040779628476411782601162,308303831273901288814713291,253902021312832249476520396,305885389230775280165755341,406213243949297436000262606,257528946796054668970465743,253902021276796855387789776,297422908529495076428683729,308303240906033340366494162,279289906697023172663089619,297423793973223807016081877,3763492480381408787059264887254,30911660032861337989466484223646167,35049271596843900279592537636477400,252583825181264243213455123227094587865,493256788495342665231178202,493257378863210619048630747,4090253029095270880087980480989,4248752881947676631531862563295,4129867110352403048884752456161,113023031778,105503955427,105504217572,475112864947218479671548390,475123491568991181428038120,106578549225,106579532266,484794307758040261008234988,484794898125908214825687534,489619974782594029768022512,93911918172424848145434429651598772516209569339889,93911918172424848145434429651598628401021493484018,93911918172424848145434429651598376199442360736243,93911918172424848145434429652484252260544646781428,93911918172424848145434429651598015761937514994165,93911918172424848145434429651598520314630436592118,93911918172424848145434429651598556343427455556087,93911918172424848145434429653664843881262058084856,93911918172424848145434429651598015761937514863097,93911918172424848145434429651598412228239379700218,769326433668504356007398847707106365420308600506489339,769326433668504356007398847726449178534144867399145980,769326433668504361325690074344122573246985543836015101,769333741578142545026611441778584600471458821784771070,769326433668504356007398847733702733451845836586916351]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 52868441521582961691438568717735453475463366584348805295555153554973615823005657747596635304338035205053269867962452401538911743619775385302755596228037799134791322254385050546062415012247939457134886800978209732099967828510848013219857799948098361885501254847066009969700870227522863548481528768515794181396298065107670947534805614933561371717074831070817508328796626646612312275859189795414072901817428387616184110664460723077615295958505974138410185229281365230789475012339921951081800942078807827508008985651769085656296558921315165173998059877373846876439342517098132689984049207812158503765243481859592927302376887089708184530326532847811763547083634961589956401813581645502356079441109913338734870315622002958567026704356302278843156723299467634169770249775564283044040611832522230898382014230847065540641133301652721872315903936553962761055017634301409140667021760845890954335920790170286344821006022699062634370178164015579425721670896282632312670126414809822529403856725303019449802582140697284444475181758683367446914285535491181119395782769844694947255904331624145232763065659071084898262748305276686240237132220086338747776647843201494039659036809497622999726376118849124840328444805087198297338439707227293075347074253173531374180297581745841269101430976741826986760154092360377412820667710801457060612207765848976850041826532324750429924026017562372684434690036048199245688314825823224680682274544671668693023455841606257984407980456846831428501844651435724108717312050263915139303558884359736572613363407441738891583345338295166482890547804834240783435240517887072678088628954394762074129952500792601149238688754070437437332822266345401115184388395654984279357086621263315055289403142508620774677422727522314941414769454840374657634333413565227748343114558646037485951670445234878459499936214510299778585408426505373682602005906929884894774997551699193905928903352448596358639723078614054773843502108638343708768878220504593491703469553180361768823671833127211684887707594428126743176912593449955500733852820663572946850066550150974960505266961749719081795979646864456968500834290989394389831867321574334508068001311414140987405941177911038210520375769105383421701466272558182948161317007790122049942097441860828153229182024920246616645408417114564499935018923024332540037667539053736566412711939502069411730456027675473279964956606518270707019993303230797951328461125533169553479398558728221626572893433551662882504022085035527360913533175833466473837701223577991296102751968573539080236387354765207912848924342917187549290137149162137207178412404145877694087877832893453732210728727457507978004841588904401018603196684073269831355128841506114079445203877960379610454248478856139309096911289148863754937551142119191650471192848337379266938593439443001928002347223348464176712386969809777954211965243260700461496771068351842319349399443866803780228595499117025407491262451692407622807164098554824465491824153898425539854746208117591200409812227078150548230201689389617278769967079059808330006967859674072649834454087772655947015430790830352730681768743642152616567711521221069979361341697912667411428252647027227833619928463390998319293188898531328875806607621165109209195249488299861345441072284299763856431238159993909339768541960709148243462382713679853962608914199851128447758355711050341008221545064537996801702426043335800240421428765006886244169585034506883353176463436847152429218131424874005977959348272170265170442335746765265960448584456175780191736565812889510892161)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [769333010827323879575152339936168242293920196799535616,769326433668504356007398847705896701730931022949521921,30255578934535570725378,34682797512225863113219,4863988760683452934,11463808172863321726340902616419619840734829065,11463808172863321567883366743609946358678854156,11463808172863321726339691772138621545766754831,32470161148247404026385,37339633152164432026131,454574852247070182097590805,2505892906980683546669371759126,2505892906980683557664488036887,4169536812676645655879899421208,2416677798529620899475105159706,276876482852898319552911899,295012731564541987458783772,272040779628483008852367901,769323143594773148321581369879836444139291209744292385,166173459780896683451945461498086234659,93911739766460601119939173877155832486734723324456,769323144709832192301121448050405441813800252354107946,302264220284781501363100203,2416735833167861145145346497068,2416739461273719756116578146865,93911918172415542170220439096698054118477554555443,26043881732822558899625518589286964,20447046011897116604632826269276726,308312981777792936201656887,459424427603199320989243960,1350389988104768387311612549246911767124537,769328991831647473508227758898764287247778867957766715,37192960029468036307517,286545674791597047582169663,167502525477800362327216208234809530946,51628623008666142036858870184762062130014317853750420462410308,295011698492852656843921990,460619628919076135833967175,2347406355559875410397355842122,302267467019816075650636364,2179007819572222628763344968269,2416735833167915194939288754766,2416739461273719753907621894737,27156778182317086841427,229723062631075843718978132,80271874645,2476164203885642158507327035990,51628623008659563896730331307751617023806085546427991373158999,2476109802223759500195002423896,308312391481982578569747033,2436525944407211570107343936090,264782796933714012697238108,34978161647371867462237,295012731564508993519983198,93912587222008046770474299395658567629195554626146,28337333651061303843428,1388519560130853821529954436256943968492133,166173297343346817027320409715485776486,696981374102783355927101626065837685742183,16950613574683404086865992612748328347095571048,277154422952952319775224271699651992172,250569863037254002317148130494045100653,26566049920812311681647,101211871856,85080409446555290287337396666022632056,10170294133399294109311005329875657360950991510,75729799970727545523862041316817633639645209935001110085573292,85080409565402373451361176314947869366,3723869935315049452601081600695,696978715322273223973710376501422668946105,28883389355890008650011861386042043,10170294133399294109311005329425288599973436093,102285613758,277153449228916991009379161167478528705,31583672470044662274754,24015571418791378763220315990956741,460609592719251970575702726,24989077562165678022353925388540618,4159633292952730481638818847435,244588337076039802588686110220977740492,2436545287220307378776486648525,279289906678997778231401167,93911516552096332069170478646326246333124546173653,93911516552096332069170478646326246333124546173656,36601709328421623700186,17769470778161000238398614088030940,2079965362136568718453262359261,277153449228916991009307096971806907105,34535493832798366833378,36306615475246240864996,84415795537818699746357208496049625832,305890702469599640033041129,95841589994,3060328028448395935792596392683,2292346735076584550212145894468149568477933,26043881727984345999176293940337393,317309547632615659758158690172641915485339541842369270,3050424501049698372588841573112,2268127411667122595333709863673,357857391305911442713320187,3763492480381246525530747345663,26043881727981984815934859117730572,10223433859156517706547049635322638,22392978635996709780170508754623255,83086567542033778560863185592665512732,83086567542033778560899223189804325664,10304662541231287863867394925828901,380168002392596665094567311982422365111180523290696492,3733781917667456045622029196077,5068680622315439938235106248939357037134379435150433123075338419706675,5709671415985143864994263313957217326492719924,2069121502376488532258625379062502541663031,769326068471539103141149405963969379400021062288972601,769324972166861577928153917435816973598982831196117818,769324972166861586569190614982673953073733494105217851,295011108088942715088804668,2228552016921805903403476982590,85080896432399607344587011642351164224,2139420334093258523610740038465,769323144799105954487723328661122086281559681103338306,2436495720228595432264582241091,295012731672674566862412613,32911838036754411625289,295010370201160965587344204,75529227005228871135702049142757231277619619600500240580483918,1350403942564537833399225782042702287706975,37487080986365644446576,6302361059651600215761131599724251258569183540113086651250,164844069486232948137899918192171686772,1361255759516408360197053730528824851635062,51628402308349591735958897488480032586227921036511833325083511,769323143594773140345970006265978014538219229210254202,1350403944430539332438731522341208832809853,24096770406033785638477357816880002,696978714185903634628921937929201616296835,11463927977513189149222478854050383113850493829,25962752096817538851017280992877449,2436495720228595419067758451594,277154422952952319775224271699652516748,769324972166861587233561223959888069480549657229958029,297428959638095568348846996,696982703574217583366856150860193460919189,25962752021863400093072131648691115,2179001774795568621825156586412,691536856150918650112532729344155108449198,29518339723916216671151,24989077512599129068293971209984944,302259054529800367040797617,20447154954256206821151155791469492,24339961177119318538449313496079285,85080409585228759254296400410623384506,34978918342278345530300,2476109802076023400422259465149,696981374102832883206426034821534257519550,696978715322273238481558189741706977778624,28042438110221288938434,27156489905753658497989,680641837260320210849177688211651086851016,227305653569578170133060553,168822178809387606603971444087015480267,25962752079892577412441265270201293,31879811277092125318095,2476152119645536931389383810000,33208084954392925543378,10385811996363685016678019982040020,14118221077468883868728607644392406,85080734113695610434880810926968806361,264782796933714014039350235,51628524928938736964080261533796110273491535419977126255041502,2416720116099134423836301368287,85080734113695610434880810926969330658,259947093583189105867267044,2436561009897618968197820128230,276876482852898333780483047,24015403004543931401038843736169448,30992789678531565876414268742540265,29856974740725743986936139279145962,24016026984352613386135953000930283,2297896001934901068053290818540,422941277952458014248023192308260052604657468567186487984719698927,1238086335986491268133580741616,30506001937269466199600823354563569,28883300220580402643788181124979698,691536856231969060364920366684918390987764,307098446706524521676905462,307090477604956506113711096,305895130084535885419650042,769323143594773152309265357234584062850725584724859899,2436487257009826217531498339325,273244834714925284021345278,3763492480676610735434146159615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 147459283727913250803647268139926696376369390861314586879400246191221058952550402264968990112802470590063145232629933588340526220648466184160786899876299619898347021533918129680606528998721328957219985523229281998247347247050231893724639472436934805724480135834174441069544603318497581143381478054956611110097934021916098796038843049291103773322021558331575763297512449251539371721245638529389438510005913435770642442631499417647717014930148642572389345408698824887713364718862080944227388981654171413987223313425539402172304265068993987091272271594886054688318712508529636649430042467003605232197342779439532622708661684693987544800628422376148258864553784965799360486444634669430639839989310106250373298439499693138720697535251110040763074789983720930316036316675016206757685497132057326687905869372119016690674210426758695733154387392208097004145980655009917681056567659025905931142825265220813760975653555121892396324963589171692867022989773127230735254315592288492283040025809117694680775819602564660165481568635343369754437571382068661176534238193390881233969367594950263182468973425989401562616185850262301040981007271357790815408976952188989323060793515917827702118582132074098774962310831355736403406383198452793611692085233332319798234192274619964936855517398553998002375202470440141214988334420920019630677970979997962964841156752925766818906936533105324712353777790239946180994514388012077452005724938400521521150016671351165969680647578736478187348254818335754578481332311189349499002742143978076138599517313699308317200076291793009178559378679619458355132072488305424911068503578827899582681572712550812892245544704390657366911028471431046517735334054858627208120450244394031418926586144827612160924702656667548701943723530325462492192316016419671010166015242517474721155421672559132885689717823945338120633275177241155076482399824228392716046326608804211924007239493419447962749229755576459916291803144293270559835668105300429686660430197383330664795812707110682351612017673611339934606002923338083388486417193255075826020264936330126305296686058783644591480904522127842935625436582941242837785836096411571753000364332935360456114000855497635131420363594182237111904599647963760485384708509415154489046346422686063001193358000536015436087025039600183506357395360724479971355876620704046030998130923171969423066261437816937213300273922217899059464386546162811640016540745094161678792146990807116440281127860856242069954366589193826813981421326292727350987075842944365696527532154018137604377787006649439918079331745255330593886022383260681729419725679474552246429512787325442878593496219968080166089181386884604988171346041983515312381176053195899259075219544758930691306705682024722545641649946049361935469228700118313332888278909677891827477002333146741876049767885843907592194874222194122533752693790711091047140523667950838633348041475448178827034513491296634556028891169978584640713755756556870382236888705729887639422458934286248604570223021394021570370701916043997653580336683350000455373228816772116645127522807561032029328960564335315006543204443540071034594468825520134384245883232196686722331561933807948821679466828686869753990000267690094946221440582873003657581463363473973588853553723450797888133570149980296858320291810349861144125285688070783561678626073903806716237483771821859256733077873778385807308356359365427095821420363822691544751624917904148027735738563367247882679441079024320066655507751915249621277668357264366579791219329182112715785100804946049724592817818527845759416022302858342843948831863485305552677486154933150525051285788289887008443231266795041978513778298)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3050424501049698372593137064961,51628990831542287419687290457014571177881010489656078155160583,4050661917871631396599383661577,3050424501049698372587767831562,18243686561005654557808087485114705637470837775,1065681701128784267321395332142932783121537472054205462,388084079850297963568536599,10170294131405127547544232321971071191595916312,85080734004727866412416634278225386522,696981372966780223431342817348940668378140,24989077562165678022353925388409885,3423140386208717855,37193104124854432078882,25962742176372263129399068762053668,85080571794990405781694210867874372649,10304682357950407239145874806578223,93911739766462593907207906345683434335491574766640,15416493386690639870343116580035636,1911609144161998110052523809853,10304662541230549831941871387679809,17525824341162468728607610947968068,261155133526676654541413446,222466703393909317098970184,233349840089919731243097161,298631686324746573507533898,769333741845827721294696898378864215499344177844755531,24340010752750362402902629859859533,93912721140814112184963172943775029427196547865679,493260478438632557954407505,2416716488878863553430177356883,34241282748907394604117,5709671416650001251754816520731342320740637783,32617663014660034665560,276870726549892051369925722,257528946742000473762339932,274454203490631046900325470,3763492480676610709049088318559,11463949755584996607837798936878142692602977377,218839483177187659347860582,3723877189608053051911195860072,2227012519653604516969650643044061765901417,34535439789602838322282,30506011840789780536712614946053227,769328626545468349483454266229344298560648715206696044,36602447773617727249518,2357317124706043034587751717999,275661652219459536560626802,374183153098463745821511475211967241250153042697919606,80427462424200768616662332784906345592,24352620850743750106233,19797493857452180447155474391047292,28485195987994196286589,3763491271455481086042254515336,276872497851704879334333612,631635859755516942799583184777927449517234,3050435381382074904257051630774,36749337333015270104247,3060260319746997381907152772280,2228539924121366487609947462853,305895129976429699126926539,11463808172863321696629132452458858246552460534,769323143594773140345807727171227840232211590241623288,305885979526585640750292217,308303093296051953671118074,44214974365898902536844484252674918008472383724796,261151591625707115130428669,1747775317402065271117677949745274446716165,6302382016489399376846008877321871639508506365859623902471,2476167837747515529981718928648,4120019202840080170391631830281,3050406367162404153156858977546,422944693210777451632605086680161157793713494903002687792489995534,24015403015424706445376282373135631,3050387024349290319090063023376,3050387024349290319090063154450,11151712112846314364934975364545932863846325525,37635789863667294772505,2327600518691283885289903332634,36306507388855183973660,2476167837747515523384649162013,1938474340153056681988588876679491552419103,297423794045288006176939296,302264220284781517201022241,6302382017950811783968210514572412416633101039836484377892,25962742176372263129407868882033958,34979170576848733150503,196734912025631659155565027779706821928,2476164203737996141722784832809,470287197346133581006708010,8600751901146032489903186796158252,2228552017807249618943145876781,2476144861367676229619079421230,2003805897119490486601946643012169627082033,272040631477986096472169781,25680714304861597834551,29856974740725743968868964479966521,769331914656494388341067205835585990713286578066988347,2436525943521749829172438277436,302267762492004611255803197,301057360662648111432375614,275657520292902210743573823,305893063778893483495562561,310731423838972927658335555,2228552016921805903403476589893,30830500685096632955841576960924998,4327282088968797343881763334046319852308926642090981453107323251858766,2476113429296366249257584205135,36159095574643086368082,295005647204103770776640851,295010370201167567222086996,166172485720110228386743467371007909207,6302295203655197775327141279734459511845370573477584870745,257528356446190115056557404,85080896432399606901774991719746805088,76533195433056096878322602037990661079392422630375651071434098,16414045439516299805913073099222574590314290551,357850307612056555664678265,227304768017763046341254523,10385831803406085208803622436248956,3723878398533872664338930376062,3050512758685062296699623054720,22717170344465970757331703403486594,213351479115658648808232851994165288324,264782501767774641478081926,232140323415804269529701767,89890513737817075153905211564992372023338460126607,89890513737817075153905211564992372023338460126616,6302382012104448400938696055803682623742007502536833277338,24015373314535170207209913720806815,297422908529501671079779744,422945697718670662257273183559224611238071678420920826052467793319,17931749874120247487606912100474283,3723878398533818623342425709996,696981374021653723560518189300762537139642,6302382007719140455203898079261298438754864820944710704594,11329818588064695345389375637209221430745144804,229801874019095017630224484346515130101654883154748859193475191919088771866107,232516856185427270253479362833301460335955321044126740401425725356563760455167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7619267000801099288833503784415647648488587221194453757664376478646048207414989285876914054527353024462331564125051231054494904611247175285082715259755813284545508982760171616520867302003531077585426702304693182691699809890466480685721941542483746249239875671389720764060476075959620821298439122523153021597359814259349712908812584883044964484053761398270624120658375836658767028394084589883140431786199470588562690937456305520753884617393852536424464982323185539629096871729468727410341424858690414633698575586232043121609507161041838157352693260838875899912021995409497127095491723818497797180934880331632991089944130661750135868902295006679378274632440998386696303065095207215401967639373361367476858760716043673897202142729459099784665379785162849166723302677602067078767181263616534949540827576722491114189160486092700766266942015389732873144603576588218614642772627104603650969241982939234203003973034155362742184023001286537121777377122606336151630011941743337531974323097183262250966081675624745438339093594853591653335175651037493233208601827469614281686232514690009749496801935396521626131245359003079095035971041703000461047160948158357753362383590003491757424666216408075457870183787735952152345524919831870007460869513148569576888348323512338353985420752859712754133380091764127181625834793094630721107401672682046130372612034473649330896702788275114680994116864184227719701577514607137305567554769034048860140460275343803212118013087205802184809822624471422818590952959269842654352184804917168766121392100842174232330711279153333753908406689557731347040062594922888648708363098670748415069275152986339688740732780564305790350919008259911932482918821636777998328353000104024698543135732183038105527483031064366655374400984137387128080681385310349682899330678870409386410797057998642416090444152745858165873751832719617800906204677164911112510290503265644932800726143889950681378733860769083034629831162245465759100783786269040621481523529692059466691426071219757488077196779285228146006641168883860153957709716157446982009705193971280340114209687902232854029188136109988628087306061563657129508214010488683637163136622877613151845893007960944936642481625435635287936234972979933443020932006806911270048952766907450156837919957833114725759875558814714929681497867942885082880105115774836238768092017068369096408511122662250412586425254224124486404465489594608256313448525709629987248093798105412790916056666419359599183955613923942039649575618156515342132433481501617426389238655769604453300699997463199983909659726308659961827446281650885543661805275764252922222381329104027216901583757052762883685231456532984892707631514007588111793721596220115010766109911635328911445891194296883084085687838129414854627158510606730682340003295643771215296046646231653507021264662301147447375276952618399387367325584065513698581362242149114190768748900947339131024797525890435653831464037820961846091924761036782119982332050224701022099875555081121887932851745628857280373550103424748955909931285164903578254316521614162505671471060372130233742062473701588414514985757811247603452452921216640581912703668197486820770811315067072832226417824330075769717586495738116880435004805686415716909948424413098178268405035843856249991396910212942685196893561735119623286918820961261351312679497987198808812203234347890237342826574632197674)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2436545286334863663240038784579,769333741176652887598132060033342644050667957592039067,34387757689040325975708,5709606068474520408701089974772320432886521503,1248238598009453573323797126425029501496642049420172975,307103907429376819135782793,422944693210810374879587957185054959804930527053821113353488342989,769333741176652888263070754742824664324114229226676179,769333741176652891586140744205114346583631879927537626,2416692306082340262380816703451,10884026937243897532069148304843139424945577952,3723878398533602450560311926765,127827493500060038483794029045163906553289076381236261450156790859798688942250071234977791]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 300079185087174016001481229511119202168560507602701034049052749332159108013755461400091782046950777343990110947451275131734913525297462142074517253616632983321822843139177845412611504803062030744950180737406764975694896855894463173405381203250096183181763918959556948993266870952927590317776211295861568976565131057640604195423565531090903249786003860610243147657317630427434004846506232381669574925616774726499526368385127464395891420728725287510749863729445404965992839888525994332966673694962904062355468872525691493775446110933887333406459494042264843097222600196154326592906605861723924529014615034631116674916413382601553243124804915359677286478296417301867248791879038259376979152382987309996314722336512827235624815357390289014745538645172691724834670601575336630396941013824853770778846453247870587053742637660720521221988308808987267082528444459809224006614507028758064378017109579612889023818395844728397980824637514910804585181191845087419827535236205962222960657300844269753104906663076912858369102857143583227953492679532224992017885885696952597779832191792797749847186877200727789121896826925771287771752908078486772677022974396305062306515295689838371153461679023951660247657990517043114146345529432872539237325712963461568605644934345753014843070528374925993467467291986798433333116531626519275018350422476026017720759622125433998613205427186432803954252587318832198427298905438361616145287141914786084790671844952285651540551108195895053849996132599724533629108569774799825563986824679816660955032787474419017756749393778953497545602069230610891986296058443271848592235084443346091070116622079270047741574352856139134306792031991389888691291619281427496651681093673766842840478427136468044078622542558584943367781959132753080331531124551914737754561167532330239793116239860749646042169974493330647016934137551321835930095317389571167007527972849645681104793995640337423056378115756120232766594171514104614526311280232711748515060767208651592186638738079962847818718566782831056566827474186326390527835900152326015371919312417973693005770852070592117737818596505215865006996790452050429905620656263863284470207300871295459749574823674119490021621030687862232233753827488709366795652715187445585452210940486751070602612512338703398678430164156255996941269662805399450247613763963619616275016320113529452655298576433567403969336448231216476769544381239656076301423665431092732562153307895492791015724158276978160222951701472327589616983333068459625588680656472626914726124481067378986895890699997917843438373659936310877141745964853903238333166789024724371902592671826663181100715558372777921063726778845675957488038305448562991239747261539011115678621164635218035640759567969235908623147902865643455997351247550065667601912568859413429864956592083673320075568429877756650471176461341951573352840314791936728)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [281709381649664939238498316,149555675508627120747522684244203806735,25962752079892577376412470936084542,769333741176652887598213367935122907827123332071071849,307104349142302925967630450,769333741176652887598131980793087772302937532891701582,205376111180557190199366586613709807968,20608760529828377658513446314615235,769333742380969367520036646128101785352971659852947917,769333741355135088387627981617458744811147030577848826,760352082239895176101164060486498394108358724580319743]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 279016257649303097090055973048094487385157356659456251441792394564175712859851016406395573865020976761959385351600018390880861326187224805381382840971406808581015318038057877914424565917124950721721247137457168397500476385655897527475738117783618092026525935194139984131679389628734542234692130875861189712147653917071174855496084829801009112592287884924841208690967382026340341105102887252493143395568986102998380747466320853413586646435974117197013462054628256047153674347369309228886797778945221132605212773567432010271259500622585551229895953190245697829409956803530311910796535080640724492929272088604008588258574354124479723294376473406624981197136136034595944638193334237630436357272195684662467023212262038641987435069573344852612853270465842668810045445222386763408751772958961258570153888862496603897354740252019307603367619027875899490779146589083783832173450548569225358924248022741091178084908673669366404762087674769919960954562397763629527911737639290223620586966237789958117177082239862699633430120853574460276262933161972241562532485101690742556195309590989756866103231803430882644998020905503427007619693508577917144630811291759432388607356422753831961239282520620806891222250404751869894084153111617648911605341040200654835387632480320125313550595097885932633183782434456483785550042000756230836313396697827696073094007204234436095462613537882296954385469523775292649150824494730822936725957763801216690866522407178776100518508635316053362370713687710924326189904189915383480148433725752013831747008193511081974035746180590477180063015180504218703553432471016487421770550743460393362393570271372473733510322098289847592683238274831987900932245875693678423542154596353913315474930373801627448150960331193221907730292755907431166000656875786305562012291007133432968299756278691437111608396558898429779965690638734895290871740939749184632332875532779942779937360473371342445336915884161321112438675922500635645030581171853006116105004581596947201336297859024723657346953319679128873941115470263476642161502486383302001113727338528625316310774841535528129350559043314612990659945401882972928128343704466483328336410059937418144917642742824604040859834753126516490972619326007591957608785570550940239948436289216613357743669837411637593285430232464754598517957538827442262353328415031648899774616643948509197583199036029787271032446271010710237184107086664242307427314481695166556669029985111741611178705646240462065699089620960918843210726209706898142850281030344826151432363620097327274591992759818766314825199504126934049464136320544369728411479782776108905727568536731791920113995519860507351414517088361377961632350127423293278890496948255176560132227041816702384400190637163984230580291490489781760077069796584743681022396507849004520948782398321520118393334005777647548746982842370046048206864)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93912810202228135693131345311656222204936886460944,2525695103493445145635467239953,217629079942488143663768082,33832128924828120125821589575049747,277153205770623905612335743204943077909,2139403405589468602703200952854,24988770503469386293974805406065176,422944693161746573791001196346690935847512089707842723057012875801,28383337896205996900209866262220068001329668165108854436978356761956491804,27894846077250054005278,3644650234838800546445638771232,2436499348039234091454317666851,2545513031981398008878019093031,6302385004163496971646842908214238037319577585653350965837,2525681810917293626312677565012,769328626545468344163459317201336353055768017286505046,2060175245436675758910058472023,11463857198782573316428787278897316296358404697,696981374021623979145520266242244528087647,36601078573765005845089,308312391481989175639515746,164175317381546085392101686828750545511,30506011840789780536712614140748392,10142324010852117916111627854062189,196735561181581219042491285537764319868,3723878398533818590357076353662,33797912333214169735808,3723878398533872664346716021378,37634835091749663351430,205375867702510262222590531748359709323,33797822254624552362637,276871759909884328860099214,295005647150023189973279376,680645161304112933002772212435791001723569,40641796504314075511248704810831282238736896802420379720847047953564345051,289508606471629904762076538968071682891521444600734933639023033936275525378836,37634727000954654073625,11463949755583617364339235523959734048084239130,22342597039587043344445014062225604133164162949711886599227587795834764750707636871982,6302376021407408113546412059207184550784738732132168672047,20284826335851861729320266833142578,232516635356497536197234248514873412521397510814684183355705832875872171631519,422944491828465715571330233229143875860387533151352788398105207783,290433703837984148974372304907425252788249498608641750194797521808746838908788671682719393728175436615217434070202856474893558783]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4778852162031554945797413038303913041065490463148498333389572175320289383479473733952951401603992543471772532285723762217919950202633557969216191679031361605156231323878924767774685535414305886758521011023012224876199257547702330491569154118168874727199588746413750639654348889570304683906458787377984251606789062582848601427200000368446850765401042034927590364282944160603357472354656206212896408524420071773533182272365071375040590717005226286604195888400184019591398061973022050169231539486277855134275409789200367255555842967316711191422967212588422425609171793662821278404468231445046262641506584904973221530655508630522006684068220366008048299622445544021918735864655090405360080777658530587106034672055480884525432817929042654726400401310207534845561440184373264954305949168602977452840345434148553470234809412476274367991115545619848801801951678074379759129719598431089691753027201298491094363560680796873720288492233606891549327218917168699368338576929396039656818385376835370583267841666122523649688492602612283848852988732183293190389976203640686323406534665049710741288830741534952332867418789776037361756297799315225632290023558867195117396525113576564249054779203191766586201354601155586824317974911346764486033480862601800188468144391663734579131979702988965298597541874087257798239578849769419929716460275975572686357718829984827755299329321929952191395647203027734984368935547671996581534430471828347720284838135291045247538126425612811143351352104311792533728297459182558164845596545537203777774304766779976375085908578595993353259291721290742236751506769291591934637547326709352646084313881476647860862807472003457220430813642592476327208895267219010812593542079931012253292311115564274645659619463916568158674272319575661453362489551985236697263807332038876857378397983804354007957026482134125024456917218855775774770948553475093653311765296124427475923490461917258362224138133279314294923647983694268923303427728335114023641646339036980476033112191498972298868137334016797810620842679905089643426602497934966899577810241222955247846221084421198748518806655728640911260429709562207949301672443109653125385531246128980287373893810309803198893660399362415520938026555388441747206934280695112417498175209372323612737297008837046972751494482656965376419825272267986323373410102233931920284013948340025226354675153402464806111715230885974284310733219467382619001398961019859132577077246555803306989514149819484227096112587731394641122695940016884281479090926393327382178045690714899583543965203542022085227919359464503596029742845331836556149842462686443276469099404062709515664007517012001754424115280513830947221122420869263750096904441460941345278156146255198618386845183170095955956985107929562955202150090323877712968742881585577166883327745174672661609431769460021670956245560291487379412591248306883841301884015399305899804999987115861499614752410031642459964425932924179263180433855415469097120)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3464767863698266985971245892567536421438905563784828922468070647964713,37634654943364911506474,924931777783629687219590047155542843048823326352024638,213351479155282402505389974711704527943,362693684952237913229599817,247857539806734889492554828,37487243005998113793102,3882326258719940343936451814480,37192960029470452229202,35422018535405181609044,3050406367162404153155515982934,2297888753102746234897924629591,28383108710327436553077829555405920789372353924581183927286571245377987676,469077386569258153084986463,93912185857595131621944109466364338867908528874592,11062509097488693951017125307846814380531065954,33945143977044304176227,37488324131611509564524,307103759657210868664345711,307098447319113042078868594,3549205980934087795,11463808172863321775857291572125835369911723124,11463808172863321775857291572125835369911723125,11463949755584996607837798936571897917941785718,4594082886394815607,3927605124642088056,33649113238778796221563,37340443892473248228476,31436639006588096062591,37340461887071689811072,769323143594773140345807638033500382586758651631150209,37634745028553745966210,305895129976440694243206275,276876482798848542256014468,295004614078322860752020613,769331184039501979463028759715038270055408237970498694,276871021877967608932836487,151133585935835589569193096,459410555597586292834477193,233350725605710460357813386,272041074776381591135364235,372357417537512892522472588,284131661318247369256576148,459410555597559907776636053,459410703171527889005487256,297424236767143568129860761,259946208121428378947200157,279289021235282238562313374,264782796915679820830975135,454574999820965605759788192,1267801733813949090692437681313,2545476756089449403287930676386,2436495720228649453464509326499,2931588307957733810748174935204,1238086335987392014447333909669,3525804362961725590651708679334,2486073775323033812326495167655,2169124850849731419436969731240,1257893376615922043660958737581,3525793483957514632296224040110,1881896165367509749794790810799,3723877189607999037300553327792,51628868207940256432403797526383527192885917830882818786632881,1049896472307865294177635116210,6302295197078574233601299412402737276839078269179246453941,3783298311641415384663353435318,3723878398533908750318340187320,3763488853161210071018967540921,3050387024349236258299932615866,93911516731768080502826281892724022481877105681595,1238086335986941628096317269182,24015492193048044501874462109607103,10304702129925102784113584255575232,29856964834787577992600490628916418,10304702164991478743359784409113795,10385792185696870026159227760059588,33832327020622881016240913838646469,10142403264408420234480365308224710,33832128924828120053757393903428807,20608176124192823071773857920722120,10385831800987052239343518724793545,20040932297552012376965537136321738,24015492190628864643006710911542475,10304702164991035931339861804754124,10385792185695836269885367168312526,25070296340730316931745904729924815,85080409535713575534448336886492701912,249923746626636680276808676727407650009,85080409535713576568276696927619392730,166172891338591740477356867314714223835,84416120135610186781315010644698670300,83086161774936595842370646887915398365,84416120006802767036113277992681088223,51628990870456231888745738120136860082240416858230497545069792,236630168396478300087043061359214994657,213351479175056795790732156204454552802,696981374102783355927101626057038639703267,28485141944798668989678,305890702577699229794444527,37045548195469024044274,20203577843105996864890802501657845,37339633152170874709240,276871612173769171545466105,769333376648748097660923179135662852095725789357843709,769333376336559466216982369953262436240953023831254271,29856974723800044516414816594994432,93912765600723781737939255580957852791041458218241,2228535090779325331316591240451,422945697399938533270692517862231339603073216611480804839830889733,3783299521305122785448399152390,276876482852902735050089736,4090308651047897095822405215497,2971255582984216922732543419658,696978714916070380360382073191302124807436,28042347963452552652150,308312981777799533271426423,696982703574187846202461666431055875581306,691534862065506381993547226121776928302460,37486108081297681327486,37488323869906533655936,229723652998932800272770433,6302322144611138750122029439912617477813093960549072676230,37488251812312495728007,461847149182795861154801033,696982703574088819461061451322750323271051,84415795537755828520043395090938602893,84415795537755828520043403888373802382,1257898212318209692665838445970,422944692695802064602358718977706277594994866368357166793381684627,6302295198539942044674962997759731559886067152735104705940,24989077512599129068293976579417493,2228535090779487476296339367318,29517817271176411784599,249913362864823781420832196868781155736,10304702164991035156725125017773465,93911516552096331663324216168925638378467216860571,430393531643407235837732253,1267796893830737750308275660190,2476177510334213606610425718176,34536502762275232359841,6302322144612387597300325428676175745580222334771741894053,422943688482156980578023046715411492717420688744929311329950672296,2416716486369800167415628998057,6302379016025913439403536383018107610423374137403177739691,31288920899224704034221,1822466577016127052733388957102,93911873570933785090946767649841868427085724558767,308304569071606643158721968,15659882301934459951446084327220657,36601583168240442189236,93912765649747706822918047003553900142297976448438,265992165457110434103043512,24340129601038762897482166049318329,3763492480381246611295070234042,3763488851832612105955277448635,28337441763843861030333,276871169560024181851694526,2505885649293406934004113483199,24502408684908899866776931010028993,3733781917667456036819493725634,51628990840523947605390196854602242267859800283010740945987011,295005647258153567937766852,6302295202194275995499642712363851934404298944031403320775,302259054493771569484637640,631635859755516942799583328910709858903497,37634727007558166062538,25962752096817538851017276697388491,1197934844983480790348695737090046016693711,4107678716832425425,36601799402618561013205,32322569069099636368854,36601582976923270948312,28337333719231024637405,20528135976995314944658188500903393,51628402230521340990949360313567406127642706235873618088469988,93911516552096331338835373072917842670911875229157,2047303560868891409645643513775436011087336,253902021745186611139290601,307100807313368986607199722,307103760629918017554523628,22433835009961551177198,37487243104964090766837,163512407106055497606972960848680134134,275666374730075200696231415,51628402278411826643019284148618584380452008865773966054434296,26566049797667009373689,93911516552096331987822932558855077563886736811514,308312981777786339131893243,11463960644619845651846072633430019358514783742,85080896283779094814494657498681189887]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7490499487316209638366582093143011671499236581747724287510996346199036496683904500800992316027930761695993786692174747192693612625995512553449639542973869002702015883773698284112490354724629261374648112966123991739341084009457743546256085796458313144497925066337150424452413600020931462980606079275678869990934592376393970662409966753521539418050070476392200339263777541047245231230342697840494890404409206375549908230972957258025053273362933624644696984177958387204079515475622131434232495371624675267009204259451237685842228021601143820547548340963387412012273041680293971035549220777163378076323166519350156244918290500812535609862183240353722204906157947397444646920395811289319952338771858124224983948694195548497626554080585465273516540407894050158756211957158580857383662188236102461378461125505632915188439959551139846345620584613833195851230369005503474957117406666369770967328097918332561336379922242615349546108187460562998768584269222934145301572313120584109302741219759838732638338547593347721028855077902258120089068026638606261151780600401382410656682373208954769941995688520909921142469492562054995193085293259971914876647740077437187847929114490673417980462316649197962751218409592154920544376649845239801009789279639430928860642793083632161985088179545907744975465094169153600301406242806508930945863571545925538145274257331279132522279215220854434217404128494003852161958406785350006949133976045550862837374883711407228198258004516332908266298195738976213498002141295160735789693071247265657439720922685035389508311517022143644828548705109223591713926488287017034865962032560161736936704625432660538796004279069418391969550016887737642012937146405897731141763210565320676341551913624035570337767402365606298211265827251829092799444412500300172183708950751680825579759260022103095340224165462664718604973637948671929408176865695078253802393734858438460107355186418756321298115641518308676820548556934350040746591291421888061283287549833306094061567140506784245376519163072532652638004473850412221505413202304093274541248162406783888497531729803023758609715097495983754798390596384398388293403123427625983761305674137278246482052233637747818947606477874573682635887535701266111858101308254041659642586353113517028779142749714787155927859791390138883488977953825521093412361552759973831740296509158599589409511846664757574092229425593756898129394938057698870139927899999943443164926203837502902661888008342654916856798792866477790446481069527934159290689586177929250033424009112932719735011072991654627362064173765275225015277488938737186595222087472658461496985394070903358000291323230070933588532084910811298072063216274925397007601058430699777713179274566076523422527506302327202191319654981890861916201814309734246851418390485644924114750052730792464886102591702594713265814367579721592014367698102341447249198727462854789878516023357757062817415726025854065590426433127599625802075343526709599771060921029288369092603311190008496995609997917626075120683442441007361769322344057442066123049406729554318054448826408717112181671485818512616658245357568301639507156186851690300256646683882442207849200024090151228434361998138600718137106434727478690124007620143384119542235594557618081271970364863419187329709888423314020350034031508256771083755189244611778265518854214314707512999166601096808966324097529688242745059817576482828490946061321002006981994763561285843971568036325497611905258688278832849087445772469806149075876692419599670920437491580964112983509459041549409591122382583251610310445961946557966262052981909922372474539838326140591609766238142381269173667557588462353409541)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [696982702843971547809843369277776825296387,85080734143406172115689785660422923782,85080896432393562271902303833058977289,6302322144611049547141236291005437380043737635396393412133,6302367044866001882285380448454161382872367105770131858982,93912587211119008595075485120411144213147598235321,227305653569578170133161658,51628990870455866557937911077590516880200860545432499793471164,279289021235262444668561086,3050356800613450073411470665408,3050424501049698372592063325890,305885241656822690489345731,257529684737870812538513092,2981114375553048459934852589253,2416692307115520097479606183629,301050276284162521898821329,301050276356224514788042451,2416716485631804297076852041429,233350430349677100989064918,6302385006356373897511411227294091341256954530206905050841,279811905220486822755186775288039220960,3842681952546502449131768653538,232515972681006813938687852431380202716438369288424670157417685846663026222822,146232605647891251157237260398805657320,2079960525695456534581293459184,3723878398533368230394339829489,305895130102515090966095618,20040902579736923990031048924276542,279812878904908069673603906664735582018,769333375979725741705085644238566853447097330762557313,2060180081139792081243101996956,1399390646101479682364091882933406151321546,51628500409012275540742279102418217037114870686552073318016976,305885831952626452662233045,257528946850100063522170839,11463808172863321557926642033300160490852689880,232516304045719525601324668439062268402514241796319311935583339384826369517540,11463808175522102325594860197022595716720470015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 63232754469278904854211892170563717612939676733939603442416214772388691730178721033469643840052633624731404243566868457940238688554188604078395556831745286081169709128085475908118028980480500302230197691436483800670349848718776268152750582126367082459678091238982342115207756538951935981174359462418474712117945587514725952741571222297196826971592914591167421859487716264869538072610538805593334440904789929935412370149172833037943142056279550711610162610798478255086725436800297634509725831400338141070460560444473620998516239535668051022369727447791889703498448420759127729558717514099437240678878008327402628415150857632528002248951115169609901985178984353618109689022988020805037452911481737487007010145209125052767791523863211621565501121143889075108477260014134868752707620484933890991604763806591278467036670104792178202111131352326406680624289917056327934158628954750479890302765662575316709823143708510540351501821860461602424264390811218311445789435461896967785667091492819969852622333843052649594504185398201945047179974838215937241150971409207605103675927537941297565052392817372290083956746340853397931503707821467744875254443788073682188482960264082895794098338513564463196574063351824244104234323685605702103184573396237388529885574475472020853952771837047872378883930412908363478707997273077548647521739437788736978354133903938737582523694021101183224800651069616496793085081057549306156792884607670242109835610542672326303035799697663997925173974415175618855913063324723830303150686026500093495698205166475703376083478264219970898188347585923282799520655232049191102764391636270881885116460838508097327369148802947447038189884182810167963177170144698355173809685126670091398864267706419107042783713164938269999853907961689046560348475767050037360821217312394623973616310409770606648978711201855249965233533011987043347489769819122815394312237265718675507259941449420700351347383084141272632129962300298671145563710574297889317599911436776103828798471652285154923502681796069680577074867947767480285767335410615295920477871837936159347586947070222250438407776243622220023037279316772319728255084915792142719394329337377149771915830660187876947995378345054434835675794386873714225990215117299996333843429100375019565998877172550755326796930572237083697986436831633138545199280094650276413040239707741389078232911824124723039261796839519606549843190790345654715988878870429867813546714000627913171729374975780383452890342818152076175022552305810866490418225315928719099921758865481264051340737101198580741495587596854020778039348536055780685501518704099637267601338444588631063861149583210345411314157863149114483932830903798000368602592133870440079032436536776673678645372170926930429627550141832607091968275907678873569366312954592803265693191006293332038050712151499029482926507626477467441740725069921762814066259845330450232082655387873931359459641471665298127388339867937678336920515367903310162975064292479699919396513437473378946381)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [170824053479184531538585410738063779897,51628917271756327195099470935092180982481198496881778655275066,473913089847716669783812155,2080055731869835063319260601358853244463164,1747775317402283200554601264791981019768899,17850382531872038398223483368843334,36601078573765005453384,6302322144612387684414605527176434385616326604075372914767,301050571432061099081246800,3644650234838854561046080104530,2198811232685460106325825202260,19959772941322317524549829649606741,295010370147117773816506455,473917517606792294112372824,6302382017950677957716288986253739635888274180968696555610,769326433668504344708636335269886656440007307482671195,84415795567535306647334745246839351390,297424236767143569740572767,233349692191672781339011170,2436499347153718307328715696227,2456268905473147156973986556005,422939870949819200004691375979349937968673592098064985465332836454,1176403965345251942687293124226714923769160933329479783,1164431343932237185981368538077103133272139533937420392,1221301295644057280334510322361510845045921543087237225,1185383431405013010216736563912675473554857344911059050,1164431343932237185981368538150854840185069895974955115,1176403965345251942687293124300466630682091295367014508,1224294450997310969510991468825162085757246530897717357,1188376586758266699393217710376326714266182332721539182,1904751845209731415285990791545306926756607098760070119360603075295591004983470191,232513652979703541905371472751491747991218786166482359763735601397478084257905,5513815960464362985024489878892760730825164555835027241295028731193458,422939870949819200004691397760079876939919166756979644015831033971,422939870949819200004691397768056218569364740135233487765328046200,422939870949819200005226653769099320250401439065913745988076644473,37340209683285479630972,295009779797226828402894974,56377825827973983316095,24015492194255641885658020816922752,308312980876996044913453187,3464723422820918886441355246001010463090239743671499561361245617727622,32765309057824266594444,2139382853850607218198875580557,2228553225847157128277437032590,2466273990020326920764349261972,499305255254859253689559189,31732093114755835898006,9735180998723720801429239483482101442519414414850992056472,2525669716493504679048043243679,2179031998088632935745348806819,93911739766462596016618150639375896385519728502949,93912587222008046770474299395658189263055181097137,37635645818847963883703,1881890116753464543982989551801,2228560484125450226187356776636,37193103907133142902974,1881890116605854540605524748479,3763492480381408787072150284480,24096770410870079212746233221359809,24096770406034376672897843399370951,7449145875023738987270514513097341836148746441,36601583168238294182102,422939871023390968089613487448141223740934934797300853528438548699,304675872088281060769835233,304671740017608549830273250,769334107221160800194909300060874344525284692114843880,6302322144611049547141236290995533859729454593197200419050,4129922732009881348442291054827,233350430457776687796889836,3644649027684030510063299111149,51628402224535395838306282252652785758730488596920317691341038,162181394238416001906830512773964769523,85080734143402544896157597950016792821,10385831793732464303987615941830902,3525793483219698919139366250744,30830530399284500387288126004832508,36749301304219057400061,3464723423423618810590113689175172905129167533320519477368728738638089,307103759260823717947418891,307089591692866605198649612,30587131566004843986059042055268621,20122260003954167528436735651096847,696981372966463282975253967034955984939281,10304672454430092307594128318245138,301050276284162521898297619,51628990870460251152080115145189270287414189876521816754006292,297422908529473087269972245,31436548934595548850455,13203380631230153812631440553786947424512911640,299844891680750355571583258,51628402215554102589173774799054034473167428563495233636313372,93912453390289008142435589961704283354749165938977,4107749086650345763,304685907117057158765914404,769323143594773142340055388847716344616182448827705637,4107678717906168103,1257898209219372878658545166633,6302322147170506280491537785118317643562062305285027178794,31436548886215157983532,1383027183804109728414181303847047153002799,1742414550712543311365694039496796780407089,422939870949819200005048247804851321080592872676096253820496128316,20122586818915908034979266218961220,297423793973223808626895176,20122586822542685313593388487682378,265995560126486714467395915,1350403942564537838235371818403174439135570,15603727115958119754047523351622503358267138826081107191922819563727937905478354282835,2436554964677522463775326415191,233350430385732287898364250,278653097741571844205485422231952243840171558717866880473003063775912540711260,28485141944798668761437,28337441823216415058270,37340155633507915409759,37339507038180726319456,31436620998791220078945,37339687186570310461794,36601799402593059121507,28485033816619727235428,33208012896797813877093,36750166096499361032550,36601799341020407966055,34831578539479455082856,151133585719689195734477161,264782354121709476276447594,272037974948632716422621547,372358007833314454061361516,295006385127909912807778669,769323144799105956481889979536603019336416075699235182,93912765622525114954224179075152538504194124196207,308303093242002159461673328,259946060457416992473524593,2931578636846685117654940920178,1257898213499882300444222695795,2446402867910741228296811522420,2931588309728621241824291498358,51628868222919553293215703944752379482107017651000356596132215,1911605516941799369802299386232,6302295200001443682009189959508538449524486198012721539449,2505875973606628843156866247034,2971207226689175993126226372987,769334107221237048035898671647821806283079191373326716,3169280050826692272139925956989,3723877190198438989235613903230,2228549596708515042955090209152,10385792179652536075982462998849921,9817805478960702433045069677341058,10142205125085246017967721440160131,10304702149267915897954249730959748,6302367044866180495143301539926327998991754331966756137349,10304662541229516724192953669790086,10304702158946406058651975116925319,10142413171556249846133802480871816,422944692818434642445785480131271950650103418364819711391784282505,140908553385004486398664453036908521867,85080409446521439331226377345578445196,84416120105873029470470410794578520461,85080409535653122159773757137777600910,3464734949991142157358133490650136815108929922434226553577651286878607,85080896432375420562882314983457565072,71786750255154611560057517348058442129,84415389889574636852173257515528235410,83086648671663730686843616574586759571,4165734699945723667476059191468115420290099453700105036749273714338198,28383297446411964371340862567895930242116681765369739842186197458035714455,769331914790331536611768289054924137033256029820070297,93911516628322240958742146756086889431417329330587,2545476756679745222442729482654,1257893376614931234149139491232,51629064436231061607170788833015209708728974206222597800896930,6302367041942463406075023081291130136944809146891522845092,51628623008664679910724448478629380253157008338427000309197222,249913362864852796526000706704977439144,2416686261453242189236016425385,307095495623888467509520816,2466273990020326973540907395505,4468072241212074419,29856974733472189105285962174605749,301058835699517911549028790,2476177510334555939558418131383,2525699947904433569438149093816,37488251812315718527421,1267801731894731082500184091071,307095494650952598994856384,2179007819572727036320462285250,307103759981399656179083716,5709671415985387303434368606771769558005459400,1350391974319635105628897405015224504068553,236973665295006919366977994,286548627387671304760994251,769328625920911351701750874124067183899456214423349708,29856974740725743986942751649835469,6302322144611763187324467251442496048068508075481393048015,696982703330828668123036808334367241251281,51628402233514861898067357093823846983055987386795649181985234,696978713942792017952130642326770531477971,305885979562621034836044244,265991427100954327108987352,85080409486188720408187519901994625498,696982703249649508479343382827343434721757,304685908342177012886579679,20446778557612594255219891671804385,217632033277260507711711714,3723878398533872721526152505828,295011107998866309462501861,93912051976896039329173278867974479771431093971430,232140323812314550784960999,307100955878227854523050473,295005647204103772118821361,11240882421877587810229249363395031282803452405,307103759260823715799411191,2456268906358843221425735903736,259947093583189105867467257,251482546468226288100485627,1901671768758992858270928251388,166173459780896683451999504693614684669,18580588891685198243372750601497087]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 83284133636642222763489984552540212617833200070937062719782514514852253865121690391088142788070679586509603170024106347283406034502036826542899809702133815807121871521513783189451123380959897374134213390285038440588075488104002521358740747549957980076857445688508419267964289541363234088521871702825938457442106525875501123465207349281232589948053291965064043133058151558792101849722360335379822426011960921570949342049438349831552007297818628191095404563513272098784942562119155612647206592707058613360325971942899971716531263979210955975183196014500526768493890114004148589063254614038376387148676254377406868957797570024206766382948106063827975293068471565011228261500763827190473649918962499054361201618815295555018710979849418578314336602940156430886518348302174570551814398907158809089128922325713273559369856260460678288351980946149547149297885870363954952604151338695499841501064380956406289670211188070123839838713772147149161634695608949499635640249850357863812834831087877237138962275351506930598400032904831644208618197259185740250224860976648669968027887856996982943576724898106138871936861136661684621698842152221762363585623355534027222357681948847743678937761262431595531330206463019070867540205524224704465983256146175907788112477357411350365181803506226234982994522556971238287002776673413142214908739869144069074293102464483768159884970824101647141995953236209751746474904884329502346101433419606958652639193856098324021384895464021454090734212625215884276843807586414317588943577523742259090368289926835814943387193033838767847199991410979533864438765460010414406414356554879825037844586983165116307206354122408174243682457963560967442471777915487225270643622204136337743966876748917557920351724114853918874076695340048212770906092379240451850445158267059225186861925421913431464240184853386216416102372288860008904986401763872114900304703342744025832448907251146349208072634792598100437683996083879449428752669428187448489143722349529837305004208599746607375796458448025375969522833000852812879909748319218907973256533047168056510695214826787666769354702825420353397639498413521062459064354386163920583829315554450404882353476725532829639100980391379389246809233794573583040311945272337513021800357588003960982043674811606863396513413075045531211145770459925761713200407939759824653325284271678484814741988577970582889377679541549966959322107603366178296776173518765883668625774145460458264926624725909411507555570311898785456535491381641264646974375591696123132897444624963194528601381851436927336215197372964224719004893663156638086447344190140202870798262985746755721408782309977183491223533690278331452434103894654084682555015082615943351610696868030057330211198256344450216824882092311108040372548159399400440763530199205741403676426042340725293230647871776129368494816454080340075388134789797475095379139801113267117208719338444509245764104996999232401378618350449606996945576741581103891002521460024323375708722047629125067217563878835023618000764498767684298768661125279921454672838658547100807247992971917185401749064780390645392363235121433159277778928343879911863202646057605618075442837484908419703321164883205524366230206354723618302910807142054848435207233888142047818248022486166739497476371245585899558939429812209723029577850506708439309126692249475064467288878479416991605335858473295005550507801960261643896541531577952901303697413424756649277649017397982420064149688067891850737923461280289611707172835662367114338704548970230950300653354716662390862946678385390503663849100521857381746655978915599032180993983554788310975287503830406496489373778978921066358601208221443176085580701140184166569852051514823758505277908685340632538514938118918754679354156086557944734489196562384871244674120312628639095171575164165353148177404414631780209384177453144477439955524071034152595390274648294334353)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [295005499630151179220855298,295005499630151179220658693,15416493386689754300513593473182287,37487243005999187536478,308304569143664237196782186,81756933848534357692519516704634186350,268409131580566560356215408,2139382855178826843498389613170,166168672528053819742415013560416152184,275663422872597879206488697,2525695110135119783458046683771,301050276302181319259105918,307095495119478693920287359,165507384894864844945265952432606915221,307103759981456849305905821,307095495623939045312998136,2228543553112470649139099871995,198284497220412425254906631,1911605516941799341214456523531,1050918240884522394712243288145301529111310,135287524030577924786017994332499754772259058795377508064950327907792260711917986599086867,305894243776030252389772053,304677643984648195789859606,3783299521305122776650426034971,24339961177118580614634365438307100,22432411854889262754591,5709682303027043301730011855023843929941486376,307093723763662261440523052,304685908342165999782767409,1399390646101479684788437802923714657168219,36599511303498198395740,28041933645486076701534,2525627403647438611418224438111,2981114375552940355938724457312,36601799290461129059170,2297888753102746234881818405731,3819448341754456933,232513652979703542307841626582320965786340842644500123279664080488462525180776,37339579102378276301674,200059199197423565285722829818145581936,696981373372061950192127880814220390214514,2139403409131369572242070612851,304677643984518454491655029,422939870949819200005271255260825934129870164276836657628540349302,301058836564314606005332855,276876482852898320895093624,17039446328262478748656704012184616183400803194,287752387272158597237549947,296214868225642584234437501,2786653349059756630214717579277670767358059192866511327661473682325749593343732607,5709671410667825758235521492866316734339263361,10385831787681637027841510403779458,3723878398533872699523302992771,6302295194520812542019633244270232731124625779575892519819,302259497341767516307958668,11374741344233143026665970424520516869722549135,10304702164991035066639934303808400,24340010744287881575528233358896018,29856974723799011120373950611499923,3763492480381246631096749009812,11463949755583617364341655146702567164664392693,1350403942564537838235371818387785034738678,1372180688714170281161430970728140613495799,422945898365246840035863351955341062065309705127570107159700351998,276877220794718876200479743]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1422217032638339342316432842756812062723995305403081394892790956040636178603378918651354867641046845954465985487650252917435815049623051733905413374872769214728465793412170942388047127733130695520059060073270381637968143066961052447734647793375026907673034109571264952324154683479207664392985168634281016789923590196521731306239102170307543364855946887628196244901851549284264801889414747074544693233405369831290564269148900302390826495878684526615304351018298517803282227408691740952166624509070073176964822427401413084601849003360333994982855823226128734593864497839836508618828599268774517581728649921526710424380430279001504213381682570350599527854260235446105647524547904904256812530779427451946482942398426851900412289107763409723838096412150067199297414473415586608842441989754344272578437065825113642823272477792752466362035071351210804695744427290989979249802248572086072188425724734128762635112926160073988809374657033654440629882544488147047221057775473470856134860060961041817431114725508517579240405525598582020505987803506429694910764090911980164498808146200068661665942403769336766961515414229515637600043498685289853615604651113265020414204998361328464773653839653437501444690748307206179820353933155936429152768867588619731910002357669661219093691058012637151686975687091357140542266222303545987604468492195448531524400632087273168116447537906199100538204918180193025784707691785122024436723154360172078381159865648577373866610982095087380762312845894798279425144677327380598637508836314726985220661696203176646494996439896659024013692793497987063508949596238944027728580410431595933784383483431919430608721115884857749256124600115609666604005995398731029697826140658482115458330960150783784437050713280175108979225350665713283555223308618179034194519852830037982887660962229422064723349968145777823073513968449876493405692017256378838003220388588780957336310978415889490254972827642207204746953652624011768310211211609123527153855882351226937953943910733043837927153359089300445632663325385054156347934433295792784371849148762151693940762284013768270955381345162918393610569459284515862600801194736551539069936464412088394163522099929228557778456533824323005511202842194861679213973766491921230332686279989084688514012153186511409836709965311717254533786105016356673529823312129974249580295523741245086038989171699460236201058451793862198107423323845673449537974074015287528779646198899680943878212297686026105878494398123159830553084102541589995470298661203431912143960993179614701809911321941794751554194866963543226386234603887931942952907147521553427756598309242425670860906262629904855168068512229554208579082993427862138468921686083085312332099283115213480260004902210931121560632575541365964653186921574799763807784085399213567347710758221146706417377121169408897793434176642891576492755443453568372197119214459853862135784077660018059663658966275358870097311975626201006272171821724059077586893048388208341348628944225223773101213959829175052576743568548982292522196533858639216708149362756563402265896620627071717849546616370343480864085493095763240389624496224014814448170208251914662756874678569816622)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [297423793991242609478183936,31731822944967077964815,1372183346196160403444038376645092867091487,769334106953551877752340992699792780046616894033407036,769334106551931549234804177366579784515547593711070272,93912854803702581693889870455703607927363792579674,276871612317917347922947164,2476164204180808097878546820189,308310325320554328553401439,11240904201946239534567874542024647284098215037,355440572648317116497341615,3525789855851890149130914540914,1065671462589152694146249770620076824240786870096932282,197400175209253154515704488907918060992,93912854803702581693889870455703085509807017602507,85080734143412216007620714575462936012,10142403264402074464414031326227917,2179001770811017834515887467989,769334106551931549236345818773118052318169473208823277,575682758602772804609030461634983244063472894357950533896046281348768718600930622725609718064174282354175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 178024212801225767706329297475098542954977777220794578974611454575342033301568695539202480030283570370001555998050046749420479432339901456647014631871559085216883323088179376709122974698277614940723776199400596077715196678530994167657653258346662385738694710212310173528498195582110049462678583177665135320150373958873728501120721669202358151376108595673089850667860246153952259393379627286853632584500394775048459102148274810351379083315599833454884389930587545752101647932838050222953298121700269806609051422118720160674265298740451426045775632915098883333407211209383040500944463045550321077217471929569923890363712744903018763759435138157330191130995789872453018798600829198196880264045755399865125137285778840258633559120463532002606689654401642316349471123717134521109602805252706818190734908860110988968818799611770138529129103111880420877647920267016963613620077855396622898528348945550652243244137059043032926839671598047385580877284304920115934492581501891754775726648245053626496824296853477679500974505276475891281993120227489806441922953037373522916274721281493516529250843573558668938592864546825594972816724641046046348003108217498446296749140166326256211710065051368436764022169145228848777851511090550608965500365618601870685430421134291531151221101415022257686497498608316128962053233602943684054534003875186650504260898462564606510877495592150582769370126493388841496422534421120403864142372289963961830063728252911903775491055417323803940813295701334527209969568230736072145223870822214078939940588792676858664465393167580306568971243602924363391069433709652942346158457444246557214579173961847081961766147570640998775769069267612469308926824689321660117307101069226847607436438774465105100063928908955931563232225599731219748638042166128513013416235606594312428521823425492536383764625725997709077022391191405109281790068053074702627086671029560879728728577648064540187255691045352626204654202436376250648438180552104006758393254664019465958346888853866187336862762981852871031187346104352805418412008019439259061417042068916884958400966293009895337272678608354972595002131927414433088559288943524356793917727369333197524524357179840926474791083344863875545031288831882152608755044668780100448948490948171080465304454393407271271633657462913515895250374098007492136446919879390720529484276781830590475762512689615322302066930400614416684031215709278575121124061621373362379223271716052220486199861839426689821704793347791289106272059673763746305486004204151066848350768794379639921315660473215443004528113400823983582048604790837833532902162551173248380358537793017612876419711619190231741555733754994822196253794647263587365513234766997922723904009768065656127729998063020204287051981590057488021558560620023639888453902922510308478399701586944904056804931649780855415147037433985062420425527328553926002481327513368459990543904115282514)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1238086335986581322532868075026,11463971533655100304429915827112168847886822978,51629015384395650293525857054199410843571635872479770613952068,276871612317904150830624326,93912854803702581693701681808477109194301237407305,85080409535653122159773757138315390538,290413231804736770303191859379286350928651409861048667544013828845230218227280,3464723422820918886443913409187686098211966309332993727546410452332113,33945342142024709746259,32026880723170248699476,163512407106055497607063043837954633302,34535710009978527067735,2476177509301538271429878001241,261159413982044247963119195,46773628212524385550025231023449312197206785273437,305889668929454577869041247,2971186667128732985183248461409,51629088962142007038576933289027430204808910974422278942797411,308304569089632041884659300,305885831952613257985699430,279289906697023172663291496,295009337021345648611602025,18256278320419099347183525222592107,3723878399419406447471489756780,3464723429047926497405528741122937837664995018242925186198495240171122,36749283285416058596980,2505885652245102110209297264245,2228539928253491229706305449591,227305653713693358209019513,227305653569562776970374778,253901431413351854534930044,28383324416231860076547189280137564598850744658477449017608732904349019773,691536856232048340511687632346929394364030,631607277945756658586032111525663819476608,84415795567535306352132763886609215106,84415795537810231953065727845861961347,37339579100173347761797,2228539926482603772239761649286,287759176754980183470485127,89159985942955773427833018666789895059696298274447,2179031998089119331102979894928,93912765600723781737929349639250083599837643976340,1377625205448634740013510307810306161192598,1355848463355920025909220346250006740283032,295006385127916516319833753,305892915628477941418536603,11463971552267700106187259463793771688592977579,422939870949819200005271320603016318921379736667338752755588443821,308310915688428879440490158,11463960647280897791845170907608183189181607605,33832327020622881016240913838124726,167502525477800362327216089487285268152,2337507670653596796545680420539,268413411801705195739524796,14318407026049481629844376046253218470037204670,6302385006355749275196696986098681421426015294252066844359,2047290268588636417399457410917599030324937,304682955638128525574450890,31436729082983253716683,15659902108975088481510483129446098,257528799168047884085931731,34156647478486546852604745595629268,37488323869908682714839,4199238910695999567118928195288,196746352562501594857970170831886397146,93911516552096330608619096438307733104225048309568,276871021986040802896424771,15659872394787220599589610325225301,10304702164991034832428563350663021,30832986472322295404128696368672632,1399390646101479682365273501374838602968973,37634745028553745444752,25962682755250377431154673724075921,769323143594773152973473271082141962223776462864101267,25962722369331634563323470496051092,11463808172863321557926640705134587183764844449,769323143594773152975177429350135382105200822587731879,51628990831542287419681842616560664144745696902478588024237992,51628500409011910120709660622662570229437419810968129100820479]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 996839381696986931058656172111408616886819579801834282192524921007250859204726309188379057439107292789149250649630312755667074915113432172941213863809313263194780447212650454570718789475069955260166829235200158012641344981450874773818652019450876505275784657989551981629041577616883759020540533983469578587997040744271750281866268254137188845957379580518803983900314406164070238775464610780313147432562164474155633740989471850423547800158988929207721666174605283367246624786822499711823496262010060349904637748240437523188220512772824577256768683505703843606105990349885557527225216340296208231058932880958092878722517642990545598887576304820016266460202817695499968700217744882575142078581116359917065075014271797580123031538753462341346273406802474204372890630542372082994528039253905949996049227283761025082506149919683091989165919973483266803982198290040254404543888480412043988235135268533869451844249869985528270195796193297046484641561554956377673373976510353246165850702684278321326858959105052878351157949380896460883132118273989215745671055770666690624870483612213546232461511750819997962338190849616293707694199108981045581303063354936185107412726183423452339776009966120538680301799090710460434604959354204816586987930824103577610514196333225788732115838421786378169058032615565255135617831718342210860466601969660362585679024636679673352895576728672845111171276437920862770325455027095271047698068073405134930771196228413354587858297626796816510261861435716622215027658669232403019828140947672424153354159753955883828416551239649777642964264971318469828653824209849460109461924651702520277433324016331417384209632507188473130395537562417232090831651654916223947133668183713282875907318374753387680347025116633135079492596783869465798712069446930055844753894177087383452850629890982690336566551138333621278274939742561865240760599100380975387518599177422245486738402322397520452268861046162362292749471569215048116807691540750751878977044335185286101302593085013917509209684743985014616853462259264483405199352323156446570863583545327292857540829181877457575630964150240277150396389863279869049341150850843344442949616767470739865623654051906373540755168895850680574214845391325769380969872350133247068539403840879683311954470483175412250672612091138190917363760833082938567941540782342397580276901057541067362227905437282874181440313137651188403756649119902470110511912951677302553452642080870600042869262816262890309173750799906063594040249623717127864185706730604452909448172210609790815403715775557720972207217599184356098347370648463932226444815713529842474298242409998278154229384911157828879574021532031084868372597122242200096388080526350521069041579459365603030176293445754893323814870435076454553219033569075681387575532913973359783422656019298870635008002635496993497798310495948371895770108043832749153674937742120670935503065790000540870457740990551657974793061566991028465022639347264649338181287479723611650716012830186691572771895100465075680164127185874846616858604401039042630877797164037112442361932987167461932719545875305561294745803294797676)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24096701077766579878466458955329764,290177175950145438522716427,37192960029470448070924,304684728561435147316408589,290168320431994189867561230,290170534095339431124185359,33650104151658129174800,275659882268902548737274129,217631442927400348351377682,34535439787401395220755,290170534095326230542201108,30107680711777067643157,166172485690399667443894345171471872279,166172891338591740477356867312026038552,167502525477800362327216208232658153753,143603999675934075035069961453456411592915152941343,142142498038603172116866276620740128573259220398368,149450006225257686707884700784321543671538883113249,145065501313264977953273646286172694612571085484322,37192960029468032151843,34535493830598265844004,2486073775323033812324343787813,28383014279748967517745541107359832518459324483213178682096631029965599014,673073237361372434695372299669526456399556220194705473790897074471,166172485720110228386743445378624303402,35422018535405177450795,6302376029813362012594090433569070964814840178023781413164,1911605516941799341214456525101,1188376586758266699393217710385998711245045704937877806,34978161645170424459567,165507384894864844945265943636241461552,15416493386689754300491601089573169,217631442927400352914780466,1355848463355920025909220346241205811982643,167502525477800362327216087286110662964,5068976840456377428412484130022276360614779257851559910554966350934400,30506011848043778176258150432551297,1742414543410420289690667406260939118129538,93911516557543508639305788599476367591999857275276,93912810202212184632643565623011527368197174243753,2466273990020272877568820818346,20528215254728510756178784722497966,6302295192328381538461020230939231081656265545424048370095,51628402215554101563072680390634730758499556906589090809524656,341072270846062605801004120418506730068941172914741227326355937051111907471796,149084630815924960978333779584554998945739514884533,143238624266601349305519040253689866867115784712630,145065501313264977953273646294585220641685700391351,142142498038603172116866276629152654602373835305400,147988504587926783789681015960017786680997565477305,146527002950595880871477331127301503661341632934331,149084630815924960978333779585145366822488351486396,144700125903932252223722725086996517763520553857469,142142498038603172116866276629743022479122671907262,143603999675934075035069961462459305498778604450239,28383014279748967517703634374518795710155311143957937077781233668647891393,6302295192328381538461020555497403657043402955893539746242,51628402215554101563116241186872280584126593857879124677931460,149084630815924960978333796512025717133332215804358,6302295192328381538461020555616262831827436710786999038407,4152254726612148347578725550054792222979240972660389114929251946901961,6302295192328381538466338035536577116754231833937339101643,41524370745714852664093935180867772808046030891932715887639191240469426637,2015941203096180033475428735204037350002811235120070353252108383344452720543707600,51628402215554101563154360788877101215895832143778729912218066,4327494379948627506244061281968449815044573074589305495796774381695444,51628402215554101563143471753297890493332487350054982107050453,6302376021407363490276614043289463242456284909675406668249,34535439787402737398234,28383014279748967566875198557412227268840434893111739681260135905358033371,302259054529776177244975580,422945295297502812305895853660876105694623988215293550938866102772,6302295192328381549379301098093237258632822596696746013178,28383405305941874711010434003993709807493863762254371889460933351175401983]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 537712804731600551603572905751939094883573299462763446486741458684424656725561532785232267404381746965484083907987702375505093069091136018774493945959744567438916922153539725901069161910750267823507019590203918460536751677928838842567257761572489536620152015450574861111579020497602216872138949272410169691419681222194639754328922227667493392848861229575830969816573853637039334159220724109866735081110187366675056350155712299132919652731363986094308626659575201241092570931074245098765616212166825965614011721993194793623968880834171259512335934490255960423908254674301704217290771482790891211928282071556308987926161851413357501639655966199254867064866540209248542050576956632779497167868451407364388905983596024225830192204128083789083034405249949394321471078309311597291051750654911770152366305170727549395783377161440241594002122144588723805638847361071171459628637166935021953187621066820684807721864194981997503304122298918536733583741616919991944442726853471087239810972088651337968852263739342388141746312303254938635329957176949479033571304618073613131334442978871707860678623280278207119736886054146945223418624630433694728232442816321634041638454127280257849417889337772729799027955886907722913292725678354334950821550063777696044976077238439977860288879148957753133668405845553394034228464684943732138120491379157977541831132693143792453036929374541712858906903731103355991100768287250734553448784983703176005591231348693583033317723141577802052372662303955038931047686472568982213451744308408379749599269255942259037666027620571114545690659381827059542604423008590086017134381622485625195208443054452824174788411886018236698642895527950610477912025076925494273561109095808774163564737962874696045006047285852205419678567671895007248292196805244184925331377946777141677951660356291233363752222246021169743833256689396200385980610714084467885029687512550634432816236864594364614714465971858742117690264046383201059686804528316361194119358546144220746026165296182687424187685489123349774238194227322034646392792664517051332780436508910102425994370650145549939007789492112785123017132918791896328477332600743955208971969448446675326746261268783978557128438126228708115263509180972034853799015098879459257955545409046348630606052104524099190219907701123676420515172600141560587106599760927727199788657439092871673416783443332154087846114849967258641966423901201656477285729500247932534637083493792308076133200687944735136764901407865510591761559234362732199640791108311941892221432562215843105724863859304115212461960435702629918787166716797295832733352837131558660283649569443517844223008757022212369606370125958392417269318474263279915368869218988456693254939749318968853268594907524415483924090770108597493486594792317055451730994777131756672754483217446781222584318979383116595131204198443335106574588811886999672976388021326434795284662585860074094459502794606729629745429861519544495768833649414680945700534669218239477939380688227936289584480813751193409785815545975634685249553996924423677700340043438855401728549206105755730126617221319874936013844047325388747497924297263304028456498528891486916442192348014986455337019823039930345768922810451471345393246)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6302295192328381549379301016943780921883741973000916087339,287758586387105632583103072,11463933422030005159322005567972895055024534115,11463808173528260331946507397396929549136343662,1399390646101479711385101775107415573049967,89893234766345910418460086647940982112835218092658,37488324008449295299188,20528284587834667214339868825662071,93912810202212184632643565619026796311560632152696,297424236713100378507424377,51628402215554101563072680391121677003240548235855787715343003,769323144709832192300715482915456401430002680177078955,84415795537810231953065727845861864110,696970071039894946382862043457019874259740,11463808189478996281336478486690825227541459790,75109576449606548619027552336482546511,528258591302322693633308261959039527560881980185520645711155999570,85080409486188720408277585295324787540,51629137999010178523095126387373049807680400397602275546411863,6302295201462945319343414649627432244324473441901304132462,696982703574217583366856853408537700709232,3464754695040635431898870873819144786215136777522960449375137437102961,245252951054120384636087392799660192627,85080409535653122159773765935213786007,93912720999231390510141098378266575160928768406445,301057655846588688633410479,422939871096950754051889852718945050908360503187674205425115476925,6302382017950454950241704370145385388115280787138413900783,6302382017950454950241704369986919387105168363108126995443,769333742425592645295691861403613599514037949230789622,116929899736562847233298395852919775704993576170489,35450834006620917974689535563477061220185267894109214883410358929166840831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 70453539595821249809958592407950178460488495937188345843445772919345556826220624713991535696901307074634502453888703317086911036454906650605884256080252294291461471954764524138561035918804706476969379405694897428375912165519400446927995540013537131117423962697241891998491434208479250568593352225559364407914997331447283445953350777707678434745802036089750618748521998954142100783054031840932176900406869303879058398945600003349410427032086122334169499128955005056385201944962122837979999225457184122262132388358392922805355199607748611731578406560632868013877148251072914784093623054389327882357554875459549183767101093317240290299805081311021836872805580667266482808347628113681235118915198383565062252061695416341058634546316188327972976655028861195213764721011475600490405082212792995060212020488186675685811012699628278843665092433282552559607632610410107067283343332284889887411423118864794862090568287916203207756831827783523135385055175812476937759122628248743020568968206936444832446015286985698203094601806456848721858863502054138209590090403290358632752485958102731895399522259607093613299604727453965771210685812249768121136917390640802475202405002984455236442034390062716958368679214633751486950598380430654593323145534970888385493689713259221577463678201488916984144119618104671687259394658423440631966546501217799003792911682382413729514172060366943665583727295478835061296742770929396285033210577509065909325640409514528185457476513658676023677546421515565990783892285302937795739771004036419529701132235259089794141038302120299084274173223039386911793137553307398928976995317256572323326603980204623656979125710980751346718156468078806106495722484737407405987402083640010195096628827001273499046172403399237516353230581986710926197965187756981638903930965033663496960695248916959361214402676772833854895638576291360756196505084982189165014886303096296697886491442591616977123959552424191556600398891173517782989828172889912044799897028993498497161809351766146204882324619857023787425588754200269764372289570071625213502372868401883429848631754191068402720561251320597901896980350194028367430136115278996528791583457732421404837441769858917970414033632747561238134985676310258854791704853891825565529047813185739708408775825306525727072710301276293185324166573248988449814500674560602114315789240171308310186202060610082942689760226396495300399142405649184662557915616310687982385912879541857231359676080742068512943205615548078305168210765305874157496743072422579846543539754536328121198966885086594886947381245069039451278385863866841163884245971297085157459809744419666756984676106693469802231808199384860877023101726485361355989214194948666486359447693770033738064283829533256956078070861133983638187120083961474463809394230620633646469720820385413175025227264559395027969568875697858189125475114188512345478370711509840164527905994690121146668121005910489115818510887627965444508420897040673216130238643239574377477438525312295204787172605671747019100230288680066797275602485377522702024363919312)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2179012655275465051884344226927,51628402215554101563154358129771597134712265365956375392072836,305894244658825940918252677,93912810354686602208639746455962266712945842238622,25962752021863400093065534578930849,51629113491048663755864280853238292275535411839139279222387910,93912810202212184632405843654488447461043584939208,134104239033283206066746010049803465871015042921673,2139382857244862179753859855562,2436561008569273250905637696716,24339961177118580614623372737950925,20852545597975061266042681620739290,93911739766460601119939173875679912816852864382171,93911739766460601119939173875679660615273731634396,93911739766460601119939173876565536676376017679581,93911739766460601119939173875679984874446902310111,769333010648917915328126844680392323578336028170433760,34683500108955326231777,34683752310534458979554,34093276356190658508003,30256281531265033843940,34093528557769791255781,36749337333016076432615,36749301304219056387304,37339579102378276828393,37191878787283050476778,302267762221753456221336811,265992165457110434102785260,287759176754973586400720109,301058836402119036642309358,284125610047548080298374383,6302295192328381538468997302903789488638956937225778279664,280504588657459513487668465,3644641772358171363414600103154,20528254819238495739069838332310771,3644649025913053013596536550644,769334107221160800194909300060874049287307520214611189,2505867515848834523959157994742,93911516557543508639087908732939091585726370067704,10385792173607021534202577307350265,20203538195173783657722684865164538,9980015230933755707253020429006075,24421288964529243737228144368989436,24096701071719736882810317157217533,19960010633063415109118804873721086,10304662541237634246401288803169535,84415876746694950045612314105944192256,51628966350524653380803637769839519496101344272722404668912897,77100497796108037216498384104569222402,168167139336991545411805400321502033155,85080734004695224972493117330371523844,249913362864823781420832196868780635397,165507384894864844945265943631678059782,1372178029771351357195844559624349263770888,51628402233514496344203047496124993490384129368777643948913929,380875801521390047977856655496536313607189493817690939639289473750270808470798,51628402215554101563072680390878258323027776914267246526870799,301058836456188620181386512,651696140558595087059837577963088312452564520974853875101183816980,3050356800170584100454366065943,6302313165146327830785617954757858602861864417174746346795,6302295203656446638850287777283336513612987710508740425005,6302313165146327830785618684974124353745054119530107024721,93911516552096330608638916779186692708906162238844,51628402215554101563148908294826986174164123232026396644914557,30505942512520507894598563736073598,6302295192328381669170660064930477735718247317038911763839,4248752881947676631532667876736,6302325137766492003811872482217901398528915085683366081926,6302367041941571359931534402196455649548137329482597184951,1047162827056189503188008470512110539202696815911297762302712958424857277123526672579917297085,6302295202194498986615414652314533058987714642822028375487,6302295204021777446692616851285686742811976087899051701697,276871612335931744821622212,93911516552096330608619096438307733130614402233802,1047160338982605556055910023851967600316933623213812014071589770899543159693260255327624672739,232516303762546283600746450684003284831493853334317871874003937946306421765616,70273740860558948930690526940903906276466631149291655315306210981983883775004104866987788166118028799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 543575205403175261937680371129499179150163211013844888937374075764250395102184317549351647854645028546911391267096476517835425736275464610199078489485883965053186965104974711644078716740239779691015387883295877249627487747030380560863171360866577446623891334214409536484164501723328000658157265889557193408383405624246395775843496076147396142844320795090884672760028908589214773929805543714296017333338607049850412852501536266828941997201409578499693480813126105861292594013456508984011765825801602294907353492000033755253043271986650349531385460877860892998620141738397198307351659124856677858880824984461568401911927127183933795648943862019299151848727190479698735279914829772732933704084195996752995366646476615663647485664094274805581640340045032598751868664255165446968885008386983312163341800424736856477247252587456011004883355334008071218518045831690466942107923797919958726033404990668468390003726343984753796285139437112569828495124769503694988895985561063331519161389643694275894138786789218639574005942769157868948632799298772229055114226810889705416843690363028938098868499179209083247049907250028549026813230032670659452490119301858898613838241674363616025840191297460367912136819226283733724650532605568165224600335517517535754186347625245596661518077356047453263049759384297195418743698532344640497628530912591246289840807249427784492541520099690958167553150705319543372887390381279715291002923432756091856295965108975468243599726728012642439276521550453825188923696794131186951427308982388681897753235697299959668294228129477110388315571780521558549979044161722216277413738023370449548523532518367053008230675838757388107505260538491568445860402743595450085123406196714993442137200560390419719950392175848907390136298334046750308159735728771732803407101543697575318008273501993439985474893329768996296048322505827308052637214987990398959267613852205001564922486341861688527999232172799308439092610778245341141737432449120353633418502950846204827725922821952733188180516784763884423106510056391925495326256072128266132028733637964664182255808056981322002132898316583762786371700191906860874298956242664956465702449051214309612492757005618277959645650591902274211643785071592848695488360798223039710961342252227996334680449110648853011529731124856581502541690309133266606186234232796154455870726115695186532689707617200761780675897867414472954348059443974145584488754375553898910127773999551399812848950251096569934450454576195857705795389721203213446689356030363209759308877660324192682409566029168247072374161138864875450895831186437297780008016386223017234817429235063725496713420545862229053954191105046082826259408837579942281377450500445795703673672060909828809091848272669908529869698997569630651547273389664699480346257524454005454625733022911157165160553256833084670755177880065046276136348008688675277201088288624745342253377466283788111156238614459587170253707801339379354845699316622808645476613681547617379890757813704454522419898342472742672864607832261062708175866713895634892306424831374372738916235077012223882284217765043032850463503694985741780764362839567896084055055397662284741327632749817243476546098086107609660720912299222454968748627064262666801125)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302367041941303729201109637850196941842436446115987764797,6302367041941303734654932104555706768366756814446241560363,51629137990025230137310197664935392488406958487396846262335293,3464723422820918886443548033734765326016177580545105565329735365211995,51628402266439205229971852359777065165840872419508131282073439,388083932240323171526817633,15603905006986830146495851977800010748218195955411851926394021522069647778517200189439]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 15497727516834760575707306333986948446756462944302699529806041108651093017943450800969395749764930957784472672493761012254509282288255794144654970382276987702941525888075699968100960250723336543268185884554130244031227561380766525831604677429350657857789282931494015039447934512141440285819675680010792443074679055130018701966739928117112222626556944848394331192728171959254705767421863634323093395150875766931167548592840411040597731920265489715583177982510324656782066511661368286535200776306329413713198706567614639305255224963802854816639007869750764498863810120141870864270559562832109669029807310616171518802359804456523945229507480752760331379004625806408985451203741282269638770245614065588534380255923449657917108883290047057623635680957304292949048463191392710375045131835701983711528270542489267007633493696880115112748283183514214408694301303667909775999528433240269048089971925473477529326880760945501455911630277955567035737788528785227322689850545781401673446052951313313500804864184681597299352478464130799213573173704557480684321741533494927963239153272917398484423559113092704803820331059835762323999287916699569008943687001960508223772531755253188475134145092561435728649231794896993276565926710484724135917046981176687691377905067582699215290308762568409832053694884353244586598611906209999505271253753510548769072855262243158823800489591842846030539718881834022947818559059153375126728700492396982036838231935513116950932912989907892176830641659875349865820044123556319465354326812024066071901593139652842342912101371080331869942516005404989547425392204865419921090616704322756257247590899414922714830141585309808313291959434162742675151631269835696574257014035780982687771443076877553367359921356575378132738057942644993468887761372560891012210211021688586277972294669332306011265102762345859525069120399828364328911104459511101482427648934807557108636401161430290122248822720723540875626977768504036253977259854122592943996125071341737171081304164236492907883336805712080245798486852986019804541401403118780247161437567620591623902705418670462701597076353553749671676836002717312353279983447282902996305087058204613731970000085360574038247921201459309366451250538385252750054780594540737166321776218054809785270872103017203668061034878461443969187458150495746668623589358180809498490327076631063605478870409882260789268844919000733434210014048964100777145670396400284154906382912890819497339512014209800070217821519356948181690251715598799757685001847374051111055764807212971857651751169469653059101015521026295059196838968032617544639042954644418966503530322549050803986297813130229729544695493141280083324320831179373748381279374196029407978721146482408911923288444834422570240498886997317510685038284559941649260)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769331914299475552880426871846586035896136960977451070,51628990807583160149615490153268753909525359176100021856942170,93912854803703246632426107896659319405900369016924,28383014279748967517745545492355197552054079283881894031372534055539980398,10142274488417794773575698454853762,6302322144612476887394070421673219245889081789674580916381,84415876746694950044855696171990300833,29856964829951874786120403130824884,422939870949819200005315856747899600798812645109194393176991840642,51628402215554101563148908294421337988134243109977731988699523,1911609144161980080254408767876,6302310171990171766605508224484406449808350544420532435335,11463808172863321607497448295691861951199361431,1904769038399179410936075212665805928129441789644144663126728811406438597873940896,310731275904538819380918689,2337507671391592660293560711587,769323143594773137019167538370131064927827037532600741,277154422952948685914143639314405407142,10304702164991035156711926851221927,2505894113692605609086530795944,33832178438796863478068328027961769,528258591302322693633308180282630267093581163898423054524381706679,13203641920893782702312004390577990345501227452,3783299521305122719464814524862,305895129976396709213682111,267797589375573450884525606465503357852691031726952347624024603354305510128066,6302370039482856865866917490025352768512429359941872302533,6302295192328381549379300854644886377551877543265517222362,340167645553357808231448748225746841474541655461711669020505812278263359519229,232516966330246586738748822282521552989881215862364236700089765339381598403071]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1982558506059780569200118745353567927554987721717479216513222971149823355604240447327556873847662275329175887063016908595198202023118322157639741607527907285542149748429738436516028212705674669166043604806145778471096444528901565227082099914427782877198045065440901279207897214372388656998841604098289071457984845209910331253709269356761401489457305030001601486608361496396843069958751485692538041468343306321070318770431186345560673844989129252806076992419701942314279460591352792186874389993510120441816149541774067634943602360831605950419273583608862878680212821255830528203092276988582369954213235905300362289466131361173125746355791605782097296291503215306754552165356072960626842155668077105559523059300240604649770560697408349537555568830330603496904103364983357308520222037643895143274592036838769862215256839433541406732194497705904783673105345849166329430956647251486102703598641055326612574850877099907104406200355053650223534212071705468101990529067528965710304771170176589166466226498798629736388784972174137424587804935795785861166178865553334234398784911228108998482199847861974941952684781180169556916590726375160133763984268214672495466539208227883334173633726825873993756416153670614575932270540664144990631206786430155244126380836984224418960420736616498104789004143124458054173913274285075039839259689817504678166884093318960976332165802034633784093136629427968876456708770092713121411266230496048399756310092818045433419455570246621113443512354126989361489596101734733771710784370519385277999627411963667893402159165385557949284821716017507670974961550438733150356749737197673457913729568211097312010713356182775239825645184807528635269577327324648774574494291038155078417358143002024227195714016078630569764588679227347606289114180680565315335920534392602722641122184078947427002556877341046096887185864022699820100941184946620609956640579041310866888869652740923063765933054348805050817565600976987398592132434045069052211788959684473677919376098135708178175629558475921322623474458920668814425585118059264823980792751305539633899067867871848936205604115210973971633562710892115713412929595033390734943536538733245028774602339343710159600437511781311620356421414760103962563905115565094132419517079201641787502717754330785156070844930735972905123822486412399891783294458334364551853024455139844517597208330812043897972874406692859715034467739423863294502477273190155706561065219315044445891826192058731307728028401467012385030780090096003237048354648760683524864526197948948137904680564861650852502506794147554505284826212674639764402523395258993830868454061123967242944743327915194909550557474191090401366771648466931005304295791742059565525970165473529572672101362804119424747514792125090463294813154472341698824637637792667057091077217832755377786610588832240811611318824557999901780349509470366695833642471234404712932108991551444900378362354388097853331928420717588305847746207708736123774723413)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3464772798604632992659209209454346465157794565278921387578942708562489,93911516693656455407493004679822475812157147888186,280503998127444381971790445,11463808172863321795670380519787460142841510511,307104351286022946472639088,11463835420710522597648824935996008322481568371,430394269459054414750071412,93911695164952258101486498509095107965484168166006,1306842482686674560739539740471879649376889,20852763468167682273135181439220350,769331183548673224307678472905601120626589717753019010,93911516552096332150201091532886597947988160854659,1399405270692527972317197125692374415358597,93912810354683940669682271351259085763639877352070,6302382017584900928053052608080373909258734365364698004103,93912810202212184632405843652864034983300712643208,24339961197672090489566136931367563,36454243479822439201422,11463857198782330095878226275829835908439653007,769331914522689919145916000531946089787940479488539280,93911516699109613584927161724761444587227156101777,6302352076164582084033666690232353276889257676583329905303,93912765617080596840060631913267160775589742557896,232516193334604735152593164136812009676973286755012042292031470201615395076819,30507289402164320688701846328752853,93911516552096330202921346859262470559290480147287,51629088959147388488627806367742792957370768583759468392922020,3464771150086135069205361128399463959800782528239982720363789917371324,28383405261505819452271556413770409726152507898814842952257973076122942412,93911739766462596098005285421694552735501755136973,769324606791294345543947689579379604973280558937586641,11463960650603968118031988159361214846554389459,93912765666083919215940230707185355894067230456788,10225579580571509965745021305427576160838980830377078963165,41967578841613254495144734378780849946757133060615513549008599486884264932,12283131509670412806742514451984708979117078439833212111812343436867762006187181542134858302372863]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8499132773059331431428416531544093360523158941243116466561148218714215352358366597516888954145287895422100621068930948651526426371368222237341695084532058885739811765681357344281070317396602188301231593586718499460233776189200027253848334241353162114477716475023739897812302397221741008521719498753999117569176142148135626304450051164848488218042946392697998064943649364192876517261343841865083767329214572977970976166095544121904895123227191546287791946059286768620648639743159261351906748269126484588832178671043058525435785526145841954216675780706572157564790240962768438071246531445812685510656484729792385188614011832476515676428355065692642602538456874185301120672963772849354358932296910706001612577309186379379564310151027209542037431542413940274938406385474949299390390778889167402758686136665358704756937431371041652332431529085505557182561362142077609190521228632692930585835017281680012923430098099929600308025031561697363610351303896170479448909911057042929746182374407095201737247625555894872577132586367502039290022043769205841482952508129954592735733916469484703678134009858031480198819734861844937386699791456428932265163839370784702417042300989374686304531125679215534901687539536143099712132583101487070270263631501743442153733032120016001100920060544560146666292904589544090379621393832836620694376668204750851880676050722411959638157113692718396214557197565543702831600806281058820635703869322259938119477482375309963510421322231059089833430732224978060075772164274287383301692376572582745167904420040458508594920315170247823059000927975806831409627799036058274425587762394649334477914449133406349787973824063987496499688733926301541185270953562520688678572259381810424465226110010590044298191969607082419091030895967645892680975956268160954935007612090352525731328995486284578448647303859658472416057608715093284491490004811756222599284403044169408674456008120656150401902364339863782926681090512712020404459131720220971146355037926145042855833890165779552092441136571228552557771367183385795767590751170757832860701996398647867734201581242876874646414094383561026537660892881823811577899033086237271508275492494838563574129254411889454808582875783669826967493859087997194395904137745418011837941200835551739510999922065220480170422209697928057103709949471074081024428341516412144469198361831518877316444560539214499781941642117665925022558159464276360666745144311597749583652334765449440255812157840368127386675455023813432108992177104898240963588223604234550868200449727332683378411674897986788742425470576515143349050245395498188841078923753841739138520875278325560578652060363198418107452315169428538637143996181227226848349387593949795667598188073973641030425855488635237782455971152713418490555735882898289594116300488415671814100011878742971894014967414507091375161253385010750233888355914440689159476570615365190988364010856340731438742164105518947224191713495448860975966995336)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93911918172426843123500541197613268319670384245779,84416120086082913803342902408424963093,2466209908539289249913341656151,11463808172863321577786888237944027785343024228,11463960644619358834370067384460287299480730958,41524370745714852664093935180689323284332725969771502833678887504344431953,2971186667128732985179490139474,93912364187308878958717017082219231610940410871123,6302352077627733981955772668426664507425364394196694515031,3644650234838872560057064111449,11463808172863321557973797224031028115248266649,31436620992189586914714,769334107221160799530051903347234126868045165516602779,272037975092747905303887263,295005499576070600296906149,36749301304219056881062,93911695164956246110022139240290121380279591681448,6302382007718337628377416807929128151862968275331670392233,123142976753301434180218373803840975346846712249771,51628402215554101563072677732665645814491399295756584654224813,93912587238344259487975422678526067662745245105583,51628500409022141791831523953037533785424607267634948049518000,6302379021506723012557996404190021912703992802553902710193,93912587222008046770474299395658909902767234792882,277154422952948692408208216586257218997,51628402215554101563143463776956290787337666501605019322990006,1238070616261937829774353153463,3909590726132743614,307104350277328781467860415,304677643588342438729563585,37192095212952838651331,93911739766462596097747789053982920354880413810116,37193104045675904548295,1372170045477937698844394238300967520222665,37488324131594597613002,32470161148235592416716,5397422868256576222942592220829287417857195470,25680461931753281732048,302259497341767511475600849,1399396630710763344290623194832665645989331,93911918172424848551221275848572380840588601507284,11463949755586132591140288313723057349393169877,26566338247969645968855,51628402278414019073919347734728919395386854612832641917173212,297423793991242603572084189,11463938869874029146786413500446556296056192478,6302295202194275995499642793691586144657729105848448630239,11463835420710766115309832841720644279005920736,93911516693656455407493004680412825665711381986786,302259940063625287484915172,422941679686906223829478406069231998362442910960808491782879100392,16876995245251129326350618820099561,3050424504739119251528302050795,134104239033283206066746010049213097994266206322156,21614414866638245364634688181425568182719653558050569028185084899614580962479296757232,93911516552096330608619104903297570023760106667505,284125167235591924536393202,27831130778721047953184871257593461215781904528290404596349034545532026360,159656362614657470251631749178481112157642836243555597758775001300579051464727728109698559]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1508400981030837598081233342523634777221518764971985021437054878660130544696738274177292996614265612280461980727328080527863657299500274667601513498908957463088619769727685748572717843810293444479986806512790698797949976558131289955102104247392836214370059609298404571550764149826906876644871927400451592237780734508092622408009099584630016228641273013976180974263033081379018091358763910517440733725676856629447543497965590656592295404132815921369795776819243977780160385557773967645330483271162076135935658721486703940579398521613248293400888190808478315759818063059059734856502417208233382572356241237809570032438218928720078048156612826124533125466193124444840462706866180602762082490102522125385150889796136380130703009853857794387757527204868845736978287962537886570231063893265773490604827950971837007087882217516222158929982443943771874182478438720538144631206524416398906413958841751389149048828611649692689550120016627704690956870123550095645376051422109582474201712204455240771469341352197109599018823094553383243826848172070494935571853051499049002520847887758843779045438100596932349917591352177014674416467621869690349500035768036680848868657501506880101885359159702989670811954246987647737214290384896084120062376799199035864923928635371574119533857884773314187848719272893780732592475546269282753127614359675584891604425774820139546631567252334704775941744080824416887540250317066678092975349795308994604831745490203032177961343444831555669547957411776590364755525883690270509084507258233522364390109961322281919094432752201100230233623531614711658884700711795748557117135602722157108934942202739319312511264120455682047773430969114711936834021532902350391814026137702313077902607900267942311028035643843575855587483048683035928995297862757550320525195416704449549902195874141634846255214554998197408504024392244356420559183641778196448666652095765278005727395256371981744774331875831530295874781138582666220898052240440870658934569794396918882867430489370563410907704036147145074150297595940594393367409255381900226883402845321162920797139440783320270849216672658449913687574667688605761171626521327938827654055362102791094441440773261185760390688694634761265669264324340428497001142831481904385358378299701835320857217367013163800080937356702116843050490107779331653084222017353486382097065975574475302023521239114073410832563896342145492257449433413785480659651172264615594142160570792827452023994511863242249054811386415647739847096467411779247031148445918914262312203793577745580371037565871925415895847033491475729146186753113631727393625508369420403310231609502722895230980600730711559152736476548751348216596473230843097426850517640540920305518332448896426373159802060470415796200354458198993997013867977009549616519773575120638608510543056120700278578141531375721033808948391276817676930823401525828209350209274560600789815644088554005395202051367196184939084794427277344327203259041590303096355219295227206235453852724591429693864601518950153423490119151190177199202954953875886034358043183667578643418708)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [15603727115958119754047523351622485396409874972619612141606157761996793742194465619458,51628990807592660088740330513376095607593341727695936645545477,167502525477797944032098395521333771782,11463808172863321607497449329015774853595446791,5675491713306159495977412036319433343460849995650816974216224370769429,41525058277018643893555069993142487946156271927912822790486779600768220695,769324606880698790779494711806028153407289724371254816,3464723422820918886443548033734765326016177580545253139282325041724961,51628524928938736964080261533796110275911158180824641344683555,24015403015424706445376279420255781,769324606791468587396018544191824201356643875937369650,11463808176186716323487323889723341372696313395,6302322144611049547141236291005437379158383991850882350645,93912810202212184632405843654045797689455895952951,2228553225847373309856448691771,20609156670632832178586603949407810,6302310171990171766605508224484406448480112913519406792259,6302352077993287998719182474887870003174622194070612917829,51628402215554101563143463776956290787337076133737066579410502,769323144754433682699724206994256669841820251204140711,217631885703307914542235397,33751197367694818747144025395969801,51628402215554101563154360788227588704544011173570495415893771,226096137364056999911604012,769333741533541034024812261092604947555834480894983981,93912810202212184632405843652864269205666782297937,93912631796254584396184177798749425117890329493357,93912810202212184632643565619027012633877401616285,2476164203737996115334505775006,769323144977441134683570075207589399314972294472056738,93912810327461351316007194274189333370467836542885,769333741176522216508668671218778286429682959819489192,422945697547088036747216564351651127802332937406297970176095633362,6302382015027273062723970634935195310198673511104767803391]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3314884780142021677157307025594252404922822504507025968237636836710010887108961943575335453625945195497679641580935365234052941458125786060475535067278513048110066989056336339262137100121108979343288210828577218574565754052888277816275243570200296739399786970137840790991467335961825913062329735993184606501655596130228619439746643654280646307584164435365303598419016540982109518060867848297596535649627610150122324741675629653067354186981302977229155085050558447060369028877787901691532364126191147675336466119074698117366672594849302575443583869832970599127843222392319456256486141648755611847829287502498229303467265872668089848018600766969623735729859825761683702188848153582414345037492951450643055673683026937913408568441705299684540442700417430770864323166100355703010147764624649428787065591639880885190433718998062608204175039468503137457792137152946234124602334095999981403008066848330776528490606335291487745716216149671465036705562715135503812631235455756103123760081885426693714462372479103931665614608575921085568859730858776304308296590271905184343183258710861317094760089654141429150013632322676091734231346495608477634176029258816914420942929507713969432672733662557284762197766441492219524492943182728784207140298723006337316905100958233297238031139645120881000793703664860514834470062389970511175352673711182654176778713677692530848996096862257460778490869558775649146669814771759046329694501226868896568781789619135977650805248696109257449872250490844259437341284085367167027252701103403782211542725528668555885619231303904758471392820956834692924728726639516395759933057372248447930353319546930415972075132070722483622557889711416757047239189963809098489233542870699235700673489587328953412564239983604139610537466253403613740337011373360447407970685073409550461479367540503868712565600913745442409169919001919530235117042060173311726903389776585821540130468100722220162426794229247246691912965109923164516431816034823523516194535321039958193187811487881632033954567383853979751219998261215980756977416416789445688671490806406902517623313342122138445814079912263828318910437008147765879223524335077413550421135510492495949255761213421662833528148954781116733418456958427388211560085742238249143867183627456530890747283541396970219959267881947818954284390571855355762419386134851123370646929323229891386722049747383757166780521780668845445747805184278796470655646289775985364770099547962179011823157441904690232739831261998469178829694856714098703476958118679681788674268977507234744855098614040789569218313967012707501484399062644750117718823243950792757165633992399299833873125387476110376475562587483970474890956193981985587507885574230575721482288821616238707467925424388864135479408331818702679033890076660542027788062095660843146441417030887782507088970849899393292539747195247340427151805600579451740057325932157441941386630275077853372418993363725320750253035809670856906762132511701284752052284775837001491338005172618830893182501)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [769333741176522216508668691027029612927800961187921996,93912810349239422798947284954639789541879673307216,51628402278411826642981163218684079872561325036742394854555732,217629966953473944232968278,8564466285105631924571116946296392397062848601,2347400308421443559316492271706,11330150720270728006405541822240080499192545373,9813460480007018007980437731657865499548991583,422939870949819200005315922086763345460959177312598919109493538912,37193104124863022022754,11463857198782573573925152924422303068192030819,11463808172863321557973798848209197730143944804,11463808190144097096704945804183047564673990761,11463808172863321557973797223670731346012815466,10304702155311216668300309454012525,769332645541139310365946963399870986464528683469422704,696973397761173752458366480077894745866353,249915310332793356762895686434809462901,769333010559714916588046927834831111323657523286032560,422945295886091860630911533274846862445192583726403526679753703610,769334107756378684294705491392168501444830021087445224,6302307178835710667948184076298527073416089681763948085481,51628402233514496388853553176180311237530598370864249850609930,769323143862403875423275726677464721836208174115635479,149212574746435300309799871685177602884611673631691483079624699972590704791502825830105405,85080896432389933723465926091082088800,93911516552096330284100517389634673141870394032494,302259497323739918826586479,264782796915690818899984752,5675755000464014835251086861121116801976658155791812691821779441992051,5352056289099535885606849939643665830431682239061098088096297133588857,51628402215554101563154360788227588702126159552364434890375625,769323143594773137687351438455881929860033026548777465,93912364187308214020180743372455535723032159240698,232516304045719526606617337059431099744424468577116670535192543716720614785535]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2257245850062029596849004717858218854394233672729003044765910049968782707983235277996858118957534474424943304379587210474548230420149047127431686209186821109817612785023529701592116936164339826699804440856378822112080579802327525315992354598832117848814340961722355430977223551589369687210071087576420726358368441153366088178682357192705759878939247869016358566811476456530570181939705283542179156148831765185319006277896435346654869008687844148177820592280658822617919473957081391006234969342347585087993541722184549179722496764493295462536747583212804170119409016293941903978665065525048905480989449101472001625151429429866197610364569408200336078141787885412719333119533688960826151087196093065506425701203027857723128511751201259861403196837913833137560445520389459685923256766734529349588969871068803969708588429973371718971150058864952147278988955709072093253714376541052859853182526502163803770871380608837269501162361861432329850774019886440978374698218811859618522150144384068457430323280691435247812835305560188724324745566666851529437472269290220483454430386629495901313345658553130010563923724861192867085159565916732740770779796315992738575340994964832132477112190142984003561156374724761000849157753534471338996735849722220514300803346229933233984320065919085617331588995011062347304993164860379037714079033984437536848198832835209496296997165475655676676952497421913476886424072129104409613264788329902609695613763165126279999821239122309242782964526107301748695752575148089223317761739789846206295864766232382132843348208868184671040147743665516179577678556289036169809713572525591020113265283423187085841784590585064198177875528396627720239917311892398230848073898466417269410976332660468396437448476711795143612567205719865541067956827163962887143669307453447195564211352760457672300671200006379659052358470482098864086544472947901523846121170322051661506726068750017093544474849944956937240748893659012801276416173412116636254914918888636928490014471567328220984339656869205078235943330705134352228518667306737298649367255223377187806978910855754004495546453091946389516117812012996085957893406337801472979212251569637005949681192183213905656549550309480651299401537673975030796040895038047279954110476456126790909612595700482052916573023468180848757201394223976561607207908174608573839150691629783550340009327483694551189517790660607252225633788708961141912955931569080758351668900922721506549869346653561467590081485817724156740761791637786779143350541688220628329090403585409278633832639662883343416543686736156251002816299108737573899369441165123017120273599892654576548061357870378452590180076594971963396691303248184018085207716184081940908960786149786504864054123225042104117094659165221194140795582218442893366101150303744736987979203075413384916884465216454659858536462252419145384862585880819154265674130127098085256949983700065977187198581870219387707728442015175152828541335518356442)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6302295197078574233601964431929974727301209989822643749472,6302367043404500435532542886493900731473863902458801341028,93911516693656455407493004679822223610578015142501,6302310171990885374116313668957904929593742673127801143917,11463808190143610279234985922829819480892555886,2436545287220307378778097271407,233350282811779697685086832,2179007819572186580172700566129,286549955661304589926711922,299847992139132936864186995,37192905966452840252020,232139881090491981160170101,36602538098514862850678,93912141228885471359978099951993974146751559680631,310731423965091309408535161,51628868249860509814075204221311223950402817846658702704427642,37192905946661630952060,11463884421369168544171178764424899306066330237,769333011451744724529271833636020721351577794077573758,3464757988862749855253383725595284950529705995849494308023099721040511,93912854879951087621807623752173170414953579201152,93912854803703246632436036804416174643282420482689,769324606791430473113278743514728552355545444475257475,93912854803702581775039323164493755380927722472068,164844069446611613178221938290722390662,1295922874538893641164783074424582957351559,310731275904600392032993928,308308849310788272138175113,93912720999231390509933122028944330899947246633610,2109692844646619476105621979789,308310915688422282370728590,1399410587604382361377358008051357095084704,26043812393671330495384355800761000,93912141207105406035044360916528643560527973630638,51628402215554101563072680391121647281798092346519216114385583,36750094003724708790965,6302295201462945319328128446110477341698108046321986618038,26043881732821378235887833511903932,2466248593722326672720104014525,11240817057753967067088932245693385857471660736,93911650563461861040240205761381470812530321703617,29856974740725743968921741038109378,22717140643576434645281518821982916,51628990819569666140493339161635870521518428119737531983250125,1399406599920395006632985923587149135135463,931097635250062623211865052647607013360361,11463955200101488099355861634155945968746316522,4327494379948627506244061282001116922187625742863070252240632722277115,20284657932486665673483461647057663,11463933396774348582179064492265227204296459008,3464761278064059227807484697391937527327812995352324676545904744121111,528258591302322693633308261959039527560912203921360882588018066201,51628868219926398341386317378943163021743158733991204978213659,10385831793727151515569405547266846,6302358062475823825632331922828979507609214979176901428035,212686865038479994162790933477553128260,1399409922990384468919125849796293808145311,93911650563461861040002481377663082745766744474528,696978715322273238488199846281568968819619,6302385000873423251343478872701472435371371741582015644639,1241469715433035950869365538338574590854115,50624139512646164560658137328807954470835123427366142775346168,51628402296370758851782508304139919372187214150940439650550779,11240925972038946540001454427473286628279370749,232516635356504121028757673158839846073175994741075076599495846621699491808255]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 744194837432076621595121158939362468959824656056154279449346871936881154867914753023565139905434209738913230367004823425590011373420904072816704019353193432214661668572926778828678745703836864959630102265481624340766098540939002025007984456050046259657833993419638595965791210663649129687442866944381914336456827039671319923585950740997252533184487648719451840235617122516152357174823396234559363304681053862727003816826208037621393944151674653588382465911742479337121541769205514230033138217449097868369897538932344190453479020549372506545123917694195533786156039571762021596708395276724649189717055039782979203275115475664412103896660564718990399036827593313200744335759673809211484956290482078536432248165469546465604656406346540552335883984249779864892075344630647113501934889392037428359380336441046113056301022383712075313420407254674741587239776895924261860979259281950131114087941922471363059279321689929038112728192634428930421019191009638030090011942094281034700912722695285779936377167402762964948755143413629610955890480189555974957994206388825532383390637628912738381569846834216609355433680932436192999756151620827247498604360928770107831381942392810873601878223480228519929966060475611264409950247572784044408320658131189573268219015745254738849246900332784343442462078707211842272058653449529079281858455619959451331954600029695450100459900129171847606341067167859395153785743159559477926766862882663249590641944067112736859813076965376425147176206312204888829414210942287040086833689356109533651478987887588061769986707552360704517534066533025338038781820862317267203294282826491759409376646138185605826045972039831826044625690587306510837682586029112281772298521488758769574804296981908561577341929243248972811297149326469574755571897347398739504383581301104316275262437972013762764024691240099636914010916656152699542121093430593591042013327785677355924547498019725795304168362582071148999050065154703119750827104661140466082036996234537179047493705573059625306510134571783637104969794129025749309162984922684087013607819823502470553235116540390086681052610409404804054751273908999009745175286399934248155216167351534809223628076292008106321091153580048765059002285429331458048806514434334423492086333301282410705094897332793945944294436705409042640291759529399234165701613042779257668534059680594489289997090467221496465283797578111806926179095751924465232698599798162148201331805521904285024508896795382840105960251323008282043603584481600633100651550598441761036244171912526656918486008999268056410537098624226100292920824163711153225953621248850484716686042096640030296760221793237137555664211395564730461932558954620036635371109707690066294922695118101690698671894779789361730778673741370953094226364326104162539308657324726740949754959194872965076485924244409238099345989636099220725616102379801904607454806389637100573492132833903886467062228847809442786603498201713968895777285253644340052134399328096427167849839454154780559476222103089083912227391932018157655697914057070984242781485944502842094866169812217018179423973545504454259848629571855767574393340660501330423958809723713764357643609825686383308859543916820896)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11463971533657047455370784528475115814892389880,17850659869129711178021373298787833,1904778990938456079068595417224349817329077557700732681861414374751429179806631423]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 16593106034952756334772915459150254394500971804983766109918869974389118141648335990857126393196179939829410729682953912621331395447245679208890344585458959160433588787701417966375619996763405065232612740132320964838507427110938443311476862773777583535159416477742544898526632823934818752668594027316912042805336706422862404929915641634016164010036610431246962338333179491457851001679005885958832998045166314796820098826353579057794914265089394948286818526645022270734141449436780877896000836348910630314968718599707184757637215289060777789069252330378718079135101678238650337400729525258036913374222060363253782642821168715233622686878090326607964330863941945652270277058962491905535219335321089754592866848689765842735684135833160890431988573585491376924768550476029899935215410815179158409678053757089101996028673795608527402083708128720368095238527372609029320078047648025086589361637256357695292098130257063744349542125401958090114184949237809709386855158683285792742106619984178564322435288903450730021717089899160336162812036211159710855686091502074392542602661370765748658101181861865706890796467689142685818059291488351097945857529839576226435955461249789638465469909943461443853785901386910465067613733413301620860041585026388064628111705680445048358173164923120818700418498005589311313433891883943135557274235137104615422124325168633465035699695578226687423213359860326699226516589915689212179057868819670609883925868497894159999623872153308328931724778058894516597612452583654861364703950183079591392720958297475372879008126722552111995363717871995490784085564597798510201773417336939390898089784157825909570375453510127077909100018761186027399016187516116139145981581359249817543373628765957173706453888045650520259563281915915247948513636802887236761005952096946663902621867968848801185600371532103335012023878575612534905635653267926262430381648870696069040624726610421094373798719391539874354094634448496264712401381402406756956231712044532286067539011620619316551726833335037166254898496566011986216327137599908568346710172025273014868680207160905336504232703221509183464088271491357960126970306554073826499437275878251268961166959253267500307299102665013501949691401840671345208176409183885371593682530021200444615152148774502028942768530873403454084060076652974757521853068000085546749106508922748958340310927006590006027124758251722219649266379867265681894322660657910760342608352638009288502006983792984615595461326408329252299981879066989671472265240917036939618994641363776263554115208986506419631287940598038585136872216255893311930767913519487428261094978686620253492977844248580235733209434783138199119734762317436943827987584310439968791963626590245920058199397298505941025779849045867092419791560264661318023516)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1399410587604620050704145854384806659671615,10385792179645156513637660393424448,93912542593286417939651539335955131185807903147639,51629064436225580396238648033978064715526618912810309430068914,11463971533657128585007990209337196974722828059,3464723422820918886443913230754501920613177354206534764198144932595484,90623271351307884508756814793722583771283991971619,6302385010740388193124374140668218575493045082566354585428,11463971536316639261876002621039336543822858076,308309292014620640293996383,6302322144612566155723701636794184139819449921352662042466,769334107399588564445355137340812124166881353116469113,1372183342301303924569772643187299803613052,6302385000873646280575531370204846770826285211253254440832,28383418785915208776743871652942889305030943733592293489801629573952456586,11374714114331818311341302447825203101339764622,28383418785917016900895534660989867809546853211421455631960150291187550181,126832725640095570990197968088316125338198455400576903899352674787959970862815939606333426,8578361954807558862485363182248841821215244610049680454170195812420168989603727476893952648824831]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 702138937417215350342682879683270797470242331913603202182878324535438737931731117154771376916128320933266438496462902795039170187935761937109570954929564854821450422864051932933517719069132086408998658453748836409212879159216558209039097172449839420919901293154516627979399185760249703850250197630570294749907388323617719021468207995455334456158937923829476968925949480297053893061984959531321286550904625534574695459310153659054233248393529040902185934897383461349343567428064744193884175375276992616679719771945435846617089145837031610353682739063026430750458656994065411392369808142720050897759148274480054134319131681714398756863632781989981394770401605122603678124043075305986268458896294265236195564238399618488112464480363513356385268238272919321262025039969988950603860073035173735222821478455498906615438777083028344619456308241211599721060938498322124815183292871048937634881628097962150483941854427447153684275831783273768704406563681473828434704774501316044063665862029769450096320658096085908861397924164929887791361038778888453000037147921321250855998324732773323425289781704955602591060254290150514263226416380130757362656791142933891693354628483123225121054895337098029618478186930100363031716869678154239179713222881304659668704908327854169915349614269591947604836814641418155190770269800101265422041915537094254708875269791772291262195582354266202368296913345357482056531774457619893720645465340602736310875744330353940511811957130436738939899767773390382692455251530964342742460423089810555384784588126213894464981734081237047776850937126632245849448317105151592842453965082872340293486821631375978374959787652116224757633605181083170680838778753431032246180342066824177942951022035490294646197644384861488458666619251576982536366901382900265848985273449714273522709730283162614746985091315882102740901847221892852233426902608984346521134935164903271415981266071427627872172443450975786997045634847955247879871699287288413671133641152613567573382081907316272150065366934721221760854857856554072220559393127218041419001825625724788046462072199266773315480618673944034754117448857179185116915898840315401407442141360050159052055046621335933262190453247624200483039689363294013490645976630844704700060274835492364610966678581906637081331395050587265003673506387683348647495588706714436693067928948584097904067394608578769883727711560044000774067665588891278471638363122905772096930361601091602980051706498867529960839953050240781099895997423450090750437681771981922611779836633600708794500164861409187476440299406539076229245149320972202572870516643553463947368137765884639024256831419288623466758873272670263152006346413208279598507879139560372332694684899822750633801583471532529577065122314530462532218258879715146582465612089447744829833809661663587721579507456684469790480530739804210746950421517707977619554500)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [92085665562900509567381321941348808953473185139145,170826487744675581222785896894910745054,769324972345311108953754150784878453482243199664966111,170824053479184531538819747453343156704,11463808172863321557926642033480304475948173793,4152254731233026994094291743011465610105872442843235306530979812493815,1742410557024507150793798043031437506300408,6302295204385993217275018582765248981012056347987122899449,51628402215554101563148916270356853689128597215889183457724927]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1598333391727671936972397623677660496809078798830896510189548949731871488544182338185290335999814875881817933655758989685660709390685014185653990086953485550847931912929297126230656052660254036516783901977495890250953898069458113241660663623974154000197099667762268796711228211840927857591640107422706128296756299170116751630288199703516354104936779964302673316796375033777929608001704523791084783090115578808123543206599766296871340838364698051468614655910100700741965221066181997206018849395769949490390375844356052590124818957518946067917244542552305636395477999415627256249982392911115482495166701730117072356471579205478456106701127306329413075481795534536490678561077496944170700944738025117406086294072885404435432963861298704751389685966708339918239965566068934242879173704789310007863677774463471955888733514985012850368913009426464343389719252517562729075525890423541321683451060031979142259305917109946520043646475642559666141208044389329009949379306249744694628934319970711354102386584179325367188063163373297507562168496953086148678939734390842609442492106058043150508830234520962135338077294788382406395808929900315064089108528362564654795092342258266796519226184781317707689053841003553478265457092388000762527603683001628396057958855916397109304490197161067187680634701615936534321387930906515685804016763613130452605914527871636599007801195019318769681731575998965753566702469232880496455374956575506654630945700533605662778396565756240451126428706009778341949429316806387386538735401786988695897559184065858757511027039827373766838973159309874349699858431148087381800211775565583670826221295865364227193803878114585815211918530654703699556293702254558680485313210569556974604680610804396226211021004809657649274516569713004444859826463413801336555708718626016685763178010542484719100157648935500184597654191228359390429017404788178541437838906691009066341690213940284701923160750891601606102443100591935652739666646978242549372752642616551405150085864217738681356623482039604035455515407425010556692578325927993249180968375351976540376860482238625940071399188873389851457118842357097929744803194726550782965680965893388211099585597055988822338921811376724963559936578212676247152230400318335734159898568635911899516547728040878194461105934084883261717166848068553017713045527884345792532152710225909540917814744909492271311026397124228476260358011904542860043716872120289806542091733952580947061914279363246642275671682445325024295433034382342373065469116189160908993466782456511284018447599889766271822921646152873939919608984300199655047405352712193940983346112866775224561393857416812585900600205082338525203475436547088734283642963722594998949455157759844876439056201656805084944725508239189903671787980061007725119206770808941089156174986215731967852127847944)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6302367041941303734654932104555707977292810616256039537300,769331914478088432071843614072749728820465618172299925,6302367043404500261290690734450219080159333452225256409751,297423351269384840448952984,1399390646101479682364092045080585997437746,769326433668341009172514195675746574394514143742053171,302259202175839142352341812,6302379018583719737913472154370149301617012832525180259128,20446570574005732146105457784965946,93911650563461861040240205760938821040942632717116,769333742202563393304125701066922016068193671867321150,1399390646588297158371850636680204725308339,93911516552096332069002121222525053297826775485431,104176394007492754922054293103861365357090581215992302314037860831953789381279274814825831342562659327]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3896146716057252351442506169125337709923581167708403024162069615739843450072426191819469504036368895829854107432332048529669672776143213860369321491523681054936300442932572104957451637915113583082679727695785902639011358704372117632834106795371097082552719338266737887131197118072618855097884153666200722648158379761022413394981142658315044048381912756088216678192838736160756743843171592197414964847322865355729603259677614610780417221219703225305298779402768999405877952291758740256358402577918478327789617376075138250072280683465392215661565246240662306457526491389241474429794856179770732958494654506872304768729707242466115103953074342551274625044940610111013196098016679876066610301964375367400507801298850163388231354582260853482281926621873107002849927544058016553544189611422297530625724902488729526570179002279729361697339803448531758009084557456014413059200310265665150121809969307814267831427573251300604813710846754866341288448436143096823955001588667411606444573900421799538902150948939141462126262356971125660306550773797510884247027757092905052603269636170150980826133847172947480960470549069906289174669947414713523028425544325468615605724266820253324493578736234472594307075421140998575786449911296423665699955282359037402453487477913702243759276818712977139943512428605070619113107353086965725992318360370303713392176244064671648955446394310093744422101580477082670226109699714965968314115890100529877415539634006577737850411104341212196556252164276239079503336932697233004252866545613761535712544269525413782991573974433726258905492222388678259217840473589997050861023427311151316034856963181028553646604081601136317660339343943820444353637026288487070015265337070187608318125906901345288306980237965642160056615116631287802783453467860089364192573183474720794035257377463427319916525657027426173212534552465100922551353207006718530410780530147267068191137764310229248895048823453260973169569277447071380621169372404360431516810004793248898700172886012849264971730853331927510317883109019016831281623520078851700264518623935642789313147111293437102948215176240113811558365306730253534325193774637781584845205544882473625064270018324827949743460582211811304078030401443069219725230436835222044365710569212867955697150372464749091026807537094244516740301268566787499699204787826986762570074387533019824196840516531282514466976053375935395725781311387426014345307586537810515056029505210586831134653204470596698957826901140339338874555527296568992446624321913482319963727122979398978413681316344409278907136588217829992845613855064513388587335166995785160393132056409687880810487696101348109582721111729455935511580641696899948844939820514730116145358582066193488774136566736347751029509917315711796487616401172529370904904004873695115151162895972352647840958511318686340722115508555771704858)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [170824053479184531834526098986489924823,11463824531672590458984677459896991440920956120,93912720999231390509913275093173421722427389693146,310727143023156802864434395,93911516579321580122008118618987727154761052769503,769326433668368232426806506041183778848229769128234208,11463933422030005159292985592125209888378801383,11463824531672590458984676278998976414192979176,11463808172863321785760809081404884661937589481,11463808176186716323487318133456484848351792362,93912810202236113576431891062531361103390096805099,1399390646101479702922325637698252864539884,769323143594773152308859659485005017426035669334019314,6302295194520812547467474752951698148964885712283060456691,6302295200001443682004536525708363111620277869831485967604,1399408593762388684003252711652518249057525,769323144709832192300715364028475290653642941900573942,6302295194520857165292090202818653078821756136026184928503,422939870949819200005360534471516954501898887960900823748568927497,3464767859077167567319845891969879080277971208698941294143573262126460,691534197289249232054966106961318315871613,1399406599920395006629443355941927828540802,6302295204386216230174181919465463332723465860598528789891,1399390646588297158371554695991956299795844,1399393307640437157470714317871325025095091,4715999878255087578047651946696434263274629451420764793798442542413797082951347757705887446841860462780304858,3464743177112194195448529372247882057593023367315494137042312021102054,769333375801210890423958787406492791979297367655403007]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2284604316787935992587682053512498504022560297824902834561292657013778759365719053549575493111958318557461504972452341881140829530203519338315519709394026020217436097938625564459103030938749405571812203530866476408981931522376233542694775578681879861363163581290905543605530113980337829625182780643056342266519827134394354158981512387644446773509837958837288929787361610237971101819178340286706653818614766417326488873777837441917842662553125442994999830747255405042062435718520415266812675953757538119611004982530601848045258523588774481580936257122193113411362859961320409707263187553002673361448989578128933375027275961338656023198860857429204563941319539740521317556498418476449829957833034631763454473508126618850486800039234909014902750512185929791151353794699029154877812447905299403827982739925873029461303542425166331006819417994672274250495581478419082774426471941501537581557644527547871846484776378362554934652611247455528213058328843245750653989640044576371391236744822249123733232715644317974493294315877024438712841038831882487254781228897729863937976161605244496467841177887812336876607152616137955951475580224588735481588548358178597021130870662958967936492303106047056154027350874987753560449972831857278991927671413050507338911857877414399533728041577810998571371288329040485245915560518168800647442756188195262035309500149776689637057408980721629673483821412695207142564367058227613520835056842149106520219618228163567385660437203792952100928200235720357485396130058362843445869742376093767967945433262290130899658996451444382328032199700574883817724707754983334810863662884121479399051513144190660837598052500457581653412789518453314945610091860563224090372554143719451618067158475224874179524346953355452046508139101845018504249845441292027591045225553003770764832495545865177963278838109999411401339036885398308690631924698567405733109867063659991865725577865240239469085802635766268025766188149263841713938951552129611032217937212631650394196336525741599620660692167446332542976173091400651121951682856767341159007089804051370710141613493863643614007866644828378906198171784999129152505023164646993053458663657847610535366464320786205957076723556632627915203607237726869057282483006669623334479351677544441437805606937253656115514461584318071905307509644338363520575718604119676125089140456097268705762012143912351439810638009360538347280071457918687465233395059991254177799053975413903530492526180836204337896553445343046212558520557752011328812804413021158808920717052193821305634720731477763195934817026604301052779528473740793543269614724983482968183802187518612117355381544806426648429500917580232555675687900326114119658004839113115773145142249976809507426762808817402947585417148697870983346596313531099001540065888023664076946202321213875352248258674600740959085143814348347663935271933629410200143857980762275808741464243428368322284252915552428823153928)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11463829976190948011476102697580765559521594931,93911516552096332068952595151978151525869883018804,272038565460624654140493367,769323144799105956481889989464302735581567186011213369,93911739766442655243882217363770066329400977444411,93911516748122239664044235323908189962617664884286,310731128745005373267168831,93911516584766097992980871721175434259687187729984,272039746358558318350093893,80427868042678651420735398251969400391,11463808172863321557943574078504637987982462536,11463808172863321557943574079081195497309130313,11463808172863321557943574079081186701216108110,11463808172863321557926645279782993475270331984,9367382068915907475423237414643557059460815438024933690963,56249133844256988025507134251035607388284854446462086691802708,93911516552096330202673773366780307978004244778582,9367382068915907475423237414643557058722477333700653928024,1399390646101479682364092045102576229994074,6302295192328381538470991469495251094452126849732302917219,1399390646101479682365273501418820142943955,32690135421822931016177442195674443115830872634267305768852877540332457820,1399390646101479711384805834463148686757789,769330087601041762459560468190293712216827755345792939,1399390646101479682365716223276589172182960,22342597012443413087724309460842954581499971959998691086554672203727340252423324487679]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 3359635748453891502562651895747806858903822747001132254583396023622968924530175334857808028761500860824538281371534499875098657746969919725280453513244287777479290248851349982874405856716893831921249686861356077784718936803411633477240829419691253889997434762868223938169396983379564240474296002986831399089034982022445183251462122603641663248851155262941768423772384918664803286652449778881919911533448486593998574994370602878372842449966388551018935829238346758764429325767722987209912465850209246353883376742483632921943502979361724007625846338430393521066858362742999145142507673011673599009899101747373255103147648538949597521146283495502489130346660134060854045342859676455370903988591016808353741680178753582184922374417660460417547662342174799329284103628499462186580973452128337426141241848370474958154563300915502857512822107336652636889358331477456209053070431048763953425347090503442347582498716001562024667121445382984052961461437066381457774066521759260482364234321112410619323568090796515489114993217283824225003768085365548910751484741129512406824435824589206120697516627969123176111815424529346000480067156727227942849865202001456341427892260511982523861528564445910733977634453265240401554357113084272047741407344270680617158595565262823487217581355146051446889281403478144171909885683447023091949749650844454992165833454442167025909290098834622865907331203827854794664729350173955888350096831103624023616909772309926245435371602238334732981232330133639347546836346058305261073308454415381172779455904231090543491162791655120331955871987610544616239403736790838859167311153186576102834901351777058925404441114549253249453401491561695888480717863723668614551700166068626226376518221620513938115695192442975807618563715473426942882724714085595783927266800956354287260858228123429656560963383180263991884136386580232992333439008314440894090298460646630009618340311142500013225173571745601838180559671140822916964156761471003463907447793342529395832850808252156830467012832213975751459184118357783902889811013001098528230442530877981573911600469837099712550227909763472723414737316669716217683320837868865792841188874543915885695384914633678130103529689866703767417904470485172831963262865341650259615536527735470724350543164924644603763962919743236164442712155935924682490976569586626546169996870065741917468787566286990060966595353175156303035883890232227101423573461813057717371830810805001721128679050914990357746632159359539509526192695679000012031905388679570583450159910465361333606291188567222561892862224377291734073968066983731575425509802079753543687573722897016253896608458244140955352979386781113873186610600832493250565200342603029249445083433249086493876562519842610088610209020547237834552088120387781487089612576838253270499579939731674955701764487008978122457272948535750446970425804923296689741984580088240726713589670183313476443635670379378507156163502379947207918934176508847659837505583658906581)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [284126052769405849864491135,6302322144612566123050611750548479834420099514454722793781,170824053479184531538783718656324194689,1399390646101479682364091882950999412101538,14318994153281072945746117819159145401412886643534061037724060030281132152873337270959468924686788,422942081421498109252305484138534877093234508615162529221335896539,170824053528706972650994630651387630048,310727143257467143822397921,11463808176851330321408796784436484426446459365,422939871808046645773060314208810441596010103755853790909073510911]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1581732300365477077231118723258147333675166479426342506879646192970180773106718785611857728449025173126764820438405129770401902942139865909780541772474065522543009379530248577605520635421538133771243221691045758762392222222142374469313619153115569655894379950243176068711498934859109197027417088018046807121606129283533845470093050227029959190599054305993244781639062159749160682650546573295814313979522219747622676823277005372268149655581452527591986230315844089882369967023069979240654451243492864247113546853551441181358469065009502278681911842052925105650633760326152050152713234095219630937600966726944330781121811163915580467005968651280996542919718822815259979005674677972101445606809844773042646556824558404700548804687957941591601015922676561446068250792032576747675000167295214323744797754198848370501898450772899584354705339292297497020349745997997274621697356635256838194857064833522806522302466286261688481671769466644224200450349703364500987331626795066912116513173828084960489610581688604460696604969987194581693142120340211265626730001446009544174064147313382604958465256240379804850266008087394295762793494546971575678867850762618052631366114756393209347734960972125477091998691837120607994738678091153966935159081006317090619703797526146725341683480662599491715803993296778212463427465525163758689554976516947337079383823676421506528393212521296900649082230143703210167863981341637103039490252519556292245054460868881711894180587587873332463297525466901868037911990780780166912971484322503847554402950890107060325232423519920270366300400138989529931343728943565937717457455935017615540033824408039050087772035733962246778190635705934605530729054566511990071094838956817301682324831011083683587746779869422708221824666664260261345473148800624664973364481733028979206644808991922309062604971793578946591098551404797388181387670062814476522593146170642165132147733273352352702324467881951292938056137709671758536132721182789063175074665610301896603020539352404085622163454633126747830356837189412018972976528691107973659095771901514040617782613706718973847027581098466598486361429571807993495545249691949751882328349606022331897399924432502393633996391658023604396985933131395399067587521047786891345822707883236271203883637014865162474421211400470483038390064835748916864459324533336916666380668977010526755557562284184717133947070767288637376605086979908522704364955287493969437887510930734571237151760977405660498819870260193791026545855514671804945525199887994634357316377624222310104475188594596673511142453517189179027702388205087496266436786045199847913605990078588976850387300859655789244013249126462097314315032376603279435077875101662916816418044715708340783512883468283173941637022383547320379615033162113145983279681924498831006907790102128466283202055016089652820)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20852545590720768010081226896757399]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 152 s33 20992 (Replay.Compact.unpack 152 20992 6606708429053051138269331829009386248240039498766657110049835125624457163026122412117759756781733192098631624296852258482849258650571493706579584806137964036221172850186239197592888579325346565197407453335337906464699873212541607379883045481158770906333836406967131065000373223236659331982723871610477964898213122781810668386382638302524536074094072347249356057706273084943962345403446888161951021048811477763306753389891129628441533978350367965888254744099969715840619517876253632648848891104676343645001895897396560300033800047869426158018270894033124417166572297313621247106843734755152352915936392076049744274266593050381941446007492851736245257821629464960556153156452515293178234452425250041823952967099268445576519827755599446260920035731851842895736100297525263477952264678364239899376882685241368285422840891704904)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284181651669000450294469982339123617036646713253974483495026688 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21143
  rw [show get s34 21143 = 231584178528552284181651669000450294469982339123617036646713253974483495026688 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284181651669000450294469982339123617036646713253974483495026688 : Nat).testBit i → i=41 ∨ i=45 ∨ i=113 ∨ i=157 ∨ i=183 ∨ i=187 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284181651669000450294469982339123617036646713253974483495026688 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284181651669000450294469982339123617036646713253974483495026688 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284181651669000450294469982339123617036646713253974483495026688 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=113 ∨ i.val=157 ∨ i.val=183 ∨ i.val=187 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
