import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 7147429601283) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (.fork (leaf 112711552835717) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 7600770206283894702214)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316510998665))))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 46730922074131) (.fork (leaf 46731190509587) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46731190509573) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (.fork (leaf 117110136283283) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 17044108140563))))) (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 7896026205551489900678) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307817394325) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 120409073885339) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))))) (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (.fork (leaf 121506840682645) (leaf 6936696433977169445004)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 8264866511433774596240)) (.fork (leaf 1335331) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528088969251) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 8486322021408760414342)) (.fork (leaf 22542605918217) (leaf 31339370061861))) (.fork (.fork (leaf 26940786647049) (leaf 57727649128457)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291)))))) (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 102816082665643) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964941) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (leaf 130303739125925))) (.fork (.fork (leaf 130304007577765) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221931)) (.fork (leaf 131404458746027) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607889) (leaf 1466419))))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213598883)))))) (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 99517816152213) (leaf 103916265447589))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 31339772715033)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 95507501207548606221221916) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 139100906021037)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 34638576148527) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519)))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 140200686117039)) (.fork (leaf 140200551866543) (.fork (leaf 9371806279240076607646) (leaf 1581121))))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691389105)) (.fork (leaf 106115691323553) (leaf 7121298999747529801888))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))))) (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))) (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 119311039013063)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921869) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026183699) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237843) (leaf 119311307530389))) (.fork (.fork (leaf 121510330785989) (leaf 121510599237781)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 53332555816989))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911)))))) (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 140202699612375) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 63228831637603) (leaf 63229100073059)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606435250403)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 130307766132901) (leaf 128108474179749))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 1892455) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 1908841))))) (.fork (.fork (.fork (leaf 57731273498665) (leaf 62129454243881)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 57731139051561) (leaf 136904835916005)) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 136904835899593)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 8855486620552901755048)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (leaf 62129856929895) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107185) (leaf 132507192074449))) (.fork (.fork (leaf 132507192074417) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727329415269)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243)))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421719) (leaf 136905775456473))) (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))) (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 140204578824383)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023743073) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3490053) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765))))) (.fork (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3326223) (leaf 3375377))) (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3358995) (leaf 3490067)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3473689))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3277083) (.fork (leaf 3375389) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3522847)))))) (.fork (.fork (.fork (.fork (leaf 3359011) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3522857))))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3359023)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3506479))) (.fork (.fork (leaf 3522863) (leaf 3359031)) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3473719))))) (.fork (.fork (.fork (leaf 3506487) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3326269) (leaf 3350935)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3490125) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3490139)) (.fork (leaf 3211615) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (.fork (leaf 3473761) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3375461) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3506533)) (.fork (leaf 3539301) (.fork (leaf 3408231) (leaf 3424615)))))) (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495)))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10469212167))) (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 1695751)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871))))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 85772107743256))))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (.fork (leaf 94568469331996) (leaf 95667980976156))))) (.fork (.fork (.fork (leaf 100066027552796) (leaf 102265050841116)) (.fork (leaf 10469629980) (leaf 13892812828))) (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (.fork (leaf 131951865233436) (leaf 138548935098396)))))) (.fork (.fork (.fork (.fork (leaf 139648446742556) (leaf 92369580261406)) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 102265856147496)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 138550008840236)))))) (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266795671606) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 138550948364346))))) (.fork (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.upC 19 0 [23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [44, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 53, 45] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.bitC 29 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 37 4 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 4 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 1 (by decide)),(m.bitC 50 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46182978195470,151736094461967,81369497767952,151738241945617,362875617185810,327692318838803,362876690927636,362878838411285,433247582588950,433251877556247,59379265671194,332092513292315,340888606314524,393665164447773,464033908625438,94568470122527,367281180872736,376077273894945,499222576205858,376077810765859,19596021796,23354118181,27649085478,55572729896,57720213545,62015180842,53959954475,57720410156,62015377453,62015639598,57718050863,62013018160,178140481753138,230917039886387,160547220000820,178140479787061,230921334984758,477242008440887,512426380529720,477244156055609,512430675628090,512426378563643,398961164933269543421546557,55572860990,58794086463,63089053760,55033827393,58794152002,63089119299,63089512516,63086891077,34536232497912903700551,178141553659976,169343313154121,486040249208906,521224621297739,521227842523212,486039173369933,521223545458766,21745864784,25503961170,29798928468,21206896726,56109797464,59867893850,64162861148,55570829406,32174977212080062009439,208931102888032,477245766996065,490440443531362,543217001664611,477245765029988,543216462696549,208932176760934,208931637792871,490441517404264,486042933760105,486042931925098,490440978436203,34536448719079703908460,244119770468461,244119233466478,244119231500399,512434434576496,525629111111793,512434432610418,525628572143731,543220758188148,239722258862197,244120305373302,525630184984695,521231601340536,552018464051321,521231599505530,525629646016635,31947657340,33021399165,31410196606,31409672319,31408623744,33021464705,31947067522,31946543235,31945494660,33020809349,33020285062,33019236487,26577834120,26576785545,22281818250,66311590027,67385331852,65774129293,65773605006,65772556431,67385397392,66311000209,66310475922,66309427347,67384217749,67383169174,60941766807,60940718232,56645750937,302267762492004626020765850,274909317206171,274909316681884,257312835670173,556419732115614,547622564827295,547622564303008,547622563254433,556418657849506,556418657325219,556418656276644,538822175264933,538817880297638,279307900653735,279307900129448,279307899080873,261711418069162,261707123101867,560817778692268,547623101763757,547623101239470,560817240772783,279309511921840,274910928015537,274910926442674,279308974526643,279308974002356,279308972953781,270508584964278,270504289996983,560818852565176,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017925607615,552013630640320,218839483159155665702949059,379611858025047785011482821,33945864616760112255176,33946116849130403926219,374793864665728548109258959,2416686261896018120986900336848,2505885644570463920013420826833,2525699939344351588941450088659,218841106616742743149580502,27451673835331179581657,275661800586142430563799258,309522645737434884140306651,295005647204103767823323358,218841991844292096164040931,311907879299243541086212325,23909610725211147210982,2416152808,4026765546,6174249195,10469216492,36780085486,38390698224,40538181874,44833149172,3490025718,4026896632,7248122106,11543089404,37853958398,38390829312,41612054786,45907022084,129757137703173,120959970414854,120959969890567,129756063437064,129756062912777,411265941475594,398071264547083,398071264022796,411265404080397,411265403556110,391704363136410020340699407,391706724319651455163306256,33650536567599693697297,394124871286943072905269522,33945864629959086248211,191337842970900,200133935993109,186939257491734,200133397025047,472847183614232,481643276636441,468448598135066,481643813507355,472846644646172,226526510551325,235322603573534,222127925072159,110874169633,26714110299565811962147,379619974628471217820340517,257527913381994995692802345,2268163679884252701806416826666,276870726549865660946780461,20771693301654273544629246379102543,111947911504,102821106001,110876397906,114094936403,461828554846805744978694485,473913975381508598435877206,494455678061052546466845016,23041778044314926414897535674814810,116241895771,102822875484,301056917940763964056211809,26774038552060572170060962954809698,110339068259,3793203039553154290014651683172,5709682305685905030576451060872606052309700965,36750364204313750999399,19797493857452180194914308276293993,31288614639056880046443,126291426936989628764777006963582243182,84567363952,102284235122,110874038643,309521760167592166357209460,30550979072081988686199,1709784646780773366659653855012440492937593,113021522298,3080069778227238724361444069756,83086161844304760700203810415336296831,478750269027835068952154496,484784271504135513069195650,102285480324,696981374102783342633197795423551758406022,28485177916388060402055,37783490022612003590538,113022505356,102285087117,27747218134252147839375,37783417958417406103954,28485177916384302305683,170161387127468202615645079795671437724,105505984927,8600633083084023788327799076557217,2535609513438380711120368800162,36750364151517326021027,470277161668759962972721572,67797605706495997883648211980384342440,84567036330,3119739471842978618173023195563,664302963572076130396118206641637491347884,3070244840157428127491185906093,680645826161727554313344698854611398824369,37783417958408813056434,170161387176959206638004697094633230775,2416744297419774144189433156024,309522645683402684265075129,20771653687573164220604610439745979,83086648552810605844948581005076337085,24015492190628864552925920927945150,696981374102704108421036125896660724355520,302266581756288517379789249,105505788354,309521760077451992008266181,170161387157184808187556202357419348426,70456386216624327301416111297609929163,102823268812,111948763597,37192869928888724754895,28883300220580992939598538756723152,301056475002715806500065746,84411008364206417289128929221346529748,37783526058004213338582,111412810199,102286004696,37192671763905632932314,2535534550296512689528778559970,19797543375053751772243895710323174,83493163496,111950074345,3793203041324257920268678074859,3783299521305122734857978089964,3525801946881099906468214346221,20771653668229170118764887961440750,284130628156466261864092143,159526589476767630189809071028414845424,3525797111177821447951515521521,114095002098,102820712948,2941500292524776632087035253239,102820975097,116242289146,99062419964,284125610047548079492993534,309522645665377284733538815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 13835353016629909354098087054600839739380611035957213409845927252024006661937087490338344942193718456541806834618744482859356485230616198849850798661998733029901615011630797151431814508032206796543416966575658988699527119786360971868080648764838915142850170302631403768661987330696385871354589642180952744397181417859001765857037749913811852302544663553151349221862735233141859780637078658042773256684298159223972969522708761394071098283927194251621632225390801029704533077033891994028298416282318089539181518228318822832507735992821311955940773663159003454576454955484505347437675188244336050465695058384891894915931070278712584201763061370577620318126296511935623125101564797118604948893829869944811361718352952415942657898832337728610941281094689825365429127071765975839529485627683566575296862658327008869074848875164576522006849879447314860395387991063168841342946379851162121706493860385407415219724010927131161987611732428193720729380680514320695866516293090099504153364499016611449358261263840517965271282776822874397169245285309690164505438723871588649098782332385171609978009945776137343624020919943084394328648446773054536328858832919980061784381005207617177668107662740731714184856598504796412576146522838562206484889785654860950801845588566446659318404480344011453537825105801476985675942391423084024719087699918493858785437675777913815991895885690906015425077146695959793070022315319231597235148648340701538292031565739473068628896962818597694199528054024381016092791896818384357316728339903732031403342155275914828007696034052351225831719086510699845394506280310010447183622914300960120250217475669200799841221106491758918704435847817023661233483452767249758170455557453855719069201708935702046036284097877917488851032589929631632906379050682690787359990777035470297099440522287468298114553870288624820052001984577735644444492877231895001539435550223396420145812025876553253968580475909742034187827118452071650106611735332951538233569964342058913497351214150085227700802305963129157940185258299031979068625245661628554215020287717356672895611985549553097098247390184047254386458009011392545736854746963538738860910433507920284973924938771217802003540830716007970820804229364587886223646694317690802450206741488994123875016337881225904101000739704271369820808021637701771442537864560972686812681585842793508529211624328226656082238305085089340039043507870538689836691942772282697306833409867323619379436337577406933074027661465157593026599260110985636802995111273269087361438918226922477624958843165700946722950467565534756844009142088137980382736205875153345351049618646818580944128568325199847924970054952156777451308948967755894961211777627888795401056819649886500233550754549738289383620758153265033808949528275314211857742840408417958220854005618050769019346552559200947780064684102794294972307076721729546869100933069306327354997473145989817346308026670972797226464714418895584785341711103831232508142820214659240127636113851734196734318061078234850404198419360747134894414014787167299426106353238009858722561794036937713232504200369446976429959454980075141198156474963171554392390862315807111193451985382103943451087865051149979570402015076995788491260132261870585328698068995034102796650720270067997229813327795666301071510279970252564829886164600353301473903155860827598583746571105146924133477969294430339776375803308243796446672122504254680367660335484988989662823713384903594227353183675214502912882559429874191096471141346261682493862535124880097661314729871381578459594778334334392107316625672572928427809820375667638008497860197001355731127607078815135580623101286869599066363860165140360762620397514600034016544504675857724144012306576745869198984195605334191903189613962104043285979447699139404949670878958235405866217838000099332045012084593028992459977257052133245066070441821781632768245599691914957766831002450751269128455331715080937182319078775827734330986967587999693102202251726710627622598811671313872551131944035515863474616168485804369044982188007115922460015368031906724644968095720423742452612821065266510988952443610788775383623750098653452506906780028526148810889898086031249889783176394910424758815698180140621625830999000616477214285758466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2466266734841771506305476989441,34536232493505190302211,10304078169458791172989369094705670,114094805511,555392668548685884668290331002590109766153,3525793483219698919142050632202,24339961175909654795021939850646028,23204007592449161808782309384983057,24501695552863879513411458949485075,23203690671332491853376231406244373,25475914766626949163754738743677463,25151356598886822673028004585443864,24501695551654658545891650421953049,23041728504950476403144989771960859,3793203039553154298817187156508,696982703330798953933988280747377105998368,28558900509164714133691707377095203,37783526084399740719652,99062551077,11419370053893485716239335547484935245432164926,301058836456188620449813056,70456386216624323759461067773664432708,111946928709,115170382406,37783526090996810486344,461828554846790351815905866,4549820300882864086125389451255992195477541451,30830530399284500837729454481379917,30830520495764186554687255288386126,116242420303,2535605886513257809660708524630,252571494288321144833046076759068283479,479948568225676996370371161,70452816175774495827795735522111001182,479958604479581744309408353,70457359891139638563532955323616924260,115168023141,4248716608564269051576838656614,309522350517465511801361002,696982703006230821012279327862065770959468,130087472816109308461992601534741739686213767533165,2387036148572207195174317003374,24015403004544226530929624579445361,2832560357779561272978568680055,2535602258554594675168554422909,25475914766627096899847914417197694,696982703574227489305465605738508566008447,28558900509164714169720504127623808,84567102082,4248764971648702732978275488387,22717170333583424789525594194350724,3783299521304960605267365433990,2079943417378112939908844408540075956081288,250275686990227881483047564,25151445798269497118827035401425550,2416735828444972180940004954767,2535607095586705494845100036752,114097164945,31073919316944844212372974356173459,29856974740725743986936139279012501,115168154262,3119720129029576518541408604824,2416686262338794028548527788697,2416716485631858346873209000660,766338759793851644362577875515574664925469178166285218,195868859424670205243167651,227305210955793596409877412,83492639653,27585315141253940271372237661836199,2050256010267545559614341387177,30830530399284500837703066202313644,25151356598886822673028008880935853,25151356598887265412911171535934382,1709716202168250777424907123517152506123185,309522350373275547270026165,116242879414,25475914766626949163759140548285367,14005995128162472637909275920262976548906111928,2505840915643303708060579304379,30830530399284500837764638585557948,180783851349675411066701948989110227901,2416735831249039425124409578432,30551285345448515605443,309522350535497500080346052,309522350517419321306485701,28558900489821458297999871284515782,17083726644615027721959997740769118729783972832,56249109396183428616651391929325541061720812938626367973102569,630279673577636834714097408899167661915633180220855952970727003127,939942134007534678396459581286849516943144719404143609,516739457412365737325561637284597986358112714941308681117596816383]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 746041222692433022117482298969571122849848236567901923769823136278483400965022912752441983612835995346608020336625558117537430730747962937677819727179638719833042813242649526619350972335144615108473695924091895901178324206327823363743537479533416851297650697398751577980052758336716304415180172526407788426236905876492703566418825233453554155049049898222176517021702805028631938276567538999981355154995652384323653608780390713914767577884464681546527514003887559406031590976918832067970640100858789535938827270951196128133714503778882863632470014156784252468484276331878295265124378640185334463527820431536708749084988967249045994618579628005483908911559611317659698566637668320465656424444928470172448056523177390981564535652818194402382727812097274868410997255144455077006729194198403644488065688938630218464533616771165068593758680500351913131486450352616440111419126278175210792996836421264856516106108961608005419552924215769097764684044757618202321855768053370637195352373446753314226132147774389617017413019214904513673509386200810533577055442577477586800284644457105552716028600667517744809016316502468916265416847763285336756260892019799243441428536620976993434939881030788119193623154077009201238480142411192496211246143597032023481551007501557219786276150701081908073234279610473362317018641023226923642241579658176865606149349748274718016305971746575769347371788417089267570236987112210445411259663114132978432466846967928590183155533499468610914709495174228120523059804867912387117983748873440347856544377113350648168550175731735602074520283022807599234016455838466733155122679067471385131705082796952246451734512922209184510504540557192191930069815584971706214477648616947626673623545183190011539714956967637022099198234781637029760765151222883805759890702631467535405431206744904902445702792503016942361129530275582412488321209808953537687608429184776087219413493050449378356306811098384684924674609634036049640430532064968841120773989285431024265252270399557321802702931444324170084152319653652673114113238377826387685599282037500137991401734126557575409067730369432348475599383896695181207959746773146388571422268827653616012351635665854299980017414512418946271673256109567817471520600278040364123668264520980853560442076368776322310824745871893034991456083315050266645238663368596758050402733108515896132206935823437786989237999281565491711930048566292891722169165710182904287755236633220817053052021087066099052752355121558685123392547665510957679494035973882171332134518539330503341744702468999688674790827403061499941689103665091880934549039095945589007897356672193487981242875627901962266452410479723529778442680850923074632109310249856474894017475083080049313792163400716876887964900408308574195667935447915504610795340483525382246749407550763282800808459015733694106900060800936114722338271432742283811954072204019514900109704901233591011387117253971808044993317396088357203294886099606774914122448944824838386452771146405807722888824895344257842039199482667742721979587456179390280310225148483476274454231729668456108830999993407134566905425555547311852060315611074461882164528229303670938934782)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2416692306967892101700038825001,2377126585694969498077462336558,309522055369566930322854960,2050262054896643601977649828918,1393962083753946948153055914503689797899320,93547211888909206272530530157398728564525203363086,3763492480676610742045980366241,309522350481443313730590114,309522350481443309435622829,139950201111809442241344789331642177712501727139304,93547390322093383221945634094555613650160513357310,2466271564641623431916009690623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1355767923699368436369757734040743973619553368641457043003910368386642924894957313771948097675965906730687093476867973068344078671048297711442700146666833638140875681058592431159705595152875471651483014817846662328736103320479168581534452493982657640441815678143229674373457109923595069168650158209861707110440141941205907157569685767113989239715804068945799863899339091998549981420226315721042512465616534623221617464973661021676679400719206694676126474892999451574187077917010294072033665058812025872817805977691753498621011839753050695707250535755690376217590201266005557936975322287839244698392536321704294444523433820983683724570705409192795725568522670568095173138859332134557747738713817719335072782387006226242515119898214248051211039957852279534777196148339800161854649794052683481469168528022452125749912471130653423368599090231432645386086882481790261668980892603509381007742516940603889969084786999723052615637108143085120811477311766342740171710202597868887139756977575155575258682392885916635113197449147675035173132535787582725410463956491451720608325637832035339851500005913876464227042745124894901917642370582346492643968343556511658765919644479726071659056091405195581756095625367385022650091179342227771992472329401014364791013513766053311774722442482729084566378091692908021247190658283359996114041558336559947274658309733006506469027593945921538667991843392020655313491110991800386846394345408142484844242966903541391825267982652408841052410293483396730080443337762080871965202904249085181930868928419847148760611096658183011129571450389533419292598643848578925384328064431481122831569803670182158585289399294609881025732441217881027928748171467228121487580038214869386909443680501132910191481234834761388410580005219826145161937109105475744447028954011050378467790764361782815484974326479766668372950006220178693723022528126002788935399959757523738264977888108833362981125285071529690467286090088475827226911063457514441995050322825922795165642442155760666303278036063116677518342519626600445235759265952676368649766827524596713092928648446207933540978683958231317491887332629362295787258682570194440281266136589087276526506528767813934073596643669274296053089695845082619810385105953765121237688536536443079572620243163816046181995188340800793276536211836568802712377313926309786065779717316809038640729277564496846411110043600348122283007907674070641212366321923716928832768318566521448102403343264829386760930906929381592708937215340765842135334641308063401730077687706692745838930700019387238525270294232731525672427810064384730836748600611832445261947029603092010222873260707161964313633209998569195314132488095195788853141351016737860298431349144060583619275298279506166565110393041525168076612114357124915723968184983032294883554818148521858349954324098022246868)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3080101211478870072072065390109,170161711725250023999448101722733057615,3080149576924775260475291604602,301053966065349217121375958,3783299521305122734856098256600,1792746345404554734455266416345,3783299521305122776637540636380,3783299521305122741453168023261,102283253470,3773352469772257303686535321311,85080734143396498347589266646191609573,309521759464795296782259953,2416716485631858346873209132786,460609887939227939716798195,696982703574088768684406086027454928885501,115169990398,3773388737842498116878146017023,19797979189192029207236948254070581,680641837828544599656069614922436250605370,1393962081968728435298657111581857964595003,28558900509164714133691707108661052,25475914764209097614608468057954124,24015403004544226548948421135439693,16795697236111733224310114855851904,16795697236111733224310110560360322,137590757446037100084413951874872809360,51428123549064938966202295262736755612905010825285354989852608,6277847118769731033287335038019902822353160487874722437058,23041728506161468258095874416711619,114738405609349746892804375685779272956878024841168,1127143484835676647065995439496477155432411,1709716202167943696959391352833303850260452,2535609511667060901494671611878,5136291139280310820864077681696883272485193404075245825769052629866495]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5444893497741810363662821828724721017481706640286193828462874321485106888002238414419519113747146438467797118218196910937506792497078031264753334282586995379910685617625943168546730474844896154615331358006817132813784402289517365431928738328906211964912843716684127997779752305599847770189497347533374815302934396557925403031014069187263250905461995567033792471469983799540471229364795468270875484486252552699692863235964226843697581797948960690433334747231121569345000443668927525841246276990889903411936908059932215505491999539031407062663145012912874149582933513949167211261309646346732790971612073424504354907019334089503807797880987410458897069220311112038278715476914552707113418987025297358241140990540341936716465115753213509502904260626481292631891426666704701262201869462426642756774600057993326555357866849100235272571142537452684586894658152762609605049485763007323100397242893256169308115550642196405234741356191914255988559879492301033546598521927093652981393025741187928882292300545194831189115341658573634438416520551922173023841953106859318025201103446262857903183138827823224232840714001091050344212456190410415695161289452550272719071508735923649451839986223794873007729659686433618874382809056246813750367907250847578603122511184397331156827950243298313465747971266127266586220841787757180745343814839018555643922834778477620587740149555428993278526623294496275558035020480747087198996203363145514809100530005899910499468354310621371917578351403691795695885897300285352915549753237852271676976606322000285317383870259336848922435880077283092852124133799750789856288542994891878889861723147868758047811309996793242841506141144857643212120626068670236839918218445881428403239156080269667270859058438231203358556202306936904825319366284938459843362031036883289016101355792765120826879791497084688298471759171457227733735691067870425872120081483589612291280202145409701016534493350506639576195092980550238742476880398097903594881816975136342921632804556689942177540399931935014015684407281048435264112705315561301939825925202761561499949223396004562848685698154562506474607298940277941888622625875641085795462648539604439253690818328831636093499770499998314236929096655286368313413156633160930895535440224679562364323650676912475240960018705107266228232386777576407982622597333411807423706501490882262658574161998528818890474715450520732236833966538359716017244298283699569661108194995666838632187097980375028269745235431088606595132563137691738331071270357313613266242310253094033643715765515887719357407460815322961034702088770646771295260905339253251902567388057835586700451501057917274917845262070818125726462560155174320016529999426499594819329420546610225980312006247862995808803212620607520826015321521655242047254570750082675401887691627399154467842399880121056391671070447434928701601979015412089287444143887719705003076214109789570388799832281106032239226576491044952082868753237037611549143311371419617332958)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [84566579427,85080734083956028483959120700346538213,2773092081588683954088936249577,3367345621852282965716307155183,170161386959073295324543104441144777036,3763492480381408725488492255566,3109780340941191465814249511247,22717170333585490824875045145942352,3763492480381300654490599135569,111947454802,113021065555,3763492480381408776077034002772,374776154674522877107837270,3070166259093691429063660083543,27747218134218052376922,114094020955,113020541276,110873254237,302259497341767517918796126,461828554846790343225612639,2416716485041508486718147041632,29856974723799011120428926998321506,37339633152170875230564,24015403004543193405155310282774885,25151356598887265412911167240444262,309522645737434884140308839,3793181271361012626553895590249,116241766762,4159633293247878345022501788011,2535607095586795566837647448428,85080896313544063617944993504364599661,25475944477188039748974511996180846,3773395996563080669823899801967,696981373615926283982748220930853237168496,111949289841,3070233959382329738058779629938,3624823851101936661010415196531,374784271350003903954098549,3783299521305122770042350180729,32470161148251430590843,224883521943210515346954621,29856974723800339718409370964760958,379620269776376397172644223,37192743583977506773377,37192743713720954689924,696981374102783361978372380764608531011974,116241963400,277154422952952319776017004200585206157,36749391385007697303952,23909826915584906828178,1065678039078857287007594720008810947028783441850046868,33649779844097590303126,35420667275173707651480,26861378024972473801114,23909718829193849739676,83086161844304760257265753474571835807,2270441056083287990353557031297974744521124,34684040540910610684326,33059484033738884520360,257528946796050265823353261,2476113429001218344082526771630,3654553752791684163433583876529,680641837828594145062787109152332346169778,23041728536384761322409794609125811,3793203041324257920268679125428,23909772878986988362165,32321614270791040506295,3763491271455481050852513192377,696981373615698460698393135481845781010880,3763492480381300700669818608065,696982703574187872805471228394173193689538,304684727102000548824914372,307094610216265481500694983,224887063195659512342092232,307104350097061633353292234,3109852876342722328979213031884,37191554706249824999886,102822353360,3793203037191682791817545259473,270826244341085788651362770,3773395996563116707419159271891,3763492480676610709047746140628,37486702611429177891286,27451565702741574982104,470287197922664710911760858,3763492480381246595901639006683,459410703171527897864083933,276870726549887653323348449,10385851581424081578169382155885030,22717170333583424789525594193959399,4129922732009881286858633026025,162181069680248259861680166990502435307,276872497779647279658539502,2416724952245188739340851321328,270826835159379685299526130,1911606726310358863196350618100,244598398151462392337370587051221883383,374785156793719442012576249,93547211812674656426984905646045311060004011448826,208706970219438945517326738501703473659,28558900523671824005096054224493052,468280382616925646485327670351186534472190,93547211834452727991163557744096905018300101368319]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8377017704869436579565133140365309953335811184834122818004890903781912886414145943894492630461955764665719087939051066401238221238074316856968392489028690355392703719249133048416719553772859389486724907957927441445260480539797945923210302724764885851338286515852678903962094326264131224372322396323400659457740389393703761277117662105794359768207556953808965377771546284281560810424219101826327004433179767965810693839068202000605970569864883618568145465915299436647980940274106655305960509806937736847822446879305004586051095989922708673872627396108540351407394776553994519125720685347048683481968593350660967673101022198329090471856718716786088801618797769810871419122945842499591186375666904023755778423036779434832893905528276490383790684216851574699459914125226189759666085543763386908110334486605957373540566765966790660198728874195575761320495204119488623421282252369814534844938882010416450926565034781054963942032859901538038192491040236703271620386930996834117716154743357481773092894145251011642801507503766600624168613717564089083991670888656992722901882146241717094334723830009800810818491841715081469161770319025122091446064318549262932431254679628909699778508058719457738378140307180168709159961285164844456143236530431429339838052042110501043279725395703421877029051934673947933151200604578882306501223339073126145375720255844672251016057681730027801784371814787343001461636917764174570019052112284898122116835186263252237583125325567761803980185252290742298325836993865775708758114187913403463126513909842086318280556254057054444315258005773019210921825306317912647127758000447980558195584733465638476333489810578247202741643229482511835992467273998135454149870903674441934134641720268686725996999706152442204748538919516265513140375129145278580148815749852657347809229947131205567552979165638055349984662055498712639071448018854251197133596286502395501135079008158975519067957492398579891270234759802500467280705483226275526977074670761120798330551783250228206334152114255011602609449293759612393445350739033651048267844112166524633101034721620183512692442955783263730865096439548339489722226412392804831047791233361001037940524042054389232256297432020823085486693505716777312099405494997670754115234718599931314477550937038578329528179156015147889075684813035958536580402202436715605327052021558571443134376913177014079655538135185947842662683792530451419457095372682396582893904865808854592986243537704991470611685733835263909074625944192306093826635864673469988813571051094074028094486414084086149321897613541155648054089439717170057272733441879727748492596411199761740426281765716958591557801896627202036558718603275724392718389295894544839074514535675301665826077212046565102107798894801630401374063986960533382548082889961948385139767614600339331819594918343949529056669631479756896096163678105948486586513754539765779467857553742898502312971641237944173984852795862663709950073601002105360770497752175337124589859864356850648444592080369024299962800539259004875453880918572726949755412414676997040806273151497543032305154144978872281284529671379710725856878984813838617613512837464789987183071189301068831408858352581062457999348020930109992600349690446731511959915349)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11419364614693906465352469678792209007138249216,766340586893992893533438285513484063319549217531173377,766340586893987445692172983023520330901714524831685122,766338759615527368489974011869836506640269447808358915,11419337390775324566684120441866408136355813892,93547211812674656183665328342757071190714143152645,11419337375489121663807928019429119427206912518,93547211829011533677294870309148091413768471517703,766338759124829293058957126900209415329783226971658760,766338759883054629808998313712423836599827503944505865,6277847119135641753075587821659124541436483431798753401354,6277859094680102643987153882836980568439955209662520629775,766338758901761937419448668019683080019917711809387024,766338759615494694735311241615702876653544006965402129,93547211812674656427182989350662795826670667504147,3763492480381408751883483224597,3644650234838908650420291541527,188758245818256041771140290495912909337,32174472690159508331034,32173968282603196324379,27451601799733551110685,34535655966782998518302,34535439789602838223391,27451890065298370402848,34535655962384952007201,31584104822205959608866,29517817271173190392355,29517817253581004347940,30108185121534821669413,31584104822205691009574,309522645737445879256586791,33945288085635041663528,309522350517419322648664617,31436639013189729229354,360275537912893099765471787,340930363327552033328273964,442485446296811935570008621,442483380261475680100227630,324003335781555780356020783,355439244482743809409620529,423142632912737698656754226,305885389230775280165755445,324003336069786156507732534,301051014243997462827768375,1257819624170995367112986008120,3763491271455481050856539724345,3109856503562975099229216086586,8600633083084024328786146398640699,67796956609947007405797159546214554172,493256788495342665231178301,493257378863210619048630846,4120007120223468589941995543103,4090253029095270880087980481089,4090272371908672979719595072067,4090301392622498481251604568645,115167763016,115168221769,4248692427096181505826641582667,4248709354123799555275068381773,4248740792394188442878695840335,4248757717651027156438692469329,113023031890,4169524721794883800937960512084,116242487893,105504938582,475112864947218479671548504,475123491568991181428038234,106579532380,109798922845,109798988382,109800495711,93547211834452727991163557744096905018300101925472,93547211834452727991163557744096905018300101663329,93547211834452727991163557744096905018300101204578,93547211834452727991163557744096905018301444201059,93547211834452727991163557744096905018300097206884,93547211834452727991163557744096905018300101466725,93547211834452727991163557744096905024899856144998,93547211834452727991163557744096905018300097075815,93547211834452727991163557744096905018300101270120,93547211834452727991163557744096905018300099435113,766338759347858529763914716345877403077339168382261867,766338759347836747704261011098980488300867620344306284,766340586893960216455705575290482330572878033226504813,766338759347836747703611865044477696996534712956426863,766338759347836747703611865039641845981994019995392624,30255578934535570725490,34682797512225863113331,4863988756925356662,1393962081968589772715925433176769098652281,1393962081968589772715925325068384051108476,32470161148247404026494,34683229879785960839807,766338758901653039751036522735214243766454639090145923,24795342688717003561608,766338758901756492901415663808201217281043911525669517,4576066273292425871,220051213280179667255106192,30831778316589461103425851427265171,421299188359190154210207648919231782132434453199366342938280336020,302267467019820483630144150,99064257175,696973397598874853089400212353379520748184,696973397598874853089400212283006481111705,3070244848421623515705372252827,208703562655783283247874723706804443807,1049896470536797712518548265635,2476164203885642158507327036068,766338758901653039751036502928173615200370240704092840,2476109802223759500195002423977,93547211779986943328983956574420459460914169911979,2337456890013122228009368132269,277154422952952319775800802829289527985,34978161647371867462322,411048357058066173695498932,166173297343346817027320409715485776565,2535534551182082530044854180536,309522645611320888891644603,23041728506157336133369171758684860,28485214011174031923902,28485213877015359724226,3763492480676610673863373527747,28883389355890008650011861386042053,102285613768,83086161804701564202666733377900813005,25232525848965277569521101042522830,25232347580763326756366459656608463,42388588039088110638547471222378470547784763153111,25151356591633120091309052928170712,24015403004543045831202720606362329,295009337021325854985067226,11419337375489121663811554796887963314731031259,2535534551182082505855598107356,2535534551182082510253644618461,24339961177118137820708011818654431,696982703574019444042058530777271878261474,3763492480381300674281539541733,3109856503120181183861853428454,29856974723800044570495395517995751,244588337076039802588686110220977740520,680636517184281176642360187802761217317610,11419337375489121693518488962278246024785894123,392916535835196397548018412,93547211850792928230293718902686307102446689557230,27585225980556892053241344731945711,37783490024808610929393,309522350535433726526888690,3109858921414632362678089489140,29856974723800044570495395249560309,307094757591989314265684727,256315593253331624262572795,35126023839124121131774,914746799889189085788320324952080806714111,3109856503562993133419739552513,3783299521305176813237878627074,28042438110221288938244,168822178809387606603971444087015480073,2535609511666448367960056044298,4248723863004630468084084710155,309522645683378489909811982,295009779833293012843764495,3763492480381156550297638574864,37192905966481298561810,3783299521305176784648696470291,22067737067318784428360186361944853,79734545174,461828554846816746537982744,275668145689535280325761817,290175256083412164899937051,123626479682905264308842688850356738846,696981373615817302942164531988236096936736,11419337375486687418088860263014276131168164641,304684728399169200084917028,2535534550886862549679277382438,2535534550296422617535426108199,34481304692310739782954165007096617,29856964820279730287453196325002027,62276107467147748232643990811998510291053158996045869745511218,301058541308287839143500596,28883300220580402643788181124979509,6277847120962875704225841684824473893297694883087655312184,6277847120962875704225844118802760432326140527570770402108,34093618750726335109950,220049884916230249637976896,6277859095046013380105638101137624309932107398573135338306,3892234614885201898028365323076,766338759793944212464818295332922365921490814506310471,102820191048,85080896125315515197526168269056842573,1562661709797213443431865141551856916339541,461828407020607583086943062,2080011867345974132072969990744461946952536,309522350517465500525960026,10142373488557809100456557798529884,6277847112922341701640490707409618639410581616222312209245,85080734083981415483268999769270229855,309521760167550372834745185,304682366206947704148237155,304682365954746121257392997,3119751561396466806824578521959,10142363585037494817379169937857387,555407955725550533873889756378362844355437,85080571794990405781694210867874372466,3119683859484370893158216047475,93547211872570335099166563464205848779155363273589,94767127414,25556767106472755577960190534163319,222466703393909317098969977,2535534551182010465858578979706,304676020545159103629892476,20365421138231644363140675460995966,766340586893992893533438226054883853881721045436537727,23204334450932379557535878146890625,23203690676168195185877944975694723,23909772878988867476356,2535609505025548430636440001413,93547211780000236501397542482871469728993860852614,696982703330798934589699265315005591985031,276870726549892051369925517,374785156793719442013100943,93547211899790265996642083484598241950710410451860,3070240004454149668973682400149,67798741600669224645452894423341996951,51428123549063842839996078480182290781595219481677732583480218,309522350535433719547337628,24339485792427016597706669793254302,308304569143664240955300769,3525804365175551058874964515748,421299389594310476041471329584218375798139122124642304112655801256,2822654423304230979103673424809,28484673341697928469419,766338759615527368490217400785080326685356814823791532,4288337944261762636880856685485,295009779797257610433043375,275659882106665202764094385,3466348180898894686956422929331,577178715886279451109385750502753301633973,3773352469772257303688146197430,83086161844304760256977487909752544186,19797493857452180447155474391047102,92813873786298409943860295570383151846685578009541,3451291181574281149378572087777530442050410992868443995171534282857442,851173002361995906135395818567090132026336187245811547309013369330901693026419579824364199748691343350771,42076497021216851129351651770253174922636489342337803302122529929719323647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 165134677001745902628961173018008860198736792134007680835068895543709108199558072663992693309089588444471306786920906548258822069130914887623173816630172192773372308249098662988856767676925819183887605298804733557770744257779151679158951810209050966967767270492062243124228914889861192046139387944935617073989102052391214611379507139215453561092203411948280264140180654139676175812822623601209183184593488101661883475224996064775152805801543884325746526224482228776174385213491941834945675869239707158000181924095462177733567279915474451876060629689822232608292679630901695422509938461418005838438552781131983666555230766850414702552113962139912833424701467359170014144722471154156878794544676753003105064549539591203802156370441649720307544519335668051542259235439098624990116356039046538604362481093744102157966499692618074369434449641635539360483087368328497907732951938302324515676717374898127224112279932958409800984284045101925817050310882848618827096509012203730772798456130350314079706520328639907939420131409987708463135074151072664539126868174699776225696105908792718832122658562449777519147661399436231138838906090361920680541903699078265550096607251469555668122203195443489487914348572869035890653218034220807431253293436418979899068573792596158335005562266572758868688922648437610653469882293474977746558680997158951508007140160735975974826791742063994681680808183011078910535285955574282927543212564598879698256905830731886549027995606903849961224630581209800329028316286648298188575337154040008205526346978085281637876292396941745807603880975524786459946505118856285087150219579435260306991358292859261403926125331454357563213439815092069394501976259820841505489398537368045222110541023229182159295400465959069298656262676020189327288644541027208602077913702076433239627942697143441367638251534849294413407907047838833527495977311369709408732135444889121443831832862136503447555562070325617003032444617271293184546666758126676713213013464035874056270483895953030940697132068293030584864638449893700981163414870333987770916068031831255879397058785201666742779690698518586829183884768043793924828088941420035044012987634551831133873038256341274903974461997236951746053006009028949732361806428411490797663322281907585631051189741293878087496727676687089872194193097927328394593681523092045439652046180861950691443445149751695257564804597353105723541719384044655821425034121638946838386133046553170713025589155487990448972865977517112595327312772000199608162837144724169547438881146482076558986123481117290180939273207945553122605878385055278727556814777340758579819864280638849307641571940600945743958953921290777731111880746681682980122410989792564747694510082612320786537422245060268549941014719707176198594415287030224758651787251317451371853423601384973819183066711454081538023819744592555086381070415471238107386947068676438581416812135971689420913539685091364829515335579543934166432804967975663930964797796362783846890082335302248828793705770999573617544118150638004950284676471149299499226245762286470607489271613956504866265321562670524272268312094942739782468243960040762635500901210290188517649705066776732087856299228306863297477396652691732837197760199479109960022309550295591784015283542690466479705704260861000160570830805946723141172511963712956063543997309328549559320927995748801077751268277486463027934260758599425040987044737235937132670549985275954761554131329469200423329668149750214234049789445152379148145870985428396109961769221185962199594627996836381956656803218689765668976990098982518330164124763232183556560081966467547654531676612193188794861084435699507960726037565530747873829593048301805151390519026128995958917503926758119342660117454407210215730167807288701277307158078702064266963331504136190274202659869866514149937937424813625589481230409013295931182292730)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1842265156787323367406785076341,3080062522310741434399067479176,85080896402679367025142574303210151323,309522645683402684265078172,631635859755516942799583184777927449517497,766338758901653039751036493024652710567450296144403911,4462595629039074310625894534258144,6277847112922341728863745729857031337128693667546252877304,766335834515715846070454461861892166127007482575134207]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 249052163724689275052978990110209630949897409239843886753133784511269409587045414675167914075290077763506524972143770819507635295300033038132671855366559859364693854188487330050996982955255500431080151218397759039229588100851290984596146504845328098251949070603586926900433720641781283963529169370208012365709430261235858960811282227458714029247822924782575740666130595978497961041884083517219900922173191661657983588882926865911544874020443033213863972570084077394033404234496008912032295398816800999451553718314073336148590599960027388481156823657074373961343705562018651541943490943679041480594955554365549264577327000017080478176991663166346366989673687871570866108492003842615632457109033772708341739880949964241184216516310774836684656046812402250813186899246248049505653626105862580735039044957006676227158842612698333738642661038657809262597012418179515007880027427483835475923489968881866329981786299446955558572715179936613043144131027343986231539930257491844038664033110854087474476803421771345126986682031582955369575055627139691039464904236066861937534248876471024804984990510207161204097509123436128861812477022725976876362576393343512853025592335558929679501476212197782447990733388723382674139184687286541599381482212998295809008519786928209195203330539330629098691074999726696918499336456814205462767458927430583560681232401592207101420298584670122028328363386806336279107530869296352876546961473063268781710952919399421496600780022978546925139673289285121700095035042545983847031869348810187044293811589154186471019681209714529611374876934839357725619443630090577212260179112316051482573468184366117428221658795294360803199392043301859095080188142930082275888951086297568515182592110685058132604276216209437769208942801072904543618246407072090791993330196442868401977605613738396337989629734921983977293495604300903204797101596300120636040006826008778369983592807724839313713176029930638423553575089420952125318492683353641819358960836447211772817491727594373780884365014005429953119467591004884719368314976468237512597381644092036188970042107182570106236432378581810861125424531731460497086522355463343484657170378604612985464095167659924884310523166484760434545291640712916313297159195814896875770499074177343774644663464208907304426152438917106490149843722440026230380946255993474419586494208400893872539025612333432226294722363663025669512934472489750598339073491944176547515333284937094664730211420264698418585774926843974690693701553228243695093758997845605923096140273602389988998948845919011338887816874573135484978782623124556553202452991024341934747017391184401950227297226367159190317810294576187242131648745627090621915875855554575924828926320574377519689483897788114396241958486310916428917292181144799800736255493803230899240473806788621107083812604610787827901592333978542)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522645521213711166447116,3119763660248158914107237441047,229723357652873638582656570,309522350535497504375316031,6277859095046013380098989446090384022486368798466789711435,7367990149743353426,305894981537693609132596819,305885979526585640750292564,766338758901653039751036463306838212818674513158741589,766340586893987445692416421493844046101574670340791897,3070244839271966386558696988250,479958309151519384916860509,186099059372725088610732357153108663902,6277862089297492823678043606049949192322902496781889642080,34979170576848733150817,362686601186334227162308195,309522350373304133230173796,5174388188365004046107196731675076593772895845,5709671412662073875523514545575574218505494120,91545706089,30992779768966032055331598674665068,3783451845220452324605416939119,285334093019179959473774192,766340586893987445692416371938764150946801891847118449,4486124022847381107,17363565088512509717354553282829941,170161387176995477069626962895728025213,3070166259093691409269766528638,374785747035484401603124863,295005647204103770776641152,166172485720110228386743467371007909507,74445774203715786664649797383481400967,36749301299813494136457,309521760131528181208063629,284125314881608709078589070,24014927624686742370886763183382160,257528356446190115056557713,34805427028982903952681496392343186,37783490022612004642453,67797524626382444011397843746247810711,3367337155682124784364033810073,766340221518589003995540058558907263385666891838758555,3070196483124643542324197760669,24015373314535170207209913720807071,305894981753872993953128099,2416692306525116194132773707441,4129908220029492986305797824178,288967806633961536579772083,307088411101201899805122228,34388009943404070903478,1393962081968768049379914243750654737227451,2416692306082340262380816703164,281709381649664939238497982,33507511276721658901699567054593727,33059375901157869919937,270830671523630291931274946,33060384775652712029892,30831481242416236046875731857120965,226094366260204621716725447,13630789516704225927292148277976777,27894846130026611875531,58491062406781639478676247560183127758,10304058361208794047365393947500242,3109856503120181183866148921043,10304702158946406833337084407160534,85080734004727865674042408792043953879,411053226980487224038825690,34156488999187795608453321167871711,3763488852275532122114085494496,23123185018779166221138430469644007,22717170333585490806856248589950696,253907698650631610280138872415893888747,766338758901653039751036502928173615200394434523307759,33797822254624552361713,276871759909884328860098290,276871759909884331276017395,295005647150023189973278456,22717170368644487329768272528842490,362693684952237913229598460,307093871986212386994331392,2495963991697106281476292222725,37191897052389272592135,3080101211331458262263919058696,247857539806734889492553483,10323243193606833109676427832760061685030465207014581935885,555392667169343382335576779598782557101839,19148456740462739556785849406529300,3981529557882281751,5709682301696517132684382637595283649372757789,37192960029470452227871,35422018535405181607713,78432889818080562102233055728447397667,766338759303267928402513909490425330668206464878976804,680645826161727554313344410589044968660773,2535592580064181925415606460199,26861720371111921393448,35421856282648058961705,93547211779986943328983943274760524019120837631788,37783526058003408854829,31436639006588096061232,37783489989615380242225,766338758901653039751036463306838212638519533487922994,27156868263103848161075,442483380261466868974722868,459410703171512495842434869,309513495017311066246389558,379621155166037737070305079,93547390322088730923821730351045570051286512901948,11419337375488310119797086698168755186928131901,93547211823563691843936385236446019105684797464382,93547211872564352680551523975171962575859419914051,20771693325836184570245129604603716,3109852876490368361153159929669,3525804362961725590651708677958,93547211899798241364616792979835664793072092520264,3525793483957514632296224038729,1911606726310196707220949704526,6277847120231232594391664371405547641167491650405884862287,3367348035571725408464978878288,766338759124829279101332984604610407153274659404128081,4090256657200985375872209493844,23041778053986333224013949181927253,29856964834787577992600490628915030,10142234890053606314054211425574743,20608176124192823071773857920720728,15091123008167146522075523541245785,51428123608934257413256513201244992090423236514740472577400668,85080896363065285472934564519535353693,85080896432395979681468193672747458398,85080896432375420415290347995272290143,85080734083947566003203784101304639328,253907698650631607918955630976775790433,85080734083962073113039159651401113442,57163132643667681455728475384666267491,236630168396478300087043061359214993252,70456386216586847059251190246918004581,77102688553871819059429653044181704554,83085512351595613066579389929799950187,555392668548685893131951695983097139044204,128617809089700860333219428829049656055407378112369,305892915610443749014708082,28042438110216990334835,421299389594304486806378721669337630789413067770802047400446730100,37339633152170874707831,766340221518605328906654994906525464682587081128484731,3763491271455138750896580501374,29856974723800044516414816594993023,421300193063314647335240233758126505451473287103535498092287041409,2535607095586705494857716998018,305886274782577214113619843,3109858921414614328486222700420,10304078168249422613473980783992711,2080014525801965732132583763304575209906056,766338758901653043738801709065109255682756981673467787,461847149182795861154799501,3773395998924552176819246735246,162184314905402554967696391214505009041,3070244840157428127491186433938,307104350925728376260304788,766340586893992893533681674428727883364636584546606998,212796772756690750714388375,766340221518588995353042730433112264930994085498658712,309521759915322405422931865,430393531643407235837730715,34536502762275232358300,51428123584992669724129879514193721628178035709549278479196062,51428123579002704995784107940083604614018463076427284993417120,2416740668871193653455987449761,6277847120231232741412258426060409053984792800077273046949,1065605694123323202886403400936096342299163153603370921,374785747035486605189783467,461828554846755158048350125,2416716486369800167415628996526,766338758901761937419286398828453220069020861453442992,6277859094679968839517958163793516954374955645125952675762,10385851611655196043942966307626931,3783299521305050719057461845941,37783489987422799667128,3783298310312817347042902777788,24421288964529243791253746905587652,3763488852275622205095306239941,23041778062448813961316353404706758,3763488851832612035582506213320,1238011374025863440584814305228,309522350535486500937539534,309522350535400735809118160,3763492480381246611295070232529,3763488851832612105955277447122,379621450331966117467987923,24502408684908899866776931010027477,309522645737445878182715351,305885389230764286928855001,295005647258153567937765338,309522645737434879845343195,766340221518567217283588120463498604635986954321502176,93547390322082082268764587752211404048006437052389,32322569069099636367334,4169507788863406813614909300711,307100808070002313457344489,20203696714369596246749858442813420,20771653705707346338470061759668206,1911606726310106615428599455727,309522645665377289028509686,2535609513290770771524779253751,84416120086088964778120943507185508345,6277859094679968861298024137962447011311152484742625107963,33650122190237037895677,11419359170842272449755661368649301571787464703]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 250961743529593375163705611167863307790140128558038093941783442653101870752820210105716000710644569048364303732856466073027042555951855481803458490712446084873821914141539109455729510265550455242479640905640562435214946297469231891035830364872436197993215263897700636128672303910774097660783300389441131249042496837369082906538650051935415533649772167174988201518796236492408621163248129261881838876227240875523215910842558483023303223521135001297797928006085074781266200994796504211212198297354729385443807902892265896222872012796026810921896526558280049514181655747238783556473055710846611892773274837041901878154501642863527543957574269466795715366992222573222453296163176913045312590803858985090844839228899024341160765879694698576973899678664977262308993397955394914501689507060906770758466734774835005920936465427963420269607620888220443884679654849292100492416451876885113822330757447837852625864700123842914129551143024004662534913152154783510940170045456649772603504742684648938687997263887991424499689169579051920567327377652583827509249729027645400205905143944721114830357116114667515791794466363653524524134055581142948404352843278105139272449018848165175892283005296590358946840561855861588444267469004434118402232421838861180824305775601158447815893411097272464348301162994041129807461709418389111951088033676800169825923148514102179118526118966451252630883963631686684883508056890434975319848866153332459285581951254768044226836474421664997408724190114749252375272511482320375025016085546474122118354353688125835068767629367718384103031903112877737236557886147497054109382375749099412439724433647938562320820438668259387108142462962879432255930757436886122912623536234153026855444028544022612580595113923185506861669877345482658560853709906316189444132725129663393430366931042846749430748992514622261857684321870997945047300927269263704413276260754135796417873603155665767954565990236071209071412504682330731120219978721703110836090766668915327784431399062409211375272734234855920103016305556578688157231771854340638272050228446160438556871813550088222270798573905323558102668007288093424959915025447234571947374019998278718489827769303086032530586360251219860148519419124766024495368173638980477978430203656645814218117894429322754402468262619036501447533655257299215833010829446940976965811249566210400848720186777631602377054945285114936528976173938557140369118914995653584129361626904166683166388048951405140057850634395648840711556192700843927141638280619500485038216405808150912590829948873022835559586933485989556182076438891331049266454896955641824276520778314108579629553261913460519148104463218385353558025666679723076532795424588250645205857915707764054164759106850239568610970905428083929763510288396620002935790891028052004095081698009173419183012974082402804792838765638842668680916746190943667876891437989491966138923205736372979279597018730465250052258512666817151975470132008648137974250011474633317778099526015210610380577783690893909487744085135019119401205018103869054580689581308972434985562194800052927413445357803622395210051877232758152991386606175661977173752324665349777067896791966785734364386913917902645005637143127769489732498225770881065894283587120601310053639886759458849374399760795945119988132709820879139007962586185202827558733016180070930215290380494923333183733128732198297420292380618180456933368703490055137557213199790732312123298201525593947734785049946985728420917979010344975836990051989760806411591112666313600082287163238163440832241304573831281616973267953593387324259076141245369656094464000266640342325048533555947744316278194346003052849473151065918191271749014141890334000)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3451292827882945178497734662662998933592457932933770148752010549075975,85080896155026076140375294866635923465,10385851605610567035968202602881040,3793203037191682791815397777425,85080896402660028639697695478945652755,696982703330798950301011905231397888139285,3080149578991026745310465466390,304684285785520993186750487,25151445730569651220407800007073816,275666523384999464892768284,766340952447862637679229393916854755099464546982436896,3080149578991026780494838079521,274510732585297806310147881850239230034,2535602259293131206179828703315,766340221518518216620723214846793140234911058603679900,257529684737870812538511517,2535534550739288608089818243231,2416692307115520097479606182048,337597330832058472004274308975615875162286,276871759909884336914473135,93547211779986943328983943274760524003723109048496,2416716485631804297076852039857,83492839622,1257898212318245725861173305550,2535602251470738844647222157519,233350430349677100989063376,23204334450932379575563471869649193,2535607095586705494845100040546,11419337375486687467607672678926680195785400683,6277865081356719887477342408403268287009576719397991686514,6277865081356719887477342408403268287009576719397991686516,2535609512109170225729085284725,3783433712218764051448315224438,766338758901653039751036463306838212836695512495530360,6277859094679968839517957433626771222914748303440366379385,2535602251470486610076297372026,380830377106427428381630858,23023788617133426319755,766338759303262483884643164571489602391445357394600332,766338759124829297048263796157349995669891000876343695,421300393955117051146276940532586175297509839358561220326186754510,30830500685095895032000235791360495,11419337386123026512098974354987959332345586160,51428221703614649596411895347169716571155404465006235282153971,766340221607835532292402822129870265606200683804336630,127330109607143940316753442294769067889812899069503087629825531322096013648903256645411327]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 28534871639861922652128298788985814231187242671841769122158209452455134003339228773879983466737826103976891849706141005734568476532437261615832641505498188134539613786274934249858476693118898822188589106105481912657804944226836288896555668956703248824441000427838840017071046615842020279736430974701853285086816373500312032819767928272233110882671158797238523035042501015458085461690306241216829758533012408951401780184165163738420551234955945904640367280522318442773158197421128600320264829461925165910050359818495550632657601763892988757655799769729874756749342482938975431921259425304073431952407218511829451908748282558209892565662173240247244167061551376651910378906709198726844017784069201608114386266232187155539334949899664650284126927894320276740683156243782681019946866748117036338872856646324055871952541466552655803060932701034143438206173845723119019054089239821590822766317761692920413980144191935677639167495852208303692046678388121004742520837236774384258585384868202885476385984335267981620925601214347296021681530450610046221402971174630829075442149851636178356904014301447187278169566839800208763184531409875868387725189747471383808861036460053306502559406520095877950486714181038286167070001635756825631891901840146367370617465564434706649859649857640645942402170964785866694171568357531065633752807692843435033987433010540365610067426225544105521831845136275820409531399293580332782183157405911997746276949525359099996678390521721320901205290064759282313456681965227222234259952914572331057669665494200960590232946564049173977379990988496220973642307105535287705833784509074605940842758518334804858654588233897794009496040647138930242497132624842100934638474637301066739711155047249539887040480163811523623928109096719183995120931397393971637403402462182969309563372458041027502498904836663779693716888122672904503450630895201448895498694508550456742675085429080664483875108869240394238990299676139482450288129760145824868247021902418276890034388263880138299995925593046878743880336919322406212253886810924014722370532923017447355008286012885639394308022159798779490766580372875786139752789191939301841685568010715251414812356636258296869425607834519448361090280634665732031729971993850237106229341469896048789576719282453699526103170708139366793415422448160962284170312415091135415678169008450229464137084176815220069529623393455311399054179959865526845453579355000654081834733259421582083320254019688730190782994012052525297515671489366221926143777140797964210902267392060932994340818383417785716934413864925869813114892654604726424596270127933992601008188782522965180975638737359134081145091431505234162462596297840512047718642682271650181192302647543577136241372245867174198457006394293315878206303075286143570081916835052714852924257520274119033165697881271123023808847094696351679946116555568515287407648798827082111015980364098206311388480061608550319231634383853347227451060522625128850593900666644346118395560666752125545776607160477)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [23042055352555132608752573768671787,3763492480380958365525756191310,1393962081968589772715925415162370584846927,309522350535468915193946713,766338758901653045733049360841702747286731878092350082,170156843362579416188764316596727096020,11419337386787640509991432291349768878367646441,4288357287075164736513544495860,11419337375486687467607672678836586185625019173,257528946850100063522169639,2535609505025620501427033482024,309513494981306429488538412,19473421015406978902928027141546824,60266454518806814855479390461737343897874989635350505084789589,93547211867119833187114797915323312732547341198240,309522350427345129734841250,93547390322082082268715068939795437389614011491267,231612009672812622057900102347551557721016823503809348535882083484938730316799]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2387473911950755540632093721215321519328286224986404717637746419752107446969167108957209227873792914861181512167561538360086175878325222864332107623212399886613356201446811059778341203742811236010861875895019942450356678797131656012753618623124009059178625697307208506305769308623530055935748868887910025242177796977168494471378423185871204427693616063426605610409042503941624466546321929895557168253367526761502474626571464750904819489021762830747148674447309380764956074232111914703730235396958563797312420403240762624674598639021781968796461767798039165760211315673353452478701707711970885856520459517898978609987133073160682102566281695679333967369384208266733081860497788259202477960943298543671610183153390401072190837139162759335335043717851454149828951458214319060104375245100904633072406924968958173974745977363621935040927603759081285055572834518772528198979456555533916370428396758514452169043723322557358468315437512285504943956654248086981602746800997154434788430302715801280791393755552614583228531406332534636892766349070989943313790344652044247668626201441254322500623047457237246656995396791652646609567137096594146768506861602460059853919728071611807042912190149219227471421748950760080476985045863864171168119314162750491535159594993787779733751139683052155910677497032088688994513274011058937632108522323458084407065474921167907694878280721085015551822097005371216693166242228761366048753985113768692221099792278550981139232239777957962188551516037597585131590247291514362793120395062115879918116128623151735576835830961966102484393099130621047432712338455048473219306901826165972302514045750685188600330358679663988270097641226104506457154297687061604293686203405365336001807548495445986531289546971589316435066070005466695816446788058651308267622095433644264982348715754744054948836207668074054873959768625300797423222867355804272523944117828808978385577713452652914906877901358803042664154736311850203098128772631466912301072492155718991387378790320315300060175206788251236512191770516698862862366798065588631060676035782480110047607108754551963049016211750433538884941191169006116171456667863809850169856605403739302704371116601834621959382713611203450698736701843833854279804096500191898893260842767444144580536445792399484874948131866219302596995205939641181596482024520183497712356065904036557289600826406803715062586120541868637866651825712350940604108547830034092129043055984713237443573843031239092307285669159841376507239103108295204449916284540120870327499971934727562694462935856034125568666997455737967333205568747705181866185275762435017644387571363115565773739723883235374660639118206571346929013125798449924534004308601873379515891905845499417549108904906217837332368510460710635783398341448903277251188823743777549778511319309889542660933575651825092379373364184560210321527423017144093952945157653060010584)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6277865082452846115475519597056031911546788984139941094410,295005499630151179220689990,696982703574227486886433140666165929944240,287750321236831144302322865,6277859095046013363765435833885337776244333576525548758202,6277859094680281120731464159714568301655455257530270622908,766340221607835532291023618281657803103992548217922752,309521760167618542553572546,95841199299,2337458098053444077306006512837,6277859094679968839517956541131424020041268354366960379078,461828554846766162560099528,18601070166536049604659561728075665039814698187,2693850619857224027070871643341,2060145020667439529546261636302,224886916450593578097124560,696982702600533162111968560114199327712469,23285474029140240649479316111664345,220051213172135061398168795,4090275999424091667344141690077,3070244840157428127488770417886,421299992196011218628905152853159544383465487616796864756014982369,307093872184388361979372771,2515751687741274713592860452068,227301668748550692083180773,29856974723799454220641849069544679,3644650234838854613822638236905,421299188113898071816920267774153213741791812114977095406682514666,10304583310648117730904779124876524,3109815400085126236027799643374,4558194811560862960,10304058361208794047365393947600113,45749042318667342390515,24015403058946036005546125238117621,3451282949029053004324210833605863130542868701740074045718171996071160,34683914569881133917433,3783299521305122741461758977275,85080896402679366139698865363563619580,19148912316906225125729595191338239,34805823222997214465552374582715649,284459821729836256161151891792464782596,421299188113954945787806262804269120662389287355537926055910319370,6277862089297492807341166680417007811007201524043334231308,2080014525801965701904715870424972638725395,3525783811222792113366019253527,28042221911050895467802,51428246223549516750706846900481322674091560941066840748008731,84415876667443809528177269028865484060,696982703330798934589404045295049543492893,421299188113898071816920267774152889619420074017083522710937675038,1176403601040479833300419573142632584326478930697659679,1164430979627465076594494986993020793829457531305600288,1200348843866509346712268745441856165320521729481778465,1221300931339285170947636771203676799987504220104697122,1185383067100240900829863012754841428496440021928518947,1176403601040479833300419573142632585623673972384474404,1224294086692538860124117917741079746314564528265897253,1188376222453494590006344159292244374823500330089719078,3451282949029053004324210833605860472979303154467969097402969257387303,421299188113898071816920267774153214177587814291238285022435878184,421299188113898071816920267774151591465970021732363317666040128809,318456518312537983417031632709040645941608028122263172641608813921647192122666,421299188113898071816920267774153214296444566649002453955095242027,3451282949029053004324210833605860471113192697358503528792081163232557,25560134976211349333137920859757172918126434597390117083360847483467571874353721681198,2638438572861064106180757307314685075473446464165647315725652111286119062556517679,3451282949029053004324210833605860471113024320587166080682170968745264,20771693301651321867416844185052465,421299188113898071816920267774151591465949467927358473131255964979,20284598508946780599894638330553652,165508845783010271029999256279255360822,56377825827973983315255,189998847563715846924379986623208729878653583129604714402523102562237888240844523562018129,295006385145924310243321170,290168910709783553533027668,51428123579002703880686953663540374003675650944498966974702933,24015492194255641885658020816921964,2416692307115412004493358572909,11419359170177009295876160793718464076296693102,295005647258153567938291055,218841106670827722264290673,766340221518550883730219304332496182609823613414122867,3367337155829698736953710191989,28272909918446002211423935148899230765406612477358191968251874568485086582,24015492194255642137883793501070713,5709682301696517112872505862614483629014394236,2515719046891646965199987910013,1709784646780773366659653855012436197451134,162181069700058930071718311685028390271,3451282949029053004324210833605877089303063632929450941430980136871297,85080896402660023916952910240332817794,85080896283817785163665322033730823555,664292329748109851069134687919590429304196,5709682289068607466861098061079554309782971786,642511599809138600658772494793726065517963,31732093114755835897228,411052931922660649335399821,664292329748109851069134687923989281121678,302264220284781517737895311,150907894869629232363822154123395178905048761050516,3070215825937757376390993782166,274490611761449387114373338842778412442,307601009946539590096071852864476154520466959322050144998512950232609986913693,274490611761449387114373297056504292768,11419337375489121693522115739737089912310015393,257528946742000473761555874,3763492480381300654490329720227,233350430349677102063461797,5709671416650001301324408101162603046240822696,290176585582277488735954345,696973397598874853084086703286658026481068,29856974723800044570495393638950317,1065608983126449843043044246157962888101693704470963634,2201207643900958152261353267921879535820939636235385155133487449466877313254893001,20447085566742779805429023159231946,222469064811362123680359883,6277847120231232594389005753144787787011615036797889422801,281712776445183809670620626,3763492480381408787072150283732,22716853391917377047885653850891733,22717170333583424789534391629161942,680645826161727560357973508662190842193369,83085918386070918423489461105858225629,3644649027684030510063299110366,28272909918446002211423935148899208979357895234250063647504631236848199135,18499667235662476670417514005669344,8296661307512696036942025531428306535106520545,85080734143402544896157597950016792034,3525793483219698919139366249956,10385851600766894692003453246678502,252571818856393613757007678943158773224,2307781390870665064049204209129,301049243086313020036261354,28558900523671824005078462306887147,275661800676214423111214572,85080734143368687593267697174912050670,85080734143368687593267697176254227951,30992789678531565876379096182629872,4107749086650344946,766338758901653039751036463310465580609357558826870259,270831410996936424983111156,309521760167611957566514677,30830500685095894815801069962929655,307100217017585012958995960,307100217558025772926379514,20446778557613037031151645507855869,25151356648452781277227803432658430,1109328481019013842397889111551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1463745191563970499595416172599333893973336742693698550406072601028668052855686831889436548408296356979865415734081767957659087444850517555985984469679428978630833494034062609765271144516611198684456316993771765991080297234250534958289537602271349074795357082552528134948973710311993441919237357000413873276663879746040898668023677066559269389359602075417086588832180256252231243733715952234549304696527547912612523395238807080675570161783714183663579090878815012730135278855703504581936383223228348524857523495307168277511899509404700281158350871583151349429689100747648669280017084857760425547423541424816418442605198673838985713559213558064827050807902821455929839137167684920848073903334534989434970257234396214610417589842787524446748511784594394030742329142462187986136008982750224915442548402293467287081067356728490969224718427356283334353836000408589291200835666297124013408772306384280136523789793583126028040291388797935026013288135330704400043985871063719621415202894437954246962262707887363735050549573681063726168927150239030226477366977908129578666996735693045722881589566485135709044850080769429036688060640901161180908389468656725851863278366587325414933139058236044142790667497942096036391739812038892669247999289460754020342566034120383034034553549875950494512256837637226998933880535632929012738918533524725686577340770755151945848572108500916952873968946526588069827615304658412830443497135991716590294003531582636259344038662595404971514220575023984259143422855265637062482478906286984137084945341115147564984850316025016793010836411752676576977940499377222877507308830950282661039085415255707211787741200913090893401388708326931678336686269635906415889837918191611131331539910087347477921339738455775332329245992667500293611851079310022862548930021816150471203993846681774715034954433312056222890122459061550405679034504326028938251468032857274697074778201892617311421653312677222018597518394593110796937701690916932625666690248956444022539584808455298820125523623741178286861176385493013648357654002489094647266967971304918167641237849021228930374546688648164562115583528568453451882560013750858932278763982926043578695169495003412280380916775938825622943385168347873517922791827487769053747011204947582707274878944779014815523175144920067437847605053817350461827707402756090477064738058451425805343101166901768274141154642454729441112992752781119899114918003852190889169286286650020454705794803034739798755767049304722163542035586287305821854043266646805737647069521202127915143689365911214968287087950943143770604213265734418660948180944672477286970762000584625861988667066320592147276915792409246185153922747842725843499876275044674865357011811061432955540598684810631003115097869799940528448906409481184117844023677677154965813343028338494501636387722478328184343406761765940010274719974780164384194664884776131227561879927304599187379296026083487409003652857062701710913338894160975439334092871665584982821785962331521312618415794365754373982623930215275598202837271711710032477018892546638272016179797491108755804007224862129796314351478432361408385047278440165720374990413080103229566892950568101263790388799047032402234509363212475461640839701458913103309743560167888096190038773968119623448308248548055490255159062597664083972262877396579444209122881798217859564247436705064655657674420461258561733891814611519303846696164712807099085039324399339020891357020992737036)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [16530282385046878004737,85080896432356078045114555475004663301,11419359170176035552048299542160312823568082438,11419359170177414944068233827126943021322413575,11419359170176441388407258546946593553260684808,11419359170176928166237746187036768287291549193,309522645665370691153438220,37339525052583531095565,31436620998791220078094,28485033816619727234575,499298908349729660140627472,295006385127909912807777809,309521760167592156693440018,1257818414802435851724675294739,2535602254864903716616667276820,766340952447857178535712756954677566349086287225628181,15416433952269241792575318232868374,10385831759876785952599403114964503,421299188113898071816920267774150942369421029188206653625398863384,34724099332255402363421858569463321,20203696703488673520364641367893530,33507134947786305012361049418704411,83085918455395565346629861907813148189,253908023169185266345754480522927449630,85080896313541645765621162123046725151,37548951409489696056649396101620624321807012181098104648956549030410921504,23193218696742657095261228835840909409015285343159930211869656657233931074328829568545,11419359170176035433192757439029966736775587363,26861305925578472138277,6277859094679522791928269106679223438252254515070734640679,871576285513700948363704837675,1257898212762012445133373875757,2466237717670549623838492698163,139215881770963398690426839261152791348594230011445,295005499630151183516182070,1301324851839812090456060963316238021830199,2535592580064181927614629717560,2069085621009909281962577903452367049598524,37488107697127642146368,37488107906035926083137,3525783811222792113367361431109,309522645611318701143828039,25231872200905842596323598260545099,18499419642818473251706704196445773,307094019668240366435083856,270824178756111695747982930,83313711746571508801463566512093926090048766092887,3451282949029053004324210833605867784139096546396336472770190132848216,29856974740725743986942751649834585,2941451927078907481282826217053,309522350535431527503636063,20446778557613037031140643949127265,189998847563715846924379986623208729878653217531166148295636227336059921053381771678393955,11419337378812272535281937053926926516685579886,2495988170213444513270998115956,159522613688678429739258135161049982582,93547211850786281603368603990338886181624730297975,307100955878227854523049593,220049884916461150569637501,290166991869980946915370623,276871759909884330202277504,766340586893992893533681704139288826213763182125590146,25385530366486105663108,307104351340303661748004485,3525793483662492838916586088071,680645826161727560357973454610199220725384,24339961226686310358480019850045067,166173459780896683451999504693614683788,70455412472758985807693058785398695565,295006385127916516320355982,224887063934445564301452945,1802643820646927767148326332052,220049294404478009749677717,309521760131525973862295191,295005499630151179220657823,85080734143396498348309954738367800993,766338759793895211803981680194183639978020639883863716,309522645665350890280363685,379621155166037741365798566,270822407454413240618854055,290175256371651340632729257,270826834672990930912224938,3070244840157410102094338926251,307098446670588099741787821,252573928227026243896456886648697661103,27451854001304628012721,307090182313070274271422130,93547211779986943734642054585472216258733239215796,5149771113618835515425079985055082340222769998996637472263094562367161,696981374102783342633197723359360650716858,24340010752750362258767647353644732,6277865080991121361781670680567331412575001879304181327549,24795018356953785476799,15254075620891415865506705872922305,270826244305052601908143810,1306835834923478885633980412352539357750980,10304702155318891306556471733888709,34805684582175295042088001696081606,257528946796050266359768775,3451282949029053004324210833605852495745257606780816884429587969353417,229723357652880235920860874,18580598796416799817525604701218511,24340010752750362510993420037793491,188614861694848129923720917,256321348637542010306766550,220050180064366329922528983,1257898212318335824243342091992,305894243776030252389770972,22342589623462485559427562076580719732654728388405102319768111170525508725597559531232,696982703330749425451641064552421783807722,3783299521305122776650426033902,5442013464301227563433993512403014267075602167,5442013464301227563431575513117774825011848952,84415146381855834886761147115072169727,2495963991697106281467430708992,664272391165903886100738620193052010522371,766338758901653039751036463306838212638526130017019652,93547211872564351057869621582210333889266356266757,93547345720602986160560688440387281839958215403272,170161711725259698947329501152002221836,252572792570564106801779753887656191757,309522350535479910310225678,6277859094679522655811999106005580121590732100670987249429,6277859094680414919758137067070217281220342719797299848984,37339579102378276300570,3451291182378363322392876713182166504190036555689463804408106372245279,25476925075622780022012931720259361,2139382854588404916955612620578,252573928345834637301749856926650246947,37488324114027913455397,309522350373271147880818471,4090301392622498481245430327081,2535609513881066520301169190699,766340221563206829940380081563350277705153102710974255,680641837828633767606524978623533341255472,2327189436991158172882198499611331979654462233434345235370437615752547626693830452,37191987073785223620408,25152703707364657795374641096369979,51428123549059823487464185117216811300637453683381181944309566,19797543379890193064615737263204160,11419337386787640509991432291349768878367647554,24339961226686310160317237124540228,11419359170176035433202429731192757484805629769,24340010744287881575528233358894923,29856974723799011120373950611498828,3763492480381246631096749008717,379619974628471217819821902,19472905956179158684737846124128082,85080734143383199721626390246577940308,2476164204180808097878546818901,3525789855851890149130914539351,29856974723799896996555999982036825,29856974723799454148540266781779803,275658405808684140006942556,23285474029140240721545706242746208,28558900509164714061609924083754850,22717170333585490824870647099402084,295006385127909914686826341,36454045257665012639590,1822467786679834455706182002539,2535602259293077156387230492524,766340952358654207048701491369167666496919871436040046,36749283285416058595184,37634745028551598253938,3451282949029420836179093488049203155173744647741014027358430247135093,4288337944261762636881930430326,3109856503562993133414639052664,274495966981184685871136544758338824057,85080896402675740247755807804422825851,51428221709610096829220139527669833600397118759357712279414654,25074764187238505591470059479665922212362344774991507312166457513257715674547542075266,2416692306525116194132773873539,20771653671854029188350882309875590,4103816290599479792122311665905450514641463178,20771693327045109849357416224139148,3080108465919231488579311445901,23204007592447390921342438517286799,309521760167556972321351569,305894686605967810842371988,8296813774617327734330791059148331900289918873,2535607095586705448666953328538,25232436770474742363320628578232219,49016343267890403149484111927998981001602921782205429723113376,2535534550886862547481059174305,93547211807230138475120254234024083036326938748836,3783299521305122770040470874021,421299389594283534720021059331602135359755114078767076180419749798,6277847114750601563294459237369862024867416576863782709163,766338759124829279101657503158268833880057814350964656,11419359170176035433198802215846123056250431409,2466271567593102496904482957234,51428221703620862361152872922251910692953641216333935076059062,11419337378812272535281937053926926516685580216,4192877697313369798442044583406053809145456573,85080896432393559910628975008767977408,27585225986601521151314490605479873,6277865081356719898375685261139919219952868518023278831554,2535592580064145890015074363331,81851764007197094404265167921554898859699792029642,2535609512110053032422932195275,6277859094679522655808011016270982380284351224891827431383,6277865082452846115475519596996608371661769462705700415449,46406870004512274889861704378807484451432675551208,500954137036049502311660617508715479312363,170161873905299900361876238717496862701,3451287890565166506965757027020500540504297052049962878260838210119674,85376209861850650611621775517598659369166854889233056977856511]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3277834650026827070218501501818351611454353977332546145408423128762006285019069489610364541822962000787865428362760948858355841011807099202002280794225060537860322407504249837689163476977159682764601376808782384607755041295683806900049351334138406342949932538894523543199196010637990179670337732878311816410026350565076513839939579635733552131021481299890469507466232626552206236534051285399079062409171683821966276786264558181809523314146015149281777694940130308023736723493021055540840249792759332325122961927106117820167983634523980689250456901710759221881912596168524339040480479063280227939797165664933991839998630616761514801185262074758817645485454810378154736284929926607894918814147028756068019926168416122282664167115168349239272964341793115228913333999278250224798435493926640547414146325553844666293292262446797249841103596778932594931758342560680173726719411244334606809611528911334342247890582315181475763277530207336443193453468981084123476955907896939912524730878674611034047445593992077349859708779201167133247463503150063405779779304363619831350412787926902884271930623076520505612724537107172805420819934108568204900241974974317951769308686396282857704481910749686683171036623096561186907756442246397140377132185088462665322971961168388872513940050048124644847013356975009797202047805363929913225545549946345474848791407289313732150017245641425281051040276088473482782384836900442792612594970082830197710680371623969051884510987699765399441832792022732999189938688657299995117856350917304804148689764735796916577141063636532409216518369458063933323911668222702932367970468203062250698387341725270196711303689549263300027638402235167537987905855470997057821501023268643135586839120239029766049393566758183956163627468038755239072999267140437285868009439615014853891781683970075427654992068660035940951085443808209381505963312206011165613776813710579733752591773357172426173543324233772455682542671827242177053016195933447152828377473199919814300724467895969142256664374590401350257114973123782721818331303600852324821921090535944027444655709421642359406168607424318755454253015139046597367903811836993542620965009442676102692376491248006251083797271403664793886505994090132534614509147675136183607701689447469393870805176054207290031732869666912104860971623261727306344061595913898185576748598205538861584777777135544410632714425951184271387325742263822135509500823147550137220720836853478697362121965187044519423432650391022505597722972587503866830192161753345312364901424497603922738739002818159042079956466543524867580021276422007891217524726898244644613157747682204925170737112080777771883713974653295970188383626113157300164758114684603209828054080482602296799210642065681855850649965153256001759755986129222823496235812923634069952604349631954602521878513412729696540894700786708805913156610817096473719863722600069020918988211958610494935195947721963356325513726872236501480829987309609020718773656594292653127903634040938056359670074030892816763599719629275764574666439858292090653382606328662051368774325831792787185324981442231159355146758652214986592710604660900597298202391871417377661387831818982107975950918196326311888075131186431111717161905208474349479882126604886574685098992064399316875728950724494831031468993571595852146686150427519729059947439155173245152158668158617085579099954319601022178161538993187168984513379026951110755441622869773011750664816071440081750870430614125247205127474440015380820696609544190615451093627483274444419342271156341482852561056830612118437562182692403016602352306690601395377452566789006359494475021812520592327529108665812009031112451331037579618762767782820059747283766865314236)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766340952269423994358114067034753807350178256141887555,170161873984532898579419034827739539556,2535592580064145890014269057125,11419337375486687418088860853436187272994498711,696982703330798934589404045295049274861722,721432292834881062713362343701436180847639814088566947,2535534550886862547480253868337,11419342836624208407051328820045483436503804214,93547211779986943328983948111349246201965781068160,51428148143828688033757585841115533068289499638377996096416129,93547434923572479329961352011822458851813095778746,10385851581424081560102206551402955,642517583201160738647703952827387229186510,696982703006072392492839293779185393871318,231612230528700655869613269864542277305711069334442051024167299439358376847871]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 577069504881567872559104721011888604895518995257105647538326192421462026702366239354670057287989491241276808343412645949912738516961160734876739154976572521636093884321243130887540574463912326342985682761266273567663164508643879454756975255792522911438987303876286280701160108785700143102026168982611610167938885252943272342043643572317534551826115193106168842190897720890076613633862887339143093147949961990796569722195607778721533109765875266448236945282289826167713544111310487510126290788280019166095655154270857595103920150688508042404898199508776369920589271738190305995685017204557066455565170949793632634501178442772365620717789008405194716001030195175424214049708442308871673384077042708999866110456799693552410018424301588059903147442691757238527369000639944620477506023300744249985246276255530749157102304613931690383655782456209863722424122166708091668137349218971733170594820118038987441328854097252568007911169288638782525842768794110805031605428539608622881489261296801886749662654243548634914755777981484952201079913419683701232010651852225407382312831962587465516150063898752576864563579088523133720498645099281699325637560698784811454003615583392754935790603753045508176984081287978619855883158254394475431131504345813141468417928983293449536124660847241358923295598280916601240550514616257585426112600487092456551025263616464634785526454162809656850478728470620642278045248261538889262650983557095261573366999489248016822322964877740770354934147589050764646437953012148760281275255159322011403942987839826351233624199331586707158034572681119700288257202776514635879181885602089238370694027840825375792088377276979866038010865173312419199721228180267465415316991568874609907149646050647826386205601867448637907918504138388864383387909863140733219540934799129870744876140018156246751228170798461792940015205123975880039418378063564449199598612425441202711134689277978345562642833150507607434707742399981192080917872141759273491737287987053916215620580167592341009505417836878932396855971894649287059979863277986673455728672336499854648899330410904983118772207665121486576161646692365759265045150812660235911304509359954685036440187421456572441705415969731319874222227271352576029230878550850983767206279545929740353669673093218328785420699457314737982725246880608790187822005494284160843405937988553882272106360235365057477336127155761055197409564117524170771373326812160706107312005892666566806362985380856354481002604540097542855087052256405206607266196346692494038674649162981394506393065276061401095456327664273907410629761564885391288442017135730492051511885192564793250036173272879566189588916895093200640096861721599371937733888658391484172107134818333707495945162039989066428829818217514956031304766361813916555770852399266196275743561977904757855145303565)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [295006385127916516319832590,11419370059212832004521608009240625854559496762,20771713134087215127868405453892155,421300393955117050415570739691085389359783771232361395310112746045,309522645665315703492356794,841119041915585545375309836373771760118137733339818688,696981373615817339209939120385329359104733,7672305778163103107055169209068881611227540190,1328605934365323982373191078195104175008483,1393962081968589772715925397147972076448615,1267801728500530170732697529193,2535609505025620501427032959850,22717259503954093588206726867987307,309522645665328900048005998,3070159005391055660314035694447,295012731564574960190139249,309522645737366702875650930,85080734143383199721572292067951684467,379621450331966111025310583,766340952269402226259167776976093361136092252587633529,680636520592132038016979820284234238831483,23204007592448571530990749651610492,190089907822038057467945038040731003775,64472426158248702742460201314458151818,528174730681709599561269216942865997507472,22716853419723113620875498804751249,85080734083981415483359071761817643922,281709381649680333206662035,766340221518567220607145135357582115795563017551391637,11419359170176441388407258546946582555456318361,93547211779986943328983943274760524003723108920218,93547390322082082268764587752211313954023384951708,2535602251470738844640778955677,25232575411297546599930603275496354,3451289536069723828171799181989680438587207026938129647839785236278191,766340952447857178537741027630439379519066126627875764,11419359170176035433198802215846107660403256255,93547390322082082268715068939795437598532226493392,1257898209957080516414092323795,104508786406514440682206498047481896769913505426391,93547211779986943328983943274170210185553568312316,1393962748286765647114571654210626789026815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 28961290632965898658383635704765402942107041072566805578484278431940971145793197180106750417283640536467953381968162631740134470542757227901951264165266212971010655610610354260427483219635165561263135165659350221774809351629714999498200654426657364793222197517432575538804709785836575105918161229588152142014242504498660241395234052896828042611643160877983774356540109479349737052958447223473649527337076271680266177760097473044296996667326594981420121731880067721008852564704746615293838559266061325184058496358152482269264731795942330723326419053018426942189046942866090255302966077229051369559760207960026720433321828253936568364053005547976658307156362511392986652432560625968888569776021481220689672158358134292209863157871013524947160272937994176291640929950608579421219123554726556203950032163857964165005922028575303533937998741187004761817230963841744373107135508297359610286753624362490259549758018293317339631262801714867335612638240138309880740284642279945589903695229605085374148659126887068754453126598017851575672680616986215988584220189816919327129197618614848340896620089348406674733030520025286390342603246065089566030797115249883130481920778060072844340219399279350506122133785595421278971848312139201726091436990773352132916030149875723970009337962066230051754292049378375195501162395609532076031501057540406244020759257088016711489188388271658324677981521953869383902214961418186557577221438599574484574443685042556285419380738029335839592159840383892032957462055200450056019784756479283463291836688201718246345646206477770840174701317075993532628091872270861687272131566250537571295936797524069962646116172598341068713861205076582941073088606919698369191602772825974156176001046247470887199207564163689540786685093562030327920197588667065743284960489931275652299364350744738794377775620004574595700102174922746276429002032236846811390024348056426223647796063196092122858584547199907675032416120353174725103964441571027447443776288873626134124315914769539879523430197845337984080973365015918686323028793550425872696656528972704680395990187771297242460487962218589023536876364126157624965152426143161287081439167953841908191160370352855262050211657105122734943934137620046362589165788481911313903371975120428923323822223084605891033073531135588288927609961476065670208248770238600574142488513531246042132642181957287680645970679033454344616438701897543471367465282728502976945197885191046418301268260841205586063135986650007473959023676316835919430937817418263789804254039696857278367055560519311519402736016394441686671905832959550504810694058665856544200707888098929192512332142477022179102508681635599129058012497133650919408711193835117298032230835567409681860583688666095458056266576413984692485985776958938647930839236635456512419027300281167074513940545286736163602592382171177467383091678593519124610175963155119775609490191650023237274638133018765698380725856413416)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [301050128728224325094222866,696981374102783361977044017006524458642520,51428270746474249407504509341626524263915573944248441253080347,277154422952923298767151708064971566529,459410260233473144847773122,93547211779986943978030969828849359342144419409347,2535602254864993797405307186628,170161386959056368739736978157757246917,2179007818539222975034119990727,1238035553132983893490362002891,93547211779986943328983943274760524003723111280080,3486193911581033170746695658962,2990958649203804257904779111892,2535534550739234553894877834710,170160737614932667260011315684309708252,309522350535433721157955038,305894244748919932557602273,93547390322082082268715068939795437598547261238763,3783451845958322087553799007724,11419359170177009295876160793718453078492327405,93547390322082082268715068939795437501778427555311,1916640452210460521723889052336133914799606,766340221518589003995540058558907263385666891836534263,3793235677745513936327232925177,23204334450932379989894637319302650,190097777941736474731517006786389814780,26859882634158688480765,26861197733632687779327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 52243717102952960344291920421161377378828432185869764318992826723950084827679236132886570817903960124559797487218528056376669229030123150997943369463083084316442801173329162606749475705442285199319345191714056978032292232522256775614952081079092420010130662987720052028800605368853317835620001870228923975492455404574326343384721209066602692135176109438670633969072779267618734181453285698682378958047655835814477167784725140920077105578037142041740862596819963797614411937592826759547583728306719555225255273626567782419905517783810269893950631100253327803805487660493477593490256258948464299441820208508045581657396892856531237112928682882396214686534942757316326620044821804686248475012540399701968182957640766922980182739045993085919084126747729799043619125873753886420831440424198089067235910595722793306420133051505416410124191013984320611895629194128182314494127342924606492558401479871910089666628847337383391465870553053779263728707061352878187637637826880203624741099856176296287598680696233711298000821997669669651218731975214305261194994198646550653280923290824770514141214212401789798085233519485791980166913208891791735057420905087747203200366428212658942700615086434272228808835841657938364351149262622393623679889032939667053753310298406901962882386123492729288194368100130345288903751801522772774175851456977455162431931624915212205157021539786057271205420479969515904214776857597599990009712180494553081741191321475579509570489481486502870263266456227299346644353527773999130512607214660127933432659332047975283318945061421526465259052817867959675845295625190086661875860311772225732161630845666848742847492255503538820376043747559520311772583871372577552423675711735113611191797001295766706733283051620476755815300605486292892713712793420066390481751614684888437908481491591293553097274075344132227183307944145200773273113366554643084603636242145414638769051860912968298901020390529103978694774793135262811825954045919520939189663014777994784313810023188304923206715321418795887508191082292141534322437380248477186064190273268584965195161676274525378505594830175331730556409479483212306569536776177618989028338791001127525956577325310180696878536811031297705970610189797384348872526455446786625721421832225172690684646498484477933117383813223620428841922469273002123911007781068596201261639855988251696168678013427534076743236446624124478773876550901699339667797437415489714018485765142821758777787051088366968790967424576443869304715758280971159240879493522458512884885787145111967578139282823734748640191725478331336486421338296285091080874060851595215473734844588304690202814818988815501379234772227231124406767818801188992953539969008419704662288963475332287261132806169724326737991784212644860473925488874320795998833470680291745712944690921437591171690269199792940081913601207336769064973028888623897141194092783585123708555401503268623420196863896301)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547211807230136609089050678499541431164703583854,2535609513438434796097339109047,766338759481695668062728681839502572895739118472375993,93547390322082082268774497317302503239928033259272,1393962081968589772715925325068366599598013,11419337386787640509997477068256003786113789927,6277847119135106366393487020483587948115156440601530347519]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 777396261435075980200788000543647162429799459157404655945014675528352801977227310282811526693122511314051197766915426118827232067666301325576270106585698819274702590581208016836080491820243505382980731071471775896149560664022610276652707652740555544518382133440050429318550258949246764588999740550708507099485965651048561649049214657815046696867732072847311063188637672273196406945118788973061621550398260591605641711703653918703497238171947475445147790402123250088040614191863368799419445781360209865085025578266388541693448662765232018173115795686031897146191631013562920290969215059619256028860468291333678174570971262688088863564260981430628201727286597892897173384137950686774062857482549386724991181260605570015495119103111165354174919659650047701775205006374171364652315346944023677112341807814994485826926474291361780900873066076363649331424717419973467172838176136732162148135978394751714403510958300880898810412105329554131460012433322139044149522849807557833084941232631510972707987999751018079984371485643572645394137623058009668870629102623464894035173291057742851377405268019268583799514962102006898957074866615775506002093573917209390632806497774208533899167780939800966394878996528958803314269005138678722059898961715635648497972542567728835179841835330417710640738980803617663356068445232796488475693570143846692701383608134216123088145850061850102508170196173646814866004830502441244271634469993448465910075381482329112785359112847851174380004929845412714734683816846984831355142944107026539702968783807892422591073157888454124242195846675216529591488291221473011400464609254488417696340133029685439811183884298201444518979826357257733889313528756960534984345756890766232171465937895096325451020737820504098028935025501796560405199457659779545634885937981285538487450550900721534268363163792751961467499686354833978121316566501744581757110295210036582184021946096220098984130030697999349212560088779744856774178782803156642088553475304403353112959872101560146873832406037212433859920655569809107310310882739406902577677702327764101549801009632035748103349632816401218764892144930791664012378076769245413105084859333173501922895134809068013832928831020924915259247102026792710610711094974793655969148865302352533847939240062614233676259195531741357752160525769806064592787731859386466439656757371793206235633533041393910048218920531357557342312228495864629757577108648439517348541222848347156264948666598580171389565808529432428376417736433299258215160530870452401931718990049035304656761775521255577303119428764841373720684531945701175681189754748897631245682050319507328506823422340357771423469476663725813189398120721916163207801454188508009287412405326141409113088821189825011832005677626512715462733930583015907834336073600108976763909609870321524502518191745319114313453373147132665112359890629069734)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93547211850789605160145800287975518909608897163284,290177175950145438522716181,11419337378812272535281937053926941911187599382,11419337375486687487420758084308905517798273047,1393962081968589781178553870532552561143832,11419337375486687418088860263086333719834144793,6277847117308229319729858372728991580397535418262935187482,6277847116942853910398462358011114152795568230580069216283,37192960029470448070684,6277847117308229319729858372728991580102315455489544433693,275659882268902548737273886,34535655960183509004319,93547211850786279574909751670409677519641426407456,11419337375486687418088860263086344721661308961,93547211779986943328983954156421246294466286202914,93547211872572993960905360572127895294212876677155,11419337386787640509991432291511920456524771364,11419337375486687418088861591305950225671532581,11419337375486687418088861591432073008960122918,93547211850786279574909751669524233804103367929895,93547211850786279574909751669081457887741084053544,93547211872572993555069001613123109013483184074793,93547211872572994447683191059767985468946907541546,93547211850793593249969513994599016611519430799403,11419359170176035433201220067485336918748966956,11419359170176035552048299542160301825763717165,93547390322082082268784400837616786273328445141038,11419337375486687487414713307402670611124072495,93547390322082082268784394792839880038421770940464,11419337375486687487414713307402670611124072497,11419359170176035433201220067485336918748966962,11419337375486687487420758084308905517798273075,93547211779986943328983943274170210167971047157812,93547211779986943734642054586062566134278507606069,93547211779986943734642054585472216269729157230646,11419359170177414944068233827126932023518048311,93547211779994919589394594567906827245483764101176,93547211779986943328983943274169993995188933374009,11419359170176928166237746187036757289487183930,51428123549059823219838899874774522658620614504038515955871803,93547211779986943491253139341209305198406430765116,766338759437039711881005097501354873311260441593655357,1221300931339285170947636771203676799915437829973618750,1173410445687226144123938426605229637927352232405381183,1164430979627465076594494986993020795054586182861336640,143603955205136698400930123674637766641415885041729,142142453567805795482726438841921483621759952498754,146526958479798504237337493340070332680727750127683,149449961754460310073744863005502898720039615213636,145065456842467601319133808507354049661071817584709,766338758901653041080345717492859215333909649075613766,35421856179289668890695,37192905966481294405704,51428123549059823219838899874774562277537574986723423464599625,93547479525062876391227443334141681543651897258058,421299188113898071816920267774153214177587809716445778934944411723,766340952269315083397178604708532918008592296136028236,51428123549059823219838899874774562292046455889770807367577677,6277847116942853910397133048836172011375845878360213696590,166172485720110228386743445378624303183,6277859094679522655813328415131003453546363398396522672208,35422018535405177450577,162184314905402554967624289635704156242,766338759660047163866554767353185110634800020956000339,766338759124829279101657522966519716611496125668929620,11419359170176035433192757438939872738424533077,93547211779986943328983952947052524660489459216470,93547390322082082268734877191268464838421190684759,421299188408259950378956848603409719887723777561223154736504909912,766340586893905750671043395676013436913721223654289497,93547211779986943328983943275203245861471201407066,51428123584989014587226999789395889123096295863405176270762075,6277859094679522791928269106679223438252254504072930275420,766338758901653042409573713268103238958917692171890781,51428123549059823219838899874774562224339820814816539966582878,421299188113898071816920267774153214177596277067880132533956554847,766338759615445673468844424522329612652276142872866912,2831203454192218883698880473125111011842686199116202418441120197416251351846793313,6277847120231232594389005753144781741792113064683632996450,93547211779986943328983943275055671933097355915364,93547211779986943328983943275203245861468516921445,766338759793851635057495087574176657929098400655356006,766338759660047163866554777256705424917842220148994151,23193218696742657095261228835840909409015285343159930211869656657233877081711642062952,421299188506309722113980480099366175659964125685588196360292020329,421299188113898071816920267774153701163426082292081203569604636778,421299188113898071816920267774153214058722596354476594592724988011,252572792570507286845427869371210313836,15253956775020424180203468629651565,421299188113898071816920267774151915984528516452736436087596134510,421299188113898071816920267774153782243542058886271542086204862575,229723357652880225985802352,766340221563206829940380081563350277705153098412372081,6958529483315170237498353892360519950415835250,304684285785520993182593139,51428123608940104802479263040479370868066116702968433339674742,93547390322082082268774497317302503231129252180087,93547211807230136609029628345769382033489384583340,170161386959056368739736978157759607157,766340586893905750671449053787323262982105709336244663,3109777922941762106782305300932,766340586893905750671611313064152476345497287346532808,3119760032732722245079463244233,2535592580064145890019101389261,766340586893905750671043395676012403878054090572739032,417996929550207463905207574321803430980620636331861508681173545444,1882544193497670656402889419104593504508966188175847291032340954039202163148632563,8544983083797515260921108042333377337247937094047467039685482879271519131006669670433668173804031]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 32864590064146048804633688326505539786157291272048470501678067260091202145254397423470449967919344667903456796706631450684233419247594673915219040688429901155477085229687216597121006972291764322228340388918694723220101426811195642025017778766256969741241704363625451455631410527526548077665842220041063506290251873409941087271540120883621111580342258637717248272382036380697449805748589118569285159212053104222453459304033457035410261220190918303034132374895800700091531914424070023539853826996474401650945400566879132854941876641657119970137223197061527291764176992593055868434542057105838078332507348790527564873790600244284918229097022683530944762735021682659565803186680331839219514217507232871575303189667587558598705777961143546635717495643696900634083452910603984851924725536945478561225261560808779084099957103311044000726871419745403426289594571540648280413012892495312132437741913057133872859264817655222815246485378400959082204618496893306079014276962725183027315194236119235877934789493694943134279826416713342404550736810256221341944030013503795722335389612019845544511320578600920925057037331653586838731953925138981079939376189272070599614598088361289998701104802086928148314191451440386582800134436632684514542348353398744225777054501864334002735259881486152275159817895239422421329169611694262111036143968053851897517434814625091510620355556376265901421598409183344127002918211175570415127593714198409385470751312849147037583889061024046280481442227933216487092172490901476271289516338530392946883092723637251085973599886688497013696229276152758568677703452083098083196236640015316478772761254037877978661421408862754764131676603668067683704751130048932019104777877854263831871637927670927392025725354570621915629772295010736738285135046736582548651494840378574270109555952200066302445640273116948564530588610836665994453599279802626822330209081292896804077358706319627550209877150122540872404537738075615051006204677046448091899759978288564057671746539470299069747411829166403093844911702284943562607874610539168399735868109683024476955343038425780907174709632767992572963477180234036116031921641474308913062607243644565526132572326083149455738544614225846063410345979071637247081985498485823847242306217211695780459668084843128088841429373253210376520824395520624895652005977860876709003806316288244819549202157549921301601958399502955295822450219057800717506148101010623347246099129850546864863787755525997568915839733513944764445598555294464991666623638287781822835784700100299732466332501876970594416242232024911935434839320675027543207094328468868232959636596715789707111186170295759702001935561288582897953012679567101771983561424128892088663330656317711300575117005607553755047538603690993820204224155683971488126312225357808841555682206829111799821247487121364424723969090291212807700536702326030599043294614512114670070310969764979618198704505012163890823869380611952286423131637333920896030573033490095756707142366340725029882423626544472480736885566602394835648552538815262881974481941798054885500697542247978288036870678794367338993217964368096937221306049199562744658925636088996280591733947348822139353660678701704061566404116871628445183605569849520533211617591372060343576834998018520682052479876825412845300)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93547434923572479329961352011231982886466931307084,766340586894014661632384526014647943115074521127662167,11419364614693906168208172852933591660945683034,6277847112922341701640490707369936847976041061491778138715,51428123549059823219838899874774562277537278974087531895861852,51428123549059823219838899874774562277537279514545879217943133,143238579795803972671379202466458696036053739123295,142142453567805795482726438841921483771311789716064,149084586345127584344193941797323828123474636190305,144700081433134875589582887299174979064506838561378,143603955205136698400930123674637766799764889154147,421299188113898071816920267774152889767981340769722937893809009252,6277847112922341701640490707369941684269687387961220543077,51428123549059823219838899874774364185367229741413599186924134,51428123549059823219838899874774562277532704289672231628747367,4745371912606626501933211575583229153478265227709161827588212696035945,6277847112922341701640490707369941686040827134981251019370,51428123549059823219838899874774225515529024773978277042860651,3120133664088299479142812604950826772232230775179912522758067340595961555600323180,322075021101204114524018225990562143002129695332720619595416481453378554180205,51428123549059823219838899874774522675546756642405212424909423,421299188113898071816920267774152889312366208411119242651327836784,51428123549059823219838899874774562277538608004391554152837745,559522977612759114155909360969373946216806950883539090278206550643,51428123549059823219838899874774621724051035436045067183665780,51428123549059823219838899874774562240056003881618729628775029,332930529467202507844978005835126634428720599240140651461006867446385453052535,51428123549059823219838899874774403804284780519917661494325880,51428123549059823219838899874774631621526130235140569102332537,34677824929224821521076537662913381750203106285688566497900022852971803259,3060884300200012889583747495076406520063762779281969246978891084625552518580843132,51428123549059823219838899874774364164813424736569064402760317,35421009621313155248767,24015492190628864552934718363153024,309522645737382096039228034,696982702843813119293798148591810379395715,85080896363045947382709650666074059398,11419364614693906168208172852933591653694583431,3109777922941762106782305399432,4090275999424091673941211460233,162184314865784846490311425783475122829,208713946784002256839533280177427559055,3109834742898240070094595469969,10385851581423638838244436716860059,10304583307029900516083010196451997,245252951073917751644234977377365832400,10385851581424081560124197320831725,11419359170176035433192757438939872740840452923,99028155266544159395717736276791134691461779698497,85080896402679372780652826090961941353,11419337375488228990158672091487059390136726444,290177175950145443086119853,766340221518605328908764395209821109183621118314296238,2075225850810758131640508036232427090336813399339901822766263108496690311250228143,83085188219282875150287780710198850480,301050276248127121098683314,642511599809138600658772494806921010361267,51428246223549150839959829411717221899994134992667879432532977,3451292827079328961955007529310248542017893706583435832564609751364603,1043086268183670469594533431181685657899770284483198360261590726141018709331299873965225194495]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 94580325638120784138709688124889052188864206682337087124348688130593669361946618747806019784080284794170869844653599594346594969926655365214608100069700302749237946991172029384842377188529719138377135656003831917920209478544857532693180577209780675998518685547629417275053718095175182605814884825807802682043891389100270435533474085146686251345794368681577088484422987033230897618843797475378397853000709034344671195219607883467488239660669819461804133395895808882980233344777495191065785006594962243076529178080661579961384689907056432570789019444199038423081224418149452161166660085029948055933419509046964307047421988518811873134362040591122742529222622517558294797965885205703720981847852780531134643843280713899773798953784241161598894185608513726094798402648906941258833555513169349826742933865746294307922888266021252488989479844724556753250055167324809430298707254928223542047219053932724782902801157053062548007071452091282605325580433147367211886556810964073450569718532408931635405017836036176962794217178446217579675436431433324290666069042361520836378075746353793882714650178178598831934969203487827745446663727874055498178680358894306099307709684423823988726952755081615390249772932430026842275624525796306650593138071670857458588598992369659484751302098603387955725649769263735034059480367618961051093241949112564123199110034338010227356116349388028611512449172656926498242444206841062052933104538556779772932723698909072743897517647328032067981268366616276446545628623749725440984266761043080463655714769818204472120643911457692647433712466738260492386761090983598012793163633485924365338086216783469856755371966403582580035786467861645062130632975773964848982836860155526061815235808481117084415265817847626337104549597809792888763857309309849365163525053740316368269507430862759743521457609866005526318604642766930245974197681176695088320686478895998601751836936576387100111327764318163365953257152768939728191155407393639894737209966914521299147172773101704813468559547507603573801523316321417137133400698440095286783290380986352947325211557245582517601081501074979952558995426375936075544358941857721502261802500865938202237896101404329815063929519041916832526261355773586131254606091975381196873613548559005647132824051782175869818876361859574216474075251605303921236123240492806336977801441912602050953909335528117691368697944429601351014241940419839405348483195464122249881265108625790300420272818567825440358873012359186900337922463342700117635393147391841678526246996304917055963221236816591411489907015010426552091274618460773339753555175122211005840696725950603417276151391089728265464578234470840420480674788275214858399391332574967235456722455849085078773199543226113808366130970466808658533495787095416328236853378798418647236053708601944942579559006277326928239435937984554609752795431522252395385249232802126937592384281225501899907109625452014765676114576069298499790472431446738813971645069097946476875859737525576699386866915037888279095618131815666441256397372719145945800)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766338759615445686097402820420828757020872946002703422,11419370059211776903223588267053433350375486527,24340129601038763005572956227253313,37783417921032668591175,4543804501660824444815410620576842,22718447887706033319299944486155339,118758427370511348791467481518460955456816869028940,295012731564574978445980829,93547434945367169083931670409515969247089117836463,81087938364829725631864089626882389168,309522350427393520863950001,77103905656923706592079835640368346292,93547434923572479329961352011231982827092768339126,4576211425201861817,208709404108663928418359182877047796925,134104194562485829432606172261981927172001327625406,37783454024602115388608,10304702158944044785323150825927890,93547479525074177344507524879628685554396735419639,11419337386787640509991432291475891659509380426,270824178864266266725856588,270826244899602522196096333,218839925862992428948927822,3783299521305050683868794795343,24339891873029890508270741239018833,19797771156020980372297468034069843,766338759347836747702719330077146870836625693616780628,1328613909814428330285396546129670698349910,766338759793851635057576217212591264610791990637245783,2436561008569273250905637696857,3070215825937757376390993589598,24339961177118580614623372737951071,85080896155029703065822422508480443744,696982703330590918345087158075689385375074,6277865082452846126373863098889216118932511060789126182246,51428221703621959245687896220982368261813187232877586626524521,10142234890049179077453326530688362,38874086708073484303836869227177813225293948745393453691602631807946503532,93547211812674656183665328342757071190714143585645,93547211812674656183665328342757071190714143126894,93547211812674656183665328342757071190715486123375,93547211812674656183665328342757071190714143257968,93547211812674656183665328342757071190714143454577,766338759169430783456586369788701778280950544327325042,766338759169430783456586369783865927194330265484539251,34683752310534458979700,34093276356190658508149,34093528557769791255926,32322316867520503625079,766340221518496434561556277526863551355644037949699448,37339579102378276828537,309522645737445873887753594,37783489987423336543611,309522645737445874961626492,766340221518561772765311737263263859869544653801731453,499300237109910068563391870,11419359170176035433198802215846107660399588735,284125610047548080298374528,379611415068972046080718209,461828406966557793710749058,3763488853160849721467804202371,2416692307115411973704077096324,3070233959382329738054484145541,2317705466909152955582511756678,30831778362528642248748757804823943,64474454428919628852693996208845960585,40640933772851868633420166727920731741121432662078531720315445027645437322,696981373615817339209791294231160549946763,2831203454192218883698880473125111011842686196457340620212007695877507427991467404,696981374102783355931824569079836967974285,680641837260637130753822843051913214604686,1897362866601243853750148110264289850572565818658512330976187944506245605558367648,153552027870888401300796833,6277847115481352409182499563339223541946955445719644911011,6277847112923456918577483476800030409832207224258817045925,6277847115481352409182499563339227169609930069336335201703,421299188113898072547715758715384737993124396649476189773381383596,20771693325835151030095669661709753,6277859094679745832047361150483462750627414832840571663858,6277859094679701230556964576044736444694979616153699530237,28272977359459726130806355475056050675070916865569935805159057949043668479]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 24169743271019118073451048662320177401730497418934155977716382069754359127215188593659819346037424586661222820907775165131530021883833880449633545260780470432689919168112243150895514045170515061787659785514804558623331968390286848987446146290922296797011309519307338426076537978793748678232148842804956649224667750415753091844628399880619365817852295353732493043186401824349444129237893803465796579039002082989609628005678710475649829124861914418090561304334501314675385730117528956391059689556453811831844847495007852623518043796723892523136958732168175946419458202434581026596590823293906201406591327800000031729497614513571145956396581638771278654186832954623911472928160186859929463003592056143791976429274600682180883055475562486933098779363475092295457795446170446996374612370258974474445860337643205987541464838183054528074147803835999015003098218806792363006054366402093827595763000593558305273410027776645049256063285093017123195953770058167950051578626336944686064160407184385895581371083853169057986861439654116252500511381668453267016619172506662922038935380499923370786306214236580354697121525545176488976775040533511708673937761847632513274848902847052118173980752928457924614534783300168479698607730579030532749158260299454635301362000921294869383029937418438252445738065640902506739475639166597341017984419014288597182025364055496410631012032492016205023527659364937902946737661925507967977651219035856028839012395240814548898141799277159450989134635594557167420427105618291856546074381465768825311878131218545572633790404121010004614019465034706857002699107385346348571954731343248053455274984838130523899157712190190588416635085672885777560224940782767841842514247662339613646581628017194923210363459570935724422892073495409488020508379427181193728082357983884895530286295944753203917207382348549875872170776728750208621902790927507217197363701076207249949148267288565227055838707778723608587292776677823623192301152073821409525282243409094217315471741909399578972570936311649504702491203446960131975809518790204436390238361195139707795807487869772814207350920496769402997506992207389248422550578471516061186492534793381065969940522372170081324783712420638031698267254691737439393996124030909850147636334721523618149383179348016758598745304740544120592579042863462637957676141605730417033645787373356906332225880708931459518474866124388052115212330293161174841537029384958768555452811029190132391021961155669561598496202369130148520653875764131575036910524509099507535674504003434274844736959568247778970963582047582266628590583448959515365580638023016669384171517825827009352042419978175229307160788533388776199779848265756176521895504317247693126796624186045519657894941563556294244992252965534148658280207044595031379970294412351388382527574676727318014429802108084487325598088376661289499178856242059721075617839979407212660065779994755100230687458987679593259165634046029593826364485577486620868685578287061483726060234598591040271355775353560308266537757896116051644012388894283525411563224584167488893771441837757051075428793294502971734455818423335348164498948324293227307325841653963200729280897289476375389)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51428221703614649596411895347169716583246138490761417095263762,51428221703618304733331099985110884849007283722365743133406741,11419359170842272489374579214503609229007828529,6646319051864969509304192431801652559305782834,5174360963117194438887455758878790776087787062,20771713132870466933893437303076413,23204037341696174039784774274168524,680645824214160630532299243144686900754126,3451282949029053004324210833627675767065500298849982149817210211382992,2218584417930354284949636298449,10142076414380894640993520912742241,691536856231860154286297341609638661764963,93547211779986943328983943274760524003723110561717,3763488853161065929439658784694,696982703574227483258031611635694031517624,766340221518496417945719502866115083911348601701414851,231611678051909651120345713244981119310692211166136604903314677655732455520209,231611678051909651120345713248635453277850444898742526079427135581688999655401,2535592580064127875622203013098,421299188113898073643841986714891641459118715768330152248090179583]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 370542993479787604838760592002380689425897847266788320079142515819816485178304948608435369455105411660822310099023802940146140527354753735808428260957350085002194123675887908422365027761518912030653993910434489407730378275084726442894943299542453501339596092254885748099494060403160909544775220562275612703124061645321998989333221370329919463628771969464598290705778276449345690487978845688928236881488559327525620229885129786310598117764827884969997700767872262792790928493356874412989902444339905646736705408015529040474600887061367947996531955027519013912351552683189903129082659844417253621797550352682837803620731805587235257371417242398455073958685921967174626765603610251928784357225314071673579126502471735498146709476581593257319251739385803115481952457928440220253443599603525690925287331155138769877248477577176216229721296489321054037489564940530302931219848206067401771480687577800906575525900298949666534267096640973959786190950536749964399382823067740319261094321061824652039217362463784323133862494516868758454948283204324116211975991193960078535665974323127726564908071598654770233347473073367326017054139601642712965739066556569757515142540371669483168826821730554511616658872483392511224023312018168740211326085747257723508413298123321531482343661467152358515496794649775539604562756849009675436606248154653256593697598040452748656759422386794846951957909861438575383413932027345016065513028202973056691347921716198610587462960407652242082629139309214319355553909279732315944287715012354563605358387411137299656464625436702958925555697890783381089022371094576864291368223378663078027913248652915014727074406346149667615128390330052603074869506578400388479108995515016865443128972400702426629939108590086477709251553448910506792471719841120743458530023475722266785629053062697555207878714009701934358815679529096094768777840196110432943586923162250427353063169236224642404745699207975335110969871471079344222365597954229324823975588490960266410608990057284453913337163670526565089880684479637436883160505916980816011844547340333452565947733194588806054732528388614552105330339040626236296461600628263332476946926850169894131022155323727033859756132919587439577175418480229733823306747749440108890801341325743090494687977770313940885616015590593098746783950890656074007486668173950317605962090924939493123678519478506974972334760609222447056852769509024673233765738129781322012753998277583141333384480738494954553198299467379216449545808821050014468160195831135683497875814112154199282035889199639567607973580501743106702465487632305323867744088728360586748814690151460198259736995842151764364941224399792751993583570066318331111705323783109857030741360819918198984715927757681258603875065600867017416466340790918558774205616923794246155917704126134726319326039046754985906305752)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20608839767663037358460501995599962,766338758901653039751036463306838212746616919123998926,2535607095438572990346633853138,93547211779986943328983943274760524016921010649472,4326823742584786023537666192282773117016521096,3070244839714706269717056502153,2080014540567569833150925644613477519571338,93547211779986943328983943274760524003723111446934,11419370061872261442801602319918978960311925150,51428270743471957304822693712072178494401492490949414891207110,2218584417930354284949636299207,51428123549059823219838899875099595881960160206322726407158226,6277859094679701230556964089237179679190869536117559310806,421299188310150292882968289378208100986943626424664380938053401062,70000501422469244410418746255264537895728431114106732748156036463217452580813778755827159493470632447]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 324237167294840418677820506145993137594130424850314622589213866701095500083891811195443222606254334304551421024435336404150503464948468115486513049759759604030284145961906028438586383282067076102988492667500365552994166776577427729128126877389400760127626529942796100374267540885572660570807629400711550277290749553196109120001255178225278853146257964717168832845745714032632154774446658345295330841641963056803335327986937738519397472289224306598836512019201689099706151793914302649549145178217872558528506955502065194731396852210997146866915749376639701814777824520800264850054239862132652734174686759096378152650953736817523658470444049461891167423131966120273237596436032229588806561104845197735158250450467754443819608051843299839593127482942956415601165400726912254889899663781136541919221199740369066016407889944252777164895617862187868268495724682661243230605410738039581965798480929055739007211477309678518720257854067285223515525436648577715489657018857575580284475051566433403710629839370784859888288080591657005640310209092701388256463712245213012423723707785913131966230072647954568947527071505036275160408724021985218582505156993611263246363711077218647067463644770204096729869318677199088490291578779561721019481167589244554961415833819598786579869791624276100912866083848546875359341668344541018065528574376474200104861355119941991010810552499984546762833238701948481096951111193503113919190702915777422005055459527267967350290584687556847402960471036393499510404871298806070674970614722392491092452213628304998564339579213577970725558843065971468553470368995565529311690539606396209913336175875399733874106271904379599981758813838960606079792296068155977277008009457581421439358813664469935333517438822691075332374072981987194903230607019422203500227984292289945494655824602895370924929124150388932556240412850996717835314795241055688015602535173326017278103755952714955731567453991994519751463610872043668630026863528943230333890689036098299756932558526556781892821838547549084890739032901699077723665555541301373345004672273516027965407817979007914365855489204350237814394355694306453295777638361233790264492192688983564491519517192006906693801457488159395378243636483718643451222862324647583515021483227132907707870304748108975026446390263715913028565217940392305953638754558918428575048588592277506231106684422501784094379771399496252947489807586717275610769763879814493896169953710771585546964412406316763689807558220975795846538928323155138981167481421936699885502554222241158898323208207056927824671506746245751502586186553743958285304564503020154153251485480792502610443217855082103299155339164068946475421348069803663317872994024078953435575359656307083928039797939058266198583535724195312855463867402033308692849726100311879036873577334313048608368441)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421300393930588138275768789303727525700610832675767209822216665918,11419337375486687418088860263032290527798246236,15254214270175963456093280316832607,3070159005391055660314035796832,504140515559214424311905121,309522350427382514473352035,28272909918446002211423935148898969405950074999367296229436482518663084921,51428221703616477945503763996883493318919996046301762476260227,3783299521305122719464814525317,766338758901653042409573713268102205346723836089252835,4103816290599479792122311665905450514641632228,23204007592448571512971953095621605,85080896194686101006411829217623587816,3451289536069723828171068386498739209092167344801618234474832669424623,64474454428919628852694000607966313456,64474454428924465145944010310200114162,8631781226378204655582513347477148412641297346896973052922,85080896363045946349223546603904482299,421299188113898071816920267774152889767982552056977995533448788988,85080896402656397139494066352808705022,64474454428923255777816864678593903615]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 283928361796112482137940559794328108362691253733508839960921603465620689220989220383732807682051247533099909444368781719681061504098930093985549168077161415555775382260676538650061952127318741379402490321191260159980601069714461523196675644174900783353562427561622813033313925513398378087320528927395938472283355565396136485156981016481244477154314959809797573865998506865265144512178005731087555938563850458988498977665267954999551380564888328918138170388129082436393242082849208612033674532716201654721199606172351353938653001362021087041759535213164817728477932552590079935142358314535784892995490940022829221393170159669076601484454008913365912622260072188804803924243795450736221296382448242919522790855866519723581278195110629857241893348465188502986640015572313353820577413048974141702749649903886942372160959308091607437763333046198751973086970457382346437500984109839492116455064287696072288290181072427287870888622297756627179668914660841152739464965817372333612736874061688218660532565667233998774764344439710141030783458412084942306593299695162850782782231028510553888322445653767871051704286230176486897142092989385930806376942117809471479517675526428990490188354149026861670700730296375559394478459513596333792499938890102344962570715043458145435781183579573334414352744072256162999120499301138061760975957120264993721058148851712004495775835491015947197613523871185473619629218542466172201524838389907265722789407028588729243414095814215649658060809484652098350229728687129722992892157157916457829530570424612734016336823564129295703571919173974024956295005445844024065717954807858289670806819630670037374904438791141695640001239283878561160692235001604972896429382451977634143101614849945058656573980256633343328671234888259913525970933829514104936700860642656230947405692030259178300865033204788014768096265267178599517697113945815216940257472809407129251573400670821936823580737617265326615427822302320278138594058536265343948263584172948890639993697289390045407681803190964135319842592909211254851393214696248538323475850958253288802004409137664002392245905161931046024222884238154294348730242823626925057874118518826451749358980128422002272833684421990150135015617365532382547572332698479208885643362588575824338460185498369945348220505426690206715651309188282410184861422969782415250194959462833108665879018180633978356172031299011304977278385886632110318125268604372303975086504713252907465815466081296893924471041361895406925555564014834293293627762238491933813123321784576043593016428583997105751655549436097238173312868876305626231205693615428832559133608240042095893904048331118794044711325837777612320115732552164755203221624962019816375407630395611663664043848754396685139319613083075444422308481881880338585986851349248488163256603056980797554537928401383263734088796758952598800885528)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [85080734004733910303086432145050844161,11419337375486687418088860263032290530751593475,252573928385564775880719306025218259972,18499657307960841639601579058707462,11419337390776704127111054375274216567612390409,309521760077517965122780171,309521759915348798266424332,309521760077478384851762189,309521759609104021457648655,11419337379476886741170084026215462791835237394,85080896313541645322899304354017491987,11330150738882840634184339367662796173532216345,37192960009647294954523,11419337378812272535281937053926941911190944797,180778902095102863249432230046055283743,1393962083834878487144057671126270524472354,345595289227533966719431082320451874350172004543161353903115308457667957046308,51428123549059823219838899874774403753505616145198176507411495,93547390322093384276799323554554109300008165522476,23041778044314926414897535674629166,1043086266969235587171570315352301587954704060843156606861708835255508539105450845916159949884,298636114173898588429401151,11419337382135342772358832732433704225866726464,304682366927719370751425602,6277859094679522655811999187135218536492741847836079307846,93547211812674656427192892870977078868869861129287,11419337375486687418088860263086333723323808841,5983545101486812027486200462022147222205739430873706970189,421299992220605985667957203703522799305025601416695772999625129048,93547211888909205623146764567007124746275734207597,231612120114247311492678875734456704266872345892899255649763841725824483736765,166173459780896683451999504693614787811,11419359170176360258768843940264886766453013823,27452034149688306285890,93547211872572993555197747377208788562072692997451,309522350535400732587113806,766338758901653043738963978249085117994128080232168785,766338759124829279101657522966519716431330150076464466,29856974723799011426673701659524435,345595289227533966719431082320451874350172004543210879968495752645164799049044,11419337386788370983784980891626690524799253849,766338759347836749698589871738524766294132737535032666,766339125392388233060814461576395689101772027098578270,93547390322082082268764587752211313954022042123642,2971186667128732985179490139517,93547390322095378443311524362021369906550302227850,745384844730339966626131676129392414696367711120178572,6277859094680281093508874319261663154944771799689397550484,93547390322093383221806971511823827136688742481346,3060848114398793587085944260626378563812846213086844098907587393667132322883812815,11419359170176035680794063627839850415272639953,6277862089297492752875381774759346414431823956420695178732,471631244753968395129663800516669163661091090906885978039092806799424715907847952905723433924207693725763488700972543]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 86212197885183539865421188172658175446592413787222881637116477726940393269558670196040892400501108773848359964642960120588016344341729766449527017333720998537702734245480953990045653683482679120499886620608098588090162276881669628101284861774889056975235425229642883537694672005884925497459071511395204602445913916512500586324428739373355456409880041127712026519348386505896215729134661962694901962322887509426905513884578819686091941370576514183515762804015327374090744360771628509793837357385677478752975250085177516163946573259651477952554250818687046596667236287383569533897064535851796109531958814150789793719063928241813289004966316584858319804722413812482129098371268299817714942209239480331345805352339384902801811997650567758193737941685608306027698921774113515548532731664923375249153754776764665838522165307231545138578378498049042729866779148758364402867128069069776786963676579082259548096937361663632279502797710725436486709026094451197830563579835557722610568035901767674941392449174769314458006874967476678638947758135212738974459339921411130095547131735770159404183273255404471555254383026100989518396356477585967411986367352887871289439536357689413536902864522249590994790876203096391767181282941144852375440164077922319887382276334383164279925379428841329733403969042642619691417183380269376339867609832481948636956267357912185954540250008245261748835571749390494671670117360109690141021717427755953616557536654419797645985103498253137645888476851168690847466024933797765927845960272702291092642194097549724055011324564813356129445633616223653580925357298918964040426579765682358670248814232973780356294805270886647304159109610947391816143023217099695683870407389230313493927862830071730439325019429663653077668332352790509969592907268375717973608476343995099210829967239959327036535964835902676204136638054086961472256365157403938096462622665213084485747716829399764653861520745522395223777867497759599371351173575390515191989814543689937532635916727854867933339308873713509809010382539025692530175439074625682102095918422958269406341273945055940099919117983683603418895721581893344807197280657538634346908061510066163803348688375305647028768049951981484432388349799246679475675165677292628941938233775145504686659044289060952232685058769360566036501835536545383740543489440501628763676357070788022788390765102472959731646387207491177228799531162486191836897658252467174963528718746206338075025343257769763984089361533152003905870555687430364228811792717496242650119369441598176323365788369858854984893626719969118763853243824515946476443761874500733767840807288687375474878049235789750694157984480240082369368904210615743315410489501611795097395503468647074888791639006183774895978717758000211572952946325655004070042885653155469436600022156711773208379330949802564030009905475952356413971416534567624957227579601730924581005716830820160627158893993526049833236293218692147202371751978537729302229149371266026033915308365596765221621717564254)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [10304583293725074771731227631074870,93547390322095377063800648885633182847280505830967,93547479546857566956474337627019331501702182256223,11419359170176035631276462056424639419307671189,11419359170176035433192757438939872752382525157,51428123549059823219838899874774403795822299782615257271680743,3644650234838872560057064111849,11419337379476886770896361004719579568685399787,6277847112922341701640490707369941684269687414348963102444,109983440222614745822390717655264874065014176005872,1699015334129534788963895858712932165049590410770720703062509420741997476770167312030871666432,680641837828534723941344348956077952319236,51428123549059823219838899874774265116311064494395862565404422,6277847114750601563294458912831500114967716588233270345484,421299188113898074009395807461034240687197622517886489929442541325,84416120145490741490026515558602424079,380875691417028745012550366815286471056391282901579479626077925518127867182868,6277859094679745832060654322936676039995492740104650178328,8544962699011977930109504023366056254431129404012420717703460840534037244979028371381683468451628,500954137036069310561805299013702625378094,6277847112922341701640490707369957402666777913527921000240,11419337378812272535284355053374317536910163762,766340586893905750671205664872079442936958961713037108,11419337381471134482091658973284679127657299766,25680894418056071528248,11419370059212182858462269514657834430473649980,93547479525066201976324828159459494887758053916477,25476925075623961496402958776450878,4817527259872215459177427962882503084426280771,93547211779986943328983943275203317945480096956229,4745371912606626573772959227846705150087037624986050683439119682420553,11419337379476886770872180864995765510254411594,277154422952948692408208216586257219405,51428123549059823219838899874774760373335435398644653052346190,307100218566832089459212112,11419337386787640688268096575434399314487492436,69124399585317286805828675893178711893,766338759793851635057495087574176657929085203294601046,83083889986636094340876362341111611225,290176585546220100388142938,304682365918796511355748188,35421946477810069815133,307104351141971531410653024,20771653665809400072256734146346857,766338759392438221483943851218283731913857901744504693,93547211872572993960905390796896717181417184771959,280462239031543606793672403253064926128235206230428308650984075082502483623800,25680461931753281732475,83084620153357647284619331858663784318,1393966071681125110257523564921087094374277,1219687659511482217378000322459243356405640,6277865080990942955832710344931071071441451946851809247127,51428123549059823219838899874774562289628604070384367902539672,93547211899796912136819091768875411700846318010267,2535609513881102568889398050716,93547211807230136609089050678499541444359114112925,28558900526093807769041019041922976,46773717464515144780901794144377671577536962379685,93547211899790265996840167189510892665544916287409,6277847114750601563294459237369862024867344497277904273389,3451282949029053004324210833605831226312265014571203134986386735153134,11419337386123432467313475462904575151031468015,6277847118769730957060096676934774281999147465966760148983,1043088755103476048758260660256427077930451763541986006305845600387483638533058384430075887615]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 136116313800216415858127903505535269574700712070234451099373132455051490638864741575207924783537567330705928370689507405403926070300745158888825636551121670418682989486589805441608500885702145927502305883813544992190542069167877568615295467176623173734507983284786825790056449454975899972034775282762522243410451944462602977053879998115334100043529279889646156373701698290844518178231579608071492709225026055682991208868172934729275313979251262451112831878253482662400662416315273022869754143783671082461173348683800576643758283019039759469156963152440117043605103070790702909184266756437606433764671737706794258810014508671851144891142104600614542000826512378227893960776459601977314418258576328650981258398897977579873125579529986961869608215202303548884497105414060916521927533558664140129929120266555642221786066026170302532864029444478972429548975189697094739327548709424214181922554389746484325704851244241819514240037106092230967480439655541393634137561776552688853467781810149006382760784688229078630550437753905862578445840227812904048543600410507158562023941767771728699076182767596139995709848253590012370431956084258627982093848433265632084728191874547851087824737155238438505463072811768728419733004128619836888787469990681927741579894596181747139088060241149496603335226277152977188579678762785129062248441030483270478892172555373500240036845671577332767064602800935386525540164401567493140464396212493118668325753317572916234914567614351596660258854057721919686278683549781995286427764278194768882389629558737130207490152692514457344138562845569517770847781560360659917138042261928127357820731928420504575998470595721526417515553911168587599023616609677674308288386306278326883359459333765965890512168705174690090886674265852842666676740165768877798778870967852197173133094186973239959392394346373872686629676322966923742122011803538781094522988122211348579595511749256622961846334870370289495768555330092333124429433447993566488063193606660230640269692999110531486804621246152035444690684615964930461015739590364239931475090502420538920001484486295851718747669654569485949240921608801741214585704303184473235243109408384235283832037237441209721510197752362747128825906359510983489727359838352847664055705672615520282923761756207889158109935426837173028030662368094086717311355765726100334572291882256217919305619884595361055593634598043328075722955889557769739543917387332498861057186151970718534294336956712558692554108675325242632730091057902320443896854264408739154226730869124835234959678624357724001543912762736794286098265298455965300083562219760163100848543564550080400028024682577340890869203932175441797529118399352419434552430514780457029935146965903894999184229627812001585621544971546541755772492377842714912552186403804642423664024924789644591234102655020186840685883729435097033692627207117922526316591627601841795296055492357806226804759239379860272914630104699592251418713835083635743126818229060872530240241418443582501129235241652289368241649858795214186727112449936)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [85080734143383199721572292067683254293,11419359170176035433198802511012055828252278812,11419359170176035433192757438939872753725358299,11107012587228046888175641984071812016835576042,1393962083266971009777706830431868327313852,15416493386689754228425211498807741,124962523350801512203106679185605837246,6277865082452846093706755549960569968021821964183357309380,93547211807230138231731336572204770723916369674694,380875691417028745012550366815286471056391283144978304434841351734034893980104,23042055352555132662802367977931209,32026826679974988857802,83083646369913287366921568327295615438,10141789177232341224050741014643153,23042055352555133149195526585762259,85080734083962072817891212690069275092,11419337386787640737785698146849610310452462039,93547211780000236501377734231398514559908376101336,2292225108767660804200202050021423756132828,5136291140285260174575660075334861331127027490971361828265347494363647]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 84754633457990111015027454380492860109868165140811272617409505957755785354614729752706511613804325343171837603481067351926083730299099524919182460886352885128643311069635347177476857707769194364444760867787971220338339510415438386558741781163604773377075078858159304242211346523181837746509901207019724746751783069189671623817104158406968540006553936127193321282115566047043721300077665839924481348523190014175029018655411556686820413456008462506330686276982564254031781914237126535314329849884045409909912557428976546709113327430099733429995296420705631671047455036438904379992048121066430049297000213951969332455542124248492459702062908958307714116605548945133753758527863101642165402217088632994193150207961609066281263819373687553734760005140127262502602464267134170965073893818136676972998969319504303701534572777818249560315744156468517948835801102742887021516428880834957848650190119575503338042651200186124806873518492018183459562937228681314253447712445949163694743590932848803065226291542182787607656880918423806284612495495626427438003010819415365034201948913491113996991403350499683795343565943002289665953576140794467900043682959162706569996684226208386383413802885429723183708777960762007638071811144059258738875673993222010060291031787199555346223925184289164562966006328394103105356035934153278716940473266218083451970096578450637479128047076539953564170600835020832259607648476786598758119593643553299907072582843642364307263872646190835139813231865132272973875188937063066712192724973888544355680772750999999336330316240099458931736613081430400808703852482735033632975312204392718210857314199481891450247838576854910593387110892670836180878485441348171084424213927889769426474317661122529971920805453721710151150049913570407745402520407939903480933525900221539227010661081282294145362393622528100967255060061513687069598399080749694283003762970482866068969089730505066196633194327954815292240046343284875055082921373978766111881359498446358881784972930243042563805134887129259871953515270408914493461602727466775772604354833618197561680904226904048842506008923219848438063854806599456687136434324277409736352699109234114847580192834519674458765080678522609087729924383675457803363225473494681000605783866044375417050470128485384010971689271817654627941391557133061446863616034155353428786839594359163304838672789201277373989959747540344762027491464187184690975070920016932045126633059429547167356052293043359986506295175612081416586042230081434398278675485626995219257751602064962233590783900217142250015504833717131036098028153294316081733337107929400007587722248110399816018757978615721926269635486763281021214488275078247947702632176013676349961678264092431600104452222426358980421056335222739456757936400005620312042312161297635624604772126667753208872870402251543761795893644655107556225878197372964575475568675146838220206856554414752)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [127329866573393016012154579510779026955802325581600637515289647550908376064574850604122676,1043086266969235587171570315352301788821932651164472422525252792737041418934606462794957898313,139763372627753243835312332942575842925240484902018225139426633412427057460705962117120687,10385831768342660890769587916555010,11419337375486687467607672678836586212201218824,5709671394050609829240537422749369347101999913,231611678051909650115984876739783345918430838552379873791290745807393885143916,11419364614693906168208172852933591653697897383,11419364616689776709868339903929927834273792936,140912934652882389667612260199467598762,93547211807230136609089053096498988822183856096174,93547211872570335099196298205288421719811373876143,93547211779986943653512416170422632488613749113780,1043086266969235587171570315352301186146570341811809478871113696300156007594725165130511336409,25151356629110853625134670737818586,1383031172137560086595852195084841176056795,208703562497363234848371642771247481821,25680894486225792451552,206047540632656930526934069142046426083,680643163324260101222610276660983555015653,224883521871146326923396071,84416120145513713441944645904632890344,1372170053591882136320180748812267599709170,1257898209957602933970867897333,28272950399513259528552258587347634934621623775373620769851027287341581305,1219687659511561503574856886402624342770682,231611678051940916912138349356217290446569777192742458122831097148744934409215]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1306934317428764297023173127408155481730669689558255656816275083590800014607739705658623307317313790706048202957717298716369550930748081114545134507175735396892126900173862268736750608673289308818282765525640200002930442166877957048848823781413235435122903754948552581191543820580488006952821688666254232158112320919380429450217962910930905534255075405796560768844659642961772010322490923476953811282061461690841971735935384696617458139100600026087580236828109486557454604461296804245891873148882272293813707611857664783627272924938935124784106940447421270840115852445433598515808679276464619877359712811762821556562535302880914889965400798426663159445472026749530685812948529256019307476656782645202321759109924181139182764665227913886271102590569057512816133608601836043567301817430422353305567466828849091280510946300680275794713639187273022772070498073612153751802506324978636470461903580431714610608258634156481625501024046238244389823832904931117087123883051162556307866822870365434896400415748956930477035283307161171910231397701496712997821776197703406434284578785549746453029865322075555247159526215111860119769575965208209828981786912248705751320071319724627160592903118420622782202659483987224968529456902790827442130879717674003286586482697308457829526785749632321410287979860112572138074900156266224711218703770038121972443052166123854972280104710352043876831691522844304703956199769589950098127405660242748029027401698777954076626258682077475829007998310725582655673380563264057367806072053892991936051595955303143542310081505579583193447523781977070687290864653874402523465501447841594509999723371345644051399906369020535747727284089293727120261050508927183266090104174896685669131506121640931085626705625766228916060904477895719391572820230084310996673949223807862343137236304420360139501452236118509361945587311059929272981628435556562770847970372246940702628993535527582713148360911984197337605876309222777153322706930627818038862788499498359085225679911262416089931299283560590103205067535625264115454799721433226802524226703404951059182189587158813110661673471717228261511452060884808773815157626254370418074480907792579797755297001026138111728395334089704424094444883009399233286810429003735871795114436462786739708700802403348682408049082997767936151660191568888742149765481553428448777480005542094728150050889193988030203542022352276873856610669269316868322137071541864481065782557173960128320444687695248189215933653200156077046972457701036001894471600517725671126670380503722936486783337199754802319991490522082343888622439160683935577331949314691138425012406465772053560882026099212001786322864870344927773717768979651644033645483653925199488587392884884723196532385459881781942678548070829157095052740626789031754401885157041936006378987104958986269950264458094011650010403918690330367407466547409178640742)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [766338759660047163866311348724962348293195037214786607,11240795292975413419109907340427482145013515320,93547211834452728234641604670745497485459854378059,11419337375486687418088860262960219733711668301,1393962083348100672372453235941715764790350,11419337388782862014544282488892538739655230543,33059411727627567547474,277152800152191964793673475789429556311,1393964742453297722664579324600455569294607,766338759660117963202151656036127657442893809879270769,3451287890565583438543977056749745101018884054244601734301942083634553,1043086267212298957344929523601003293028053988395107108662166316196631068248682319583497569659,77467883603209482858496303397115353555327649990014,1897362867043373517218836344160724420614594916315325149633717835553100385145734529,1219692976910480946984244339824238195950979,2495973668269472203064435197316,15543218857899466805137928095918120183666657867988323426537032094177560870779032978839,51428246223549516795253871514178582428587868107162271601182183,51428197183692208506822241519962762931066433839757551182071277,682507388486395722617206678253786323721380167781664242,8544962701003153058569663099064686539189602668710851795591024777700048044079969469613275016218111]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 841362545013130430466546885709773459544993605642906766584572987037288815753584540903570290637059178041732926994989587232369213228029241678734461467438471352016742401009862153481612857677019129860357499228265968204969360131692747142173969563282647616726073752545802095462871472746127968255751272145179563704978855426907012214490093694904056428174941823422180023747438899884902808380714768613228777567815010840753970565768653923735227688545898633995800915496195736948245663687738977902240650001724783872973776527679563829515525760726226448623893977102436595061051461869477956046880370415801754024748178520519225933145349750505314425695554113082745305966252943998014486397969960586303551295626433990893653215657853908119354685819953745827226021156498026850086219915318534678144713499990065783639796060715786947628868721041568833250954919692484135499509297443564174089968642588971433781466018923758536756791870822482648278771859355190436555773076346456866542669673129694013303918745860802873007682751879966025271263525403418536998860227613071111286977405144379328561562164086863783209494007560811918864994222945522723999286034555513009881613839282135553098751295126865260827677220902066277480649996220610625425248078513378892577261077064504708718885668846906425113897125366062008930071067823695085337891311399655223688203088126469989575006941662475349756670260220058453457493284478435952246445514452658364319750702324550273280879046961094611587014653221059477567907522229516182765288551468214588111925847666204548561791297719225982652739277689306759705082555871012718847210708084572200803662967476778568713525917163236559510442947535593428679672935800436819888634581392044319650756522750795027807977002474830875597911713348145100992847734774286441114875417562353862369409432323186090682940003398552921300190560476540604733432581829924461820958836233157733602581143780481701937347481159809890811401169888277450015044213266321851061247769656116950636448583007344059048539196246816950320164807428955242187632256800793835084390218757776993117592060841767048639719457776606047750920550957797622600317059294685200614458321191924078923040925667865195048225820088671106993060320648677684898543047740329295569346539733449243271060193990599763746306891593767470075879968713529879270823427956145111147373946810373866833830329637138785276492644917958466970516642738453572546694818794245854965395408900688543891136002580684218340923025496936155730631407165668489994153313551567464107073812082967182682968463730844214429469855579601119951800192732954855569844460231966105128680199998364869983978803045403354205151519685450281159943300531447107806114377491497944961088335344031612882664763390713088849401837015354019297185012198688203875840365709810814689206569894290795418385947041212583670841599670309559155347950490596419087769438080412236286818765268721804971282409)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28272950399513259626724771980512949444084281548774540025053564466256856726,10304058361208646221211225138448024,1393962081968589772715925325068385121617625,1393962083348229431434722931251226195478409,1383056427469321503771954698112347306477453,84416120086082918526285916394553657233,1393962083348100648192313512127657333802898,51428197183685996589645703076362632416231586112459221056145314,1393962081968589772715925325068387537536936,51428197183685996589645703076362632416231586112674725335156666,1897362868810382392693891166487202312058718038384830068319552329286948732821456829,421299188113954945787984674219016030206204850163339738640376547267,11240795275693502342752827154459584007089473480,1219695634068279420035694592247283548211149,70000334446617828702291146873919566741397381243772820789571979609882273090877738586206790700646352853,173312433680816323573789255876799252248891543379484556949753159181411883596792372058272581362143858437161591617338881558505474047]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 39689803401884875933161715862923233114508607918818304218712231068629023049968480706505422058132370733194398630509046457061749930508634594741566740194769213994230044043330616852593913271543144823055365265131832601111241687846494990374960376234846011115408704479866211662689186644063395325009958977774025560172717731529520907386670556280763300092935939630817434962483261802600914318493422084322076828789900584708265863198968581354907848951747091089082129932803362149747723627431863486368421474336496346131559561985774640591507157170254003901253483440922364632856816924961048374618466914069423464286822072807501087235313866211899203431269600237834942064772124702973325342887636507722657777314739003061712448725663614029124656459230367283119335119806368128934716748920550204089368874989672434115826510474942950866581340431284264132804096117509664780813159674782258329566910636943275032254979614099948110590301107406431250669957198688296623160585369453843312285316959188160868436959426965947409106999221601656753586225650000535885864443648963022425432505319249664761359436692779481232027008220906473012957049780840594788208040508759355940556502045919905606542207733598800559202638902622409573458302125304210493989831224142545637501379531816150677240310988597694295586972462458221885465293488390009487035050768806109824410813193365713286050503057866902644119137024372466560067847668547779704277414807181658442713247318460611099620523238708646234323854024944588320774928035533927721510463401484156307172029077940049861345341108334571798129751089955295640925478825705966894297051363789820473127907453003590135865037596939562565211710670087703435170141021754967864892194804529260251337774843207620674462076799486568854050631537550462653035793676060045106414766224695443426810084850510803254707387489314142577826488222933189461709975785631753250357311722974924816759256563120069864993578795637371562008110887345812732934809467116941730483256201936846577146510722164718161357026973978909993489586815988633724349495821983008328917922499164665702966310608913534409673465927147399687037317016756345676069774943937361356461722973257341625448093922584189344081568017941092067915697413031468764678537684288810474597586531674325581531738137736640630542683626047720338893489787585911693321490152070777456126710455558884281215214518723820917424658284065308021715840623625163634897294480536807132027884845007283850892130401003535027135855528904727122135015506661360967945613423076503127255109911443698000551585235288728366528479829094261791989310769313321917099553769199176811083936795835015394939088766448080534370445769849993211291257908226761639420277243368987176000455251054272516255197220945778622633654528398636967869867028945407217065670034266221517227756626519554896702368079140561437153960953397430521960315336462208)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [140913259329891164197732703833856723038,307104350097136416519604547,34805823226624287072301441459669328,170161387127453692406288270523395688855,11419337375488310119797086698168763984363833752,36750364160313419188633,7870416796778450672546703618132380,28272963879487798307405350163561802242250336592577195863154667061867497918,6277862087835054484258769128779615580839960373306434800064,28272909918449818959001263348879955055215163256754500266269378794557852097,1140474041978214327930270976963232116186232378576849353,17039479059177434318258731881480347349974763980,42186924954532954921805552041070785443136231023341171870992090913170213325,1219687658700304712962589011701236579650000,208706970179824864260284672483804498385,3070196483124643542324197968338,421299188113898071816920267774153782243542058886361622874843761107,28558900489821015503961362915051989,6277847112923189189851055655166745635959578457469723888089,1154358761000931089820376807230789496130011,9991724854880873244793090530005944818949999069,1267801728500530117955602401758,28272909918446002334026576323850212511453811489510644086666571690070198783]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 456439140659129442987460944566455266064898407229240625998546659830464991203662187696717447980518950984218475688338871307550799768179533178745665817872232002337176061387879644869826654698737996098790252070685324470937777494695556776303300403061499264668263221349163489491844108175829247894657351078725147245562342278137946125813944594328120171656116331222944307304554732949260433254455298399062230056303933135992077105655759323443172342426897568301349038331018746493343311197224032125748409344435966985359980502086295874835575247088223362684319713931935158099830325287645019483222898995178983604602274311412816777417015586718939668263424610325363104367193968117569823744279383422404015930539860465709954761717563048674001069500368230143824535710921330253085034528830998454705009496301151759499874449370849973242510064351642229195741804653575371612777969502669558385669636164995262459812267862205462044236477989484893570460622922333797433005390169919789228613109046247199956754734704751036150242591031030970398224012922052592198815140191911574499383543261844729312806403495986769603133963892351561349322978586987109830778585986213708846022427120641639143430861838202354547233459973468203291880447979064100582977103514987590897343918492815203195347582617341381131893898952982289971091525548158567887502883914612694099639836722927803748387664283714662959940089069447216120774125250921210894219181120218379306613430948912313644022235621737623386440761070955712910546418696512403269785747349362452621952265222305445554817790539388756046248037552164104417275583650075225580352998233183397664358994844424859508299926406002056071513824925429602623309710674605919053424746544569460428573477968056065557911832696692170741020159739609254061259758599423895145452200222419997426345418761553047061673496575524621125100940026462178204453397951499596608920640112055873744379483354161155364916966641991478598834354470893339927244983242776990348919094048821315581969531447637929963012582425781247158711036353650065618955549379472728252315142603810345009585858583062228007049868295664455710794006711556967622625679442412674590349375962587906124263270758657114847758829827535637891788883649901053576974432344722401019085327901353966216803128454293451840780563885085520598354307411061204145046594801201187315037761958817925086382733376709477793619589017288208369808253627524224764145564458009206779538327784938800962241188522804445777470909088246693185268871717382340110077818343472259724301835396962949936067837715398122742687536321934987619845252408150121623368022821181024550736594420674057184044374360707441537244337953543262611515334991075683030117100811215536444070608031113256722161329383940482266356965241524687336621771774967504430700532338596402263814258867922858618696002590294180466957530686657673761668553023650480480402116123696569194065508457529165911091440665254735172008006544072533)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [766338759793851648350261862870322283636890359003761176,85080896432389933723465926091082091294,766338759124829292394343168621832736010048493334743863,93547211807230136609079149576184705779984663104431,170161386959056368739736978157760695254,11419337375486687418088860262960160337803824127]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 26789491197828323390407288651676550666586860230011541373104039851048844940242446628652606839601050548868498722363746471325318987987578326284358336467727717658087198570157056718692968442741661933624347326344076711908824998901084938742486131036188272982979482168489883053114504288003470002857031425981322502544230655022145518044931096273417825406880621934630055512519950969648334531105934058910336986387437869644336186194659819321045254708167078032952558616675338033564566050787129299982219322496075471288566176023676509488926507322048861223407194871375909715131162105651619517018223799346716603763581752577264471940047975679444157019599087462198094673752277399447028974633204280722073496048692489820013310148413341267807822247886301646033391081166582084916362859856032446633818077576041120939784729382460592217175625866431745282751422159313271102569679262760281371830445319936755858637614054239483967594577740168702417400683847391287495230159455548847393397047814219533621028777840795415881872474976330699533088410693550858326770297247243444436972497803406421404054964964061291009639881250929494221219081403548340588924789645847802662825982352332685222095818360414531253078856237702896373128591054674176261987050150785883565871195439794293598401307750057445366799729180428434075060360140287417595984291817601507120732802102836043693675419376333697803076679886555207215181041848300606963345758450675335246279551725080550129550701812831747811185418230834436019470796593371323051351236593229619695746412948289231498070143149305097783536057538669722087150367680511910631199412597858807920027529522614903194858846984119040123262497529910804835303964653836190736848776083523154411890102263710545698033571042028567860564355233979660057522626359830591538322003646856302644237561806171721906366595195880326935908347254388943553356769412649083138601683648738507220596865419537373049646418371962519506221592863338374728376159459410455820634443878280847198887237760645604967230798569209630727191290352796260096445800900309908592861798541129509018047711274497653949105357364397696269906188823100106741052365242644388342522549528850179228473330480234375223839117566687253472420578511396863244974352843826943991980222925152653863026075032219517337081316518616357048324243930666009111457302701312714367660666248676956266454801459374894251799911522148934221709228072707097530750308824643101978359574914906756912724957944089817855582017564360259232295371086259656205578141393426204648004897499675205189230623265891068571456620448413164454754404819049916839843529552087722558237965423982783033616654622643679240618369122688973331941629210776414297411993353703513478315064277022263923267133481391192122514369271795044196290952956216608222036467219022344589531424052599086119888266871488)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [93547211779986943328983943274760524019120839674881,1393962081968589772715925325068378947144706,37192905966452840254467,281713662087026933195394052,766340586893987447686014976700894140257411918426852357,37487819466751490968582,252571817994780091531137570765159189511,37488324078818039483400,766338759570898654838458007764314349094164247195733004,11419359170842272370527497968508797301361658937,304682366459228466641194042,170161387176989433030284199979258530885,183036322461484592988471859067947336259592126589477011079043346820663951445120873166326863,318456518312537983417031632709040645947052545992998188057022843691342735854678,11419337378147658537389479117475022978759674967,24340010744287881575528233089518681,3090490889243546533114378432788602668000264988807573173693765196568482862737575010,29856974740725743968921741038111849,696981373372537377202736574239068621425779,6277847112922341734310922300081486270257819843913076100216,682503003356964839101087159420795139955049331547851899,275659882106515650929118333,194966251869239561114559762486872956212313366919774202586063105477967256677397042207739017,127329866573393016012154579510778977915945017694734870915316909660274170741654405138664615,75109819798906501370605069948630650024,10170359503505414141503212362868099802157010097,3073802551848003510867104747082310596952769613787069555991771918814472,1393962081968589778760702231303294215277970,380875691417028745012550366815286471268755397299059628242454018243199025073556,307100217774198551819341206,127329866573393016012154579510779026961788635797388147078981107120888898836636782052396454,15543226268593509223228172354958936381164096352115718012427766431647125810510660685246,3451289536069723828172530022016779842833112517481664523733570272808447]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 99860827495864891728875830575777126936941205287022358102149050004224984309745049205518596146210021662536824634683180056041200209950154625406935828894682531292969170642150235868997199181204511558801415481198083584443176569697386636047248695850083874409486176421559492132299454373351970906100568732286951132120149657099474401924787048979353728602743430519001801025365251529334744012820640338328653539095876238125352064582973604608481144180406323750441083017979816085630701980112354075716146595936685045387622560518687354282344241365795401874859583590022808830207030136727445369602911050111947205645308626758176039157040583880736605396613881904146651484260303471577004610675996191921299052264241770100553277331877136068390820995098156311357493407867793477127190406725745643736478671131235834439329605304161254994831533219008897321710703534611496964821870038254061375625256787289844415441362946922522877487099419477067804295050753415362910268533867241528726099650627208896022648852814080117183408706714325530685830253040028339181984078838875939796534920255953460267083133572855007920999550189768248144074764747591283032799437451359717699530989111624547113693711211692968732170508852302888661606223964352468034907875983211941335604490834510263768971848290284327722350783041486171628009847729699962523020032821327950089945978540808811491463514994824639243010619505696481554006775866253556304468614999921780409658064703356653450980782994540848793425507701196183999663769102887380584961655333380351579338723895887693864490833471508886896735246994398170896627961558177838681237422358785992050524050369040097059451316218038958033398329446683390405174687900002305491196091307448710548901307535095244317042626054085885047967618397518454233113067216985498802745717028361244055009245667785007994232537513774854790522318894704298639420289012069371494726471050147526519329316332232447839206498003229291282473213852430338826629022936698676060489456171065576819519506918584541942497729423334485121772165729460028647510224455218117562451458972102264126249847510635078061633562923398359317490380567163988674659597171210230109486458667054497321173743044269108375856442535406628742748703951875652674700945720297426724292720789835267522114851629716229601359985894011079626514808160904161489045503792475577072483671468503000837717323062333149602364379806515901842280928420961149528608196179845232434177840563783844951254628114454648815916986243470244454044857826567243471457329961314906498269298652827256795832977144863121622305781048188664792427385999873948433020313560865133590339576931125586605844846521706499301116911340127627925563312029506653506014842923239304874397633992157994712909642593696053798412764943285642340446137387918558404634342896312684082361347626502557223607130085247784691943779461166580223785643315480661194491495336497062702144685447707629636614391591444414114461681661508232692332578425196315083066152627492979171934414833885)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1921999889265803693847849063797046344044049,93547211899789601382832371210964991771647733943830,1393966072005891289401393219528265414168363,6277865082087470673475688346847133060567473262914885341038,1393962081968589772715925325068386197983131,1393962081968589772715925325068386194902940,51428123549059823398250314621684066474194344057518985900445645,1897362867043373517218836344142761834473223501659465539263488067835473134359597025,8544974933664013316748487032997825249774093265664377127664006998395157060799843455753070767493100,28272909925034247595352476002913144747194297222374471631166890621623324659,70000334511804971120100928806169711552392900163033860098561220598653753217227612370618549039239319551]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 28597940781528827828640447773678327680306103541065746696124079879587500729432886430864947635354223609332308642024203955187470056857374492047460523411872704841122267003820916991148842913735408860532906452656741195551123891245054141916362738496377700537586396452214033278898276966987212415681278490654415213192859286544185266350032517555129213336227865288352876655996571031690887807989567113010019011833591035048800432940619048400653330605194027472172473010009629209924656674236177838011708258964995655358268846182427234125034005019386038848566831815859989025001578998188436644287753036120548281723662421354264907329036804686780732386357016303350789075638449576709222791665421814666236988726954283052848588206791733094397437431930025263937355296340511328901100713859670675976323894873817485209301064750219012906326495685351050156797476788598470440871328962583448051579968839644759046386579443447162215036594153642971568908430311900083222970599202626749284843854556543910470070533664328278551424304853667571407146654768362922449424353775950109631676426915841489373966128944711568829710938895342354479311347500220659431867947824398661062734651852509978177681055076138243033797952956480412279544192716588891573012529551560675017998517577359740250080515000899387582317340671915253724517585531851861599326211888126591399997334823884240811683604488944890031779188206818258556623050472893143036069141498112437788409539615998742928718419447243781113509444313404077921208790544150900252572660966797620232912805563629564984684072370289698464195600991164215313104393656679983492674691456530508332171249718912097769073964461259734497136552374908807373062213491342377201351990301325836047521668307834470672843957223737494880951176137269337084948934194232954900313820162641546919338285546890289671266725624894899337410792687497443764269074444673758083794147907316903160477904347500558679748120230222889662454346577951945791249371009441917015337970670083437384554017899195279992569750611026366106324540337249381533654870908543815924508537136742791357241926111500864411722110886320344983268730757455053567972351719777820329749875805085364961489997145329990311843981153581107549286069585438163812962264323721824006380458777037249789854105068525363848207091783015726258618202438691853651079586606124401537674832984071605617769176731707868070732041673012129685637174117192272958092267355700190633876129731804945667784658080690746854859859871518839426098416876257073865673181198949256588586642200738353270428097153408127925005927699023379333243329269694415690293889139882327723645184403849461611728074647023139258272104586453923408997096472995561777209647715289344853413942845671997917221478300711015239176048534898046954344375485996112134249938285653331637482987280978614908861397709718158409424809397415383472948085706067216)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [170161386959056368739736978157762007261,170161386959056368739736978157758468324,1393962081968787856421428271593579678224671,170161386959056368739736978157761122814,58924933959553165952391717256216216959626631419283768549187461258353887362958543216388795773213451984009421574655]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 21398425293260528881311753725507408975777361863294891366207301477268770178151896134870884818871103947753369042082153411082782748659337747624391788169977395239839463944952660963135344395220073331032511252359018739231468926956349666871090321679575177903974151095980220696291644726264784726928253004306060389061990493391059637659161032138089367643775516459002359712642564361023982322000000758502995727399229468150414981337210993773345711825389537267547919109050654574852536651560773088212138950258464912902023063980499257622199163335443905629309791057213149149755290165806474998476851337831794268568832199173420592747758273923929862884871509579853821646213781845781078984115131607086523050938942858900999723187284036523674515122562168582329746452505354273703734777271394248468084188805552023602336930835159700541737068308454622937824176705355972005664322817585161629224978017173324661098131850728444078426036218035067333542807301430823923921859184512063504130866288767376195856341259002976896422608141994115497491998553326278444486884665799913639790114942521496592650386619622767018575054653178419059712304352982495759492315089492016993244074699220644892580565234796676799616013761018457236827509193685461314418813383510967886667482249955058991533895456663970930882201331846346314588178593425363663801742503424624620977162277047614638318352877517501673614892207040242334086522760174994600692188902887083261705823374124332102812652873611672880435684664152901314015795067066121121603351543687828539409788043871435608139932719540580361593687111437369793373222815610090791998703637560388984662690705305082057671862971458184896426266386148037497469173516265566443768701319991700160433949732690809469960865907503790587487863644449989602189721327054923832313789527314355018719814542353828592580504137237110477845780566330376027162141743993365112097140253689741130768710516540428165022626106723815490783672766166757834230479096390179271788600577106661367456100892500326913769291092038332428694718602206915269330755333853016478676379716377655282634434134490812106208658647356675368727793895297332626070885727710056758378737636568079251352854736419702504387739653177330940259292369142766235821020464762190071839933129206454280341030015025360189753921314569287682482486460905337744357523667160566348775363686187185085757114716279534354426565220301183315018120108335376246224744043375187245847820456873816276188049731193542472312210885844914255479045295392614907111913515250493194730894344276213739553890800786078738240793374800816494712627174311258042283099828468754949993316628365789225236688899390365596341605674490194700056698227553106677684563533477320140957629760730227590850512498485608648135689495779301584468282351522980290247404524148910299016817720449215082377616295517)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20771653681525435637174924091544399]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 336 s33 20992 (Replay.Compact.unpack 336 20992 3185700979289426657199551045373789248599594360319013396344521921706734806164545012655595284700452585698809205846387325909933756517204367504537812770315269797714447069817818887383192277737940345623843567767678865710713036136139758350368977103707298793939283742260262756847167480269121832081681718906434015512873714784185965092383366746704957517721292109647563975641981744984048184863283259129662228405108844557589927612454012577990703078741454194702709555118746729176732889978135708280740885023132904168662553081035516348773362903694025473260741019984702727526451213328638247679794824779374709498462051753681489735466737693421525281192222306504550087573614721463103815763410468205802239955707333068380253990748366923977394270671596487472448914349812017851873533479324231052614618459468743812696755040920120528400168333913032006173786517550959510584308553138431597873909692046158345479832823735722231147678456935522745993975459290568903925057796518000115717905250601803491118649582750743864399790951254403956530873224697065391930936502011081089716243976989449640663873981936725587086196560703884261156972582558651585024897723628910217650503573019724858291100514407188466747202035476246706092041077390339468361066057265326756578832159456866029779048316639265248012273867486363725922403563663807105661840914907850278329604879674436356860588371633409604514152959531697950562435925764832393804163591425274599999398203977018165154177910649033895850517352543888209591215689237789112782270028165921914498845882558033792075470576922643303988443149842994627104278880368033777427721433450845157019588228842346233792676419166302169288721157564802286777266408780387770926430309945566004164900741387777206852061218278522621219700982934598519781689532672636346967671220140727061471049545121870866317104121080)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714961442674880031671942263648647258888812750498439410365974572445990912 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21327
  rw [show get s34 21327 = 116696714961442674880031671942263648647258888812750498439410365974572445990912 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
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
  have bit4 : assign z 79 = false := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714961442674880031671942263648647258888812750498439410365974572445990912 : Nat).testBit i → i=158 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=224 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714961442674880031671942263648647258888812750498439410365974572445990912 : Nat) < 2^k := lt_of_lt_of_le (show (116696714961442674880031671942263648647258888812750498439410365974572445990912 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714961442674880031671942263648647258888812750498439410365974572445990912 : Nat).testBit i.val → i.val=158 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=224 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
