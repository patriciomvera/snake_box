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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 92919001391241) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 95118293082253))) (.fork (.fork (leaf 7527046280383705464964) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 97316510998665) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 46731190542357)) (.fork (leaf 46730922074117) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942)))) (.fork (.fork (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 119307817394325))))) (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651)))) (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 120409073885339)) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043618171440365453450) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 103914654638235) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230805) (leaf 121506840682645)) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732))))) (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 52228882915351)) (.fork (leaf 52231030431771) (leaf 52231030431767))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (leaf 8264866511433774596240)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 28040164040707) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 1351717))))) (.fork (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528357404677)) (.fork (leaf 99517145063587) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 1368103))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 127005338443943))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486322024707295297670) (.fork (leaf 1384489) (leaf 128104447402149))) (.fork (.fork (leaf 128104984289445) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 102816082665643) (leaf 129205167038635))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131661) (leaf 59926403964941))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 130304007577765))) (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 105015105904807) (leaf 131404458746027))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 26941189365777)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 62125695688721)) (.fork (leaf 62125695672337) (leaf 106114751783085))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 1466419) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437907) (leaf 133603213615283))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 1482805) (leaf 99517816152213))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 31339772715033))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 102816351084699)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 1548349) (leaf 33539064438813))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 68723570745373))) (.fork (.fork (leaf 95507501207548606221221916) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741)))) (.fork (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 34638576148527)))) (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216607263) (.fork (leaf 106115691405487) (leaf 140200686117051))) (.fork (.fork (leaf 140200686117039) (leaf 140200551866543)) (.fork (leaf 9371806279240076607646) (leaf 1581121)))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 106115691323553) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1613893))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 6912811079))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13893181639) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 119310502125765))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 100344827939109294114897932)) (.fork (leaf 121510062301387) (leaf 114912724082829))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553901283135817486237712))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 8855446076609906966728) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 48934106603545) (leaf 53332287332377))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 136903762026649))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 52233044189259))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 139103053766869))) (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612375) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 63228831637603) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (.fork (leaf 63229100089443) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132901)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 61029942616135) (leaf 61029808136231))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 108807751488355205353373736) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (leaf 139104396091627)))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 110620845065368920025317422)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 62129856913457) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)))) (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))))) (.fork (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 140204310421719))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 140204713140467))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 9372081034554964132026)))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023743073)) (.fork (leaf 70926889525345) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3482023))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3211543)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3326235)) (.fork (leaf 3375389) (leaf 3391773))))) (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3227943) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3375405)) (.fork (leaf 3440941) (leaf 3457325))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359023) (.fork (leaf 3457327) (leaf 3522863))) (.fork (.fork (leaf 3424567) (leaf 3506487)) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875))) (.fork (.fork (leaf 3326269) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3457357)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3490139))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162463) (.fork (leaf 3211615) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3359079))) (.fork (.fork (leaf 3424615) (leaf 3211625)) (.fork (leaf 3457387) (leaf 3211631))))) (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791)))) (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9664782352))))) (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543830572) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 85771570872336)) (.fork (leaf 86871082516496) (leaf 100065222246416))))) (.fork (.fork (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 125353990062096) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 85772107743256)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 94568469331996)))) (.fork (.fork (.fork (leaf 95667980976156) (leaf 100066027552796)) (.fork (leaf 102265050841116) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476))))) (.fork (.fork (.fork (.fork (leaf 131951865233436) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 10603847710)))) (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 100067101294636))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102266124582956) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 138550008840236)))) (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266795671606))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646)))) (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [15, 9, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 24, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.bitC 29 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 44 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 46 0 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 50 0 (by decide))⟩⟩,⟨⟨(m.bitC 50 2 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,151735020720143,151736094461968,81369497767953,151742536912914,310099059052563,327691245096980,362875617185813,327692318838807,362876690927640,362878838411289,433247582588954,59379265671197,340888606314526,464033908625440,94567933251617,94568470122530,112160656166947,376077273894948,499224186818598,27651248167,19596021800,23354118185,27649085482,55572729900,62015180845,53959954478,57720410159,62015377456,62015639601,57718050866,62013018163,178140481753141,195732667797558,230921334984759,230917037920312,477242008440889,477244156055612,459649820430397,512430675628094,477242006474815,512426378563648,398961164933269543421546562,55572860995,58794086468,63089053765,55033827398,58794152007,63089119304,63089512521,63086891082,34536232497912903700556,178141555494989,204529834561614,169343313154127,486040249208912,459650894303313,521223547293778,450852653797459,521227842523220,486039173369941,521223545458774,21745864792,25503961178,29798928476,21206896734,56109797472,59867893858,64162861156,55570829414,32174977212080062009447,208931102888040,477245766996073,490440443531370,543217001664619,477245765029996,543216462696557,208932176760942,490441517404271,486042931925104,490440978436209,34536448719079703908466,244119770468467,244119231500404,512434434576501,525629111111798,512434432610423,525628574109816,543222907768953,244120305373306,525630184984699,521231601340540,521231599505533,525629647851646,525629646016639,516831405510784,31947657345,33021399170,31410196611,31409672324,31408623749,33021464710,31947067527,31946543240,31945494665,33020809354,33020285067,33019236492,26577834125,26576785550,22281818255,66311590032,67385331857,65774129298,65773605011,65772556436,67385397397,66311000214,66310475927,66309427352,67383169177,60940718234,56645750939,302267762492004626020765852,274909317206173,274909316681886,257312835670175,556419732115616,547622564827297,547622564303010,547622563254435,556418657849508,556418657325221,556418656276646,538822175264935,538817880297640,279307900653737,279307900129450,279307899080875,560817778692268,547623101763757,547623101239470,560817240772783,279309511921840,274910928015537,274910927491250,274910926442675,279308974526644,279308972953781,270508584964278,560818852565175,556420268658872,556420268134585,556420267086010,560818315169979,560818314645692,560818313597117,552017925607614,218839483159155665702949057,379611858025047785011482819,33945864616760112255174,33946116849130403926217,35421892403824187412684,2416686261896018120986900336845,2505885644570463920013420826830,2525699939344351588941450088662,305884946454854524398768344,218841106616742743149580507,27451673835331179581662,309522645737434884140306655,295005647204103767823323362,218841991844292096164040935,23909610725211147210986,2416152812,4026765550,6174249199,10469216496,36780085490,38390698228,40538181878,44833149176,3490025722,4026896636,7248122110,11543089408,37853958402,38390829316,41612054790,45907022088,129757137703177,120959970414858,120959969890571,129756062912780,411265941475597,398071264547086,398071264022799,391704363136410020340699408,391706724319651455163306257,31289353326164871090450,33650536567599693697299,394124871286943072905269524,33945864629959086248213,191337842970902,200133935993111,186939257491736,472847183614233,226526510551322,235322603573531,222127925072156,235323140444445,110874169630,26714110299565811962144,257527913381994995692802338,2268163679884252701806416826659,276870726549865660946780453,111947911462,102821105959,110876397864,20203726429766389912307142815322414,114094936367,461828554846805744978694449,473913975381508598435877170,494455678061052546466844980,2535534551182010454857556201781,158197117715687752731464747466059223352,2436553755900015486631912182073,116241895738,102822875451,301056917940763964056211776,36750364204313750999363,19797493857452180194914308276293957,19797493857452180284986300823703880,31288614639056880046410,102284235084,309521760167592166357209421,113021522257,83086161844304760700203810415336296788,102285480278,696981374102783342633197795423551758405976,3819501137640591706,37783490022612003590493,113022505311,27747218134252147839329,37783417958417406103907,470287788290532664729211239,2535534551182010452662828405096,470277161668759962972721514,67797605706495997883648211980384342382,3070244840157428127491185906031,2535602259293131225968621687153,37783417958408813056373,309522645683402684265075062,20771653687573164220604610439745912,83086648552810605844948581005076337018,696981374102704108421036125896660724355452,105505788285,309521760077451992008266112,170161387157184808187556202357419348357,102823268742,111948763527,301056475002715806500065673,37783526058004213338507,102286004621,3773395998924588214412358717838,37192671763905632932240,2535534550296512689528778559896,19797543375053751772243895710323100,111950074269,3793203041324257920268678074783,3783299521305122734857978089888,2535602259293131203978389131681,3525801946881099906468214346146,20771653668229170118764887961440675,284130628156466261864092068,159526589476767630189809071028414845349,114095002022,309522645665377284733538728,309522645611314291016176043,555392668548685884668290331002590109766061,23204007592449161808782309384982959,25475914766626949163754738743677361,25151356598886822673028004585443762,23041728504950476403144989771960756,29856974740725743986936139547644341,696982703330798953933988280747377105998266,30830530399284500837764638853992891,30550906792361638334908,37783526084399740719549,11419370053893485716239335547484935245432164822,301058836456188620449812952,70456386216624323759461067773664432604,23041728506159402222755218484400605,111946928606,2535602259293131199580342620639,115170382304,37783526090996810486241,461828554846790351815905763,4549820300882864086125389451255992195477541348,30830530399284500837729454481379813,30830520495764186554687255288386022,2535605886513257809660708524525,252571494288321144833046076759068283374,250273620792726850219020784,70457359891139638563532955323616924147,115168023028,4248716608564269051576838656501,28558900489821458225924685060149750,696982703006230821012279327862065770959351,2832560357779561272978568679931,170161387127470619581822400978581099007]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21955708016662402243319644904055103482519994857046636676532010332914634749497910887848242402018732870145185368060214769357210511457558289205881840545717165091705622619060485996399472940346309080135726227458304101842362613150790023479398662683566185223820854576550147133070152538458741475365265713051966621959218588757328731048927076347686533997465667001450956889594755022105437783713338576596385548555027482680113041708003307146678861413968675779930781521713545506940532730967441620358636895251709099794897120534788575459559060489282056502632525701087527074447420091159156669417508740393955976055671591762083960320329060533956782531331816676607778727156570632873951854418568010885055656762419460410855850684765055197978909507630511043091038800141303552936381452050835782110631755081764085584932589043444313807806518687914501681260191574536961811875581797597813946685613480084774006715798678227874693408538798410722926485941777526222232430814072572023622121478376041109860287724508716829826430476051668390530941945490245824352874847142673555105898993412437813704551215196685789966075429865096947886937865082874175205261889182239342976891234454361632829291680183613502316711946721431894428600153192939262787631080095309387323213775558696429990808229563973831695508557187753488084617029838020431169666478783311837043893781988964244030599668265737715188582192747604819414041079019404867161240911857371394454287320703774579608415968232975215990745105310691419610883641139693971838050625364187908773147791983567657928901510718317922304278014482295413761164449817257579360275033668783353533606877032138632398094708961714027294849325468629821980116090225527442276119960568982347853631799926115585333239711284136516435477642369615351569430791727972256557866776919474354166622158708970061861341609831847226892092922518061935287874898805962822309885061134827719221828975810869564447121211570425379293342260829039010116691419391953385973963653886711886118314677676726006369238019565304984910896670152821507620062397703198469542010417457140392614734736224438051825782322826908433471171596401564519851053320180832782260090702877568559123495210018325387258904807818151189443163341180447796886699539579621492387931923633791935540524823106315949103923903388493771236427380889706352247736913593093644593031056612774888506802993247496435932429633486979781946407974133876965835485020710602652231195242539448150025590214368443855879371803357476478120520389824712339140626956365024179827753406056512415701247187290518003600267224617619921352095254550161400637976169583011208514273154031538555567348860840844408411825899628995329125920635139807180612640483325274110271897234426316933782818378519678241204630170315799600348519187523632171839107103606096718399703526386711381638237937940408308205198597258690734445629471193615388692246850352736748283916189252881187743644711009303794196757260224721752036022708353442352559466710015863183491654937961292616807504144751128880705193681350240180487709323652451347828110151993075222417010821841371947746840471175275650614653408196847542204760403696780320132282443026835881129871311287255598490665579589869628673220771734335381277927651795477703238802379525862195499514006477288668351136674202395172989451702617651510940703423729556661230258770939215890689495322044596915765583418082982958299865893203941421021903546810160348512801682846961224583791265484426664655298817707320870469399176978861240200395811984187285055619191262564642238282590734298969739989322667012253801052636754827804053052705041501462366464060689747643294424401261440762606764191836671192166529385818200230591968212013015615418913006957300249834624820908637707829642135752757997370248516087693786685129683773341624600807852750171532979120935158783397172820376022080675577264712384887389550742520687084799027615358046440566922979649207361029813537521626226087750182234262891295895496682996920224139021035176764058389571861157183371044752602254103317477891456575686285803715142238956642118863589747045234547316696246536286839708466310416551619420386143831056712818487644658865825571743289203014635878990853513119294727772316863948484446832486200285726408441858)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25475914766627096899847914417197570,696982703574227489305465605738508566008323,28558900509164714169720504127623684,3783299521304960605267365433862,2416735828444972180940004954631,114097164808,115168154121,3119720129029576518541408604683,4594210436187886095,2416716485631858346873209000469,2416709232076940659095744844311,195868859424670205243167256,227305210955793596409877017,27585315141253940271372237661835803,276871759909884336914338333,30830530399284500837703066202313250,1709716202168250777424907123517152506122789,116242879014,25475914766626949163759140548284967,250275687062285475521106475,30830530399284500837764638585557549,2416735831249039425124409578032,30551285345448515605043,309522350535497500080345652,309522350517419321306485301,2535602251470738844645879747126,2416692306967892101700038824604,309522055369566930322854558,2050262054896643601977649828514,1393962083753946948153055914503689797898917,3763492480676610742045980365651,2466271564641623431916009689940,3080101211478870072072065389405,1355847134209301495222580916983264408015721,2515725091521159483890588390285,301053966065349217121375127,3783299521305122734856098255769,1792746345404554734455266415514,3783299521305122776637540635549,3783299521305122741453168022430,102283252639,3773352469772257303686535320480,85080734143396498347589266646191608742,309521759464795296782259122,460609887939227939716797363,115169989556,3773388737842498116878146016181,1393962081968728435298657111584056987849658,680641837828544599656069614922436250604475,1127143485079035823939151205428726810055621,250274358230067252455969737,25475914764209097614608468057953227,1393962081968728435299837721245564141507535,5076008400910140925876515814427851349253197838401411781624,16795697236111733224310114855851006,137590351758227318573548425710425215999]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1578949556402243331975491618485071518021376158176823748035035737051124974109278808022947573594628347290556573841830652616468303460871320285787343996413988213090029234325668968373238356244108165221264363643102223435902846258708903723825234261657223244442870515770615466745663142173538513085643716953243724570636882291347065111728469305938481384003869727277011075790558686011599738058662926322696223942069193510001424660213926115242859632968736056928971640534370226418726633509631260349487194779044298038713341401575808718203061871255253281778925898619739162253046628834061919265784362072517887659817521484996091376234412177713906210146931298383666954869210054366082822575376457528046234445901654028180897448856107643143391592283269179767448135567386620146846082692224225890629613431025898569165100090062174819833460228426120494411927119074394004654226799624229835127827237720281880094121244268660756345741021691530304611220243703549185820981153182512459598895252867658853795609562420148871150399053020110598838035884300264585612662343686255724626799455391777837222792436875813559115978807947203713552228249461963960962584858290296579686255040432349029253626894148333754851911506975054579561831310242035799439833634346442347825316819730043942528145580855349218614449788113768454442887648701149140046704490460343089604197876610750175091201033882288061262062062196299202164497478990685687387186122267165371983645812804540207156897075034097123648909979326173887560163186108115446820273953531367879182288698259840208819385653722250487209407508109999224198953160052125098028309913416504753998468948183298580717528812378693911167684886631365023585633378632406797834717097893679174894612196318197125111529519265661881776813200187408977675502707765272594995443418570532337319508020812031060965302387444365280034917794704105131338512210974898923851332682675295533009067591695247319919886677776332627869692676920863029205354035635548110117217758196619762043532299954612603079066860333239267212625117731449351830935684603690193213133223382152167774882971712859301214162490533988263801514558874602362276148410291714386237375603898624155631848543097289296380719360400512642727160694262255569630275642418939647357578577957711881618369661801525159802821590503467889019110605999018912084206785936036161454759023501691429158713435191846670318950596505032650039288431364612400481224336599728111148643348291693337828512817513615790798897411382156431446567927592522362913644327796445260436714766523786230827053730931037299263087315809797451992773254183940726441575446231769410628333837391827051234798070054145702600268658330908820815346880467664804384101932966536670621414623376777457957432951848368556379173206277733501745027199966661636212912118735906720823823866000310453809166776418748740949792910527952265058334881219938655438503856818787639271427724671573507924833093862424929329613050446718055451994344116575856740546538794329708272568864682204645173671662320692010313090841426669100289917981009064989977653010067599630083834240)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [23041728506161468258095874416710716,84566578512,85080734083956028483959120700346537298,3367345621852282965716307154264,170161386959073295324543104441413211573,36749283285420354082234,3763492480381408725488492254652,3109780340941191465814249510333,22717170333585490824875045145941438,3763492480381300654490599134655,309521760167611944681117121,3763492480381408776077034001858,374776154674522877107836356,114094020038,113020540359,110873253320,461828554846790343225611722,37339633152170875229644,25151356598887265412911167240443341,309522645737434884140307918,116241765840,4159633293247878345022501787089,295005647150034184015812050,23041728506159402222755220095014355,2535607095586795566837647447508,25475944477188039748974511996179925,696981373615926283982748220930853237167575,111949288920,3624823851101936661010415195609,3793201823100090208032274453979,30830530401702795198825277953578460,3783299521305122770042350179805,301057951030489675896198623,224883521943210515346953697,29856974723800339718409370964760034,379620269776376397172643299,37192743713720954689000,275668146031837441188992490,3783299521304906568672933287403,696981374102783361978372380764608531011053,5709682307680071592390374242083761383137514990,116241962479,36749391385007697303026,2476169046524950453928337249779,23909826915584906827253,302267467254038449236809207,33649779844097590302201,35420667275173707650555,26861378024972473800189,166173459780912401258740079934561129983]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 40452820798378059801686059965916506492115504308500298102895622816893846833875505436910940504221519612925411184239489888556606756016083178906450875717968714241801433579995985049552607370146025248368623824277639079202484258731392143256851597103722754490448715109546308354036198635673403084685086294393547475074584139241687771513607700176042710597454764601771351035250768963309869549897857092208217790767716176233777862004602436005119132736115758402524929383071860397432577441397102584848172010825882733517964224584382884166152971623830364922506525716917206883834844715927882324021946511265563255594222504519105247469736071131877777469609130621997463220470575045842674974955821752215484843350817287638802358329738682015708985452363793717248120775997582650532147805300266434272420751056213452060162865529757889641663455154845302762477589406872169307925213724777984181399836060758549229218972915356413426632036317472729043616793482310713813612305457059352392956578317094886244999057032277818712120612785560744996276409207594155244541540441863970042412922266951400987178979649387434525749796589584380202051312843734273295826647750958942492162673016192438394245971018281834434184559854765340941836850649867260206914372243258140953127317293231325045799679047105893419155838962511969193564244317056298119269820602840041046489195685194688318854062016596179268596662836765224674096831558751493446468531723217081329373136162436330005001502042726573179321286047273000886413656124135315699902703557778312752711903118556794220321214414649861825555551254064146091377053948868705819667583202447514073815101798054824358347479060897942131091402212613652956652726313328399039310894630764811847779193267165858911187185285564209195108482423645096992349490940015865311187015835595751826549855635877696467658106107556113776503677234994082343023955121438001476216574760622423469647693567154925710355849287399963032618770601129189734835021048457756144982368587453865792329268690178424344994458054899099688355033630836462545972437192669662522089547606316514351127813792648438803482364376890718824419271099001239119001376848739039905361065852574517065436466618776391290230396104914042621900455723506176115833653418405056886018603588987056693706053852011715477776830980260458340763655102197281154307952761804412138009960571645549531766046972093794032598674817430105667239492588253803869856954210552058094830483074686772672867967251389958445156120525715756991576146735685009512237740166036775359772093976699180064251310889441401833929100233300808631850864186008854207670807218307613579224860224363017800146524011374430124383453374147511019682786507162524088415409619523583555345675556285731630564101608237525026380034892061483489856742067011626623250979270212914176780287295340529132421142385786573662261963966628715631755887866032223952621876714362082797867944932486045992609846704386660806842120684565470337988054005055548412481165168199756966837194326323526988676809168451596052676588241720136647918271883028873420995090088515286076280)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20284846164662158320711406885869056,23909718829193849738754,2270441056083287990353557031297974744520202,34684040540910610683404,33059484033738884519438,1361288325845743537990507529104133618472471,23041728536384761322409794609124888,3793203041324257920268679124505,23909772878986988361242,32321614270791040505372,696981373615698460698393135481845781009955,3763492480381300700669818607140,696982703574187872805471228394173193688613,304684727102000548824913447,307094610216265481500694058,224887063195659512342091307,307104350097061633353291309,3109852876342722328979213030959,285338963446067922303620657,37191554706249824998963,34240472037204135482933,102822352439,3793203037191682791817545258552,270826244341085788651361849,3773395996563116707419159270972,3763492480676610709047746139709,37486702611429177890367,27451565702741574981185,27452034081501404436035,470287197922664710911759941,459410703171527897864083015,10385851581424081578169382155884108,4129922732009881286858633025102,253900722036519262069841353059519665745,276872497779647279658538580,2416724951802412891149093475925,93547211812674656426984905646045329074402520929878,208706970219438945517326738501703472727,766340586893992893533438285513484063319549217799607897,766340586893987445692172983023520330901714525100119642,766338759615527368489974011869836506640269448076793435,11419337390775324566684120441866410335379068508,93547211812674656183665328342757071192913166407261,93547211867119834485406912969224800893528232105566,11419337375489121663807928019429119427475347039,93547211829011533677294870309148091415967494772320,766338759124829293058957126900209415347797625481139809,6277859094680102643987153882836980568587529162252197041766,391706724409732243803739755,93547211812674656427182989350662795828869690758765,3763492480381408751883483223663,188758245818256041771140290495912908401,32174472690159508330098,30108185147923100735091,32173968282603196323444,27451601799733551109750,34535655966782998517367,33945288098829181195896,34535439789602838222457,27451890065298370401914,34535655962384952006267,31584104822205959607932,29517529023204852635261,30108185121534821668478,31584104822205691008639,309522645737445879256585856,309522350517419322648663681,36750112020318482077314,31436639013189729228419,406215605132538870822868612,360275537912893099765470853,340930363327552033328273030,336094070185633119124133511,319167042423459685991585416,423142632894712303955416714,766338759927683349443175895897126669832077250876610189,305885389230775280165754511,301051014243997462827767440,3763491271455481050856539723409,3109856503562975099229216085650,10385831787687244639828752843970201,493257378863210619048629914,4090272371908672979719595071132,4090296559280619463344416560798,4209126711137056274081923864224,115168220835,4248757717651027156438692468389,113023030950,4169524721794883800937960511144,116242486953,104430671530,104432899755,105504937644,475123491568991181428037294,106579531440,109799380657,109800494770,93547211834452727991163557744096905020499125180083,93547211834452727991163557744096905020499124917940,93547211834452727991163557744096905020499124459189,93547211834452727991163557744096905020500467455670,93547211834452727991163557744096905020499120461495,93547211834452727991163557744096905020499124721336,93547211834452727991163557744096905024900124579513,93547211834452727991163557744096905020499120330426,93547211834452727991163557744096905020499124524731,93547211834452727991163557744096905020499122689724,766338759347858529763914716345877403077341367405516478,766338759347836747704261011098980488300869819367560895,766338759347836747703611865039641845981996219018647233,30255578934535570724547,34682797512225863112388,1393962081968589772715925433178968121906887,1393962081968589772715925343082782560589514,2416677798529620899475105158860,34683229879785960838861,766338758901653039751036522736423169586069268264851153,93547211812674656183665328342757071192915583112917,766338758901756492901415663809410143100658540700374743,4576066273292424921,34240472021809630516955,220051213280179667255105244,421299188359190154210207648919231863262072867806048038727285479136,3070293205454462146271476520673,302267467019820483630143203,99064256228,696973397598874853089400212353379520747237,3070244848421623515705372251879,2416739461273719753907621893866,27156778182317086840556,51428123584992669724129879514193721628178035655497285783983854,1049896470536797712518548264690,2476164203885642158507327035123,162184639830051325739460439622682810103,2812866950717532497529962895096,766338758901653039751036502929382541019984869878798073,93547211779986943328983956574420477475312679393019,34978161647371867461372,3109912123005168592740819736317,411048357058066173695497983,166173297343346817027320409715485775616,28485213877015359723270,11419337375489121663811554796887963314999465735,3763492480381300674281539540746,3109856503120181183861853427467,11419337375489121693518488962278246025054328588,93547211850792928230293718902686307104645712811790,27585225980556892053241344731944719,37783490024808610928401,4209129124560900398920000542482,309522350535433726526887699,3109858921414632362678089488149,93547211829011533677294870309148091415967494772503,256315593253331624262571803,3109856503562993133419739551517,3783299521305176813237878626078,28042438110221288937248,168822178809387606603971444087015479077,2535609511666448367960056043302,14929656121781454110424799922886441,4248723863004630468084084709162,309522645683378489909810988,3763492480381156550297638573869,270825064307981805053515567,461828554846816746537981745,29856974740725743986936139279144754,123626479682905264308842688850356737844,696981373615817302942164531988236096935734,304684728399169200084916025,766338759660123407721726311541954429236993152155588412,2535534550296422617535426107198,2287990063768852693607158781760,4209143638755366494642367698753,34481304692310739782954165007095618,6277847120962875704225844118802760432326140529769793656650,34093618750726335108940,6277859095046013380105638101137624309932107400772158592846,3892234614885201898028365322064,766338759793944212464818295332922365939505213015791443,85080896125315515197526168269056841561,1562661709797213443431865141551856916338529,20284687688992545070144558971295587,309522350517465500525959013,6277847112922341701640490788539257054017263312011317352294,85080734083981415483268999769270228840,309521760167550372834744170,304682366206947704148236140,85080571794990405781694210867874371441,93547211872570335099166563464205848781354386528115,94767126388,25556767106472755577960190534162293,222466703393909317098968951,93547211829008210039189951892287310231127395080056,2535534551182010465858578978681,2535602251470738844645611313019,23204334450932379557535878146889597,23203690676168195185877944975693695,93547211888909205623146762149007695369654019233664,93547211780000236501397542482871487743392370333569,696982703330798934589699265315005591984002,93547211899790265996642083484598259965108919932811,67798741600669224645452894423341995917,309522350535433719547336591,24339485792427016597706669793253265,93547211829008210039388035596904776985594564908946,11419337390110710697537426591094055394747815830,80808417175,2822654423304230979103673423768,309521760167585557207357337,28484673341697928468379,766338759615527368490217400785080326685356815092225948,4288337944261762636880856684445,3466348180898894686956422928287,577178715886279451109385750502753301632929,3773352469772257303688146196386,83086161844304760256977487909752543142,19797493857452180447155474391046058,421300193063266741867323064146028153481968868042880409150006663167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 71813387644923470176814543881965310369531356349272343318058425817873875946491173911793796314696690395545151136718154001811709269371045282175727604692118397045135642553233468220594400861454986058582909592899888715122205040419074943438949947874664454273192331414025236329654360898653353266643523257681259171906919581161051289567143749948680479288194508146564885941773468794407982544501938779805169148991577056384959090656396792397800114792977032381716024799754680760257365534215878164248449872637415792197940945295649637920690511538809839574036120212458583672173450331054009636370789109374202091055974776471472856999420089469385101034426553863533833504731039849403042859457107825566634257105268854967161079956446230193257593750188372778028054878509776528635424200796094956166648073858273872409136789299810854328822522018534955569228588097224812797799645638642613539694436962406168116784833799454945782400052182102652863494345470527981312661007237228841438682194075222609600452184601116623368106457449962736898300279234609994558058049270383092648973429536204852698421020209780075328723522999622782145386578334536694148951978787885924227057472823556449089949497536162899442206287282320324904826785065400733101661701588950475066887987877301255920247372119166854774929984831968536112201529763919659397350849522702778937511270466094341341976717524130291164036250353516935465206107382032488045891304765472521306146450865382586350383121760151046041253189416863723849407647068698746634452378625282673151790541798439780899328571461134239381322815247949016765139395098976364294708943171579288507396784955812608636545857205803921228186232358952160303325898538552524515467687981219534342078294190119579886672183472905227237724895709749609001057834642537985879547417987266690271508486413989873661979851531557600273628358753317613745693737642865521204847067742753406240600186620569060861807556655606170193010046973198715367793232786383163861781760187921980082437841498900023898438632185902678325349714726487361797638279350332564823096144627786333453092931538792887041054650025064780830042896248025164134298453811060894809828939249877143217879621465389749487182688138725837560028143367706629007041229911574405817289051825343798394619892462333099574502213413889975013265522403537669805832336211485990687764276209883210661737303385010157404820505348844192496864123080496536868032695447257334803624273768663084218202030689153440398446746730188603258444402100393418302806196792327193389725121010998181841593492045732950338779801412479415294680625249650507070669279947315019189252792816649125793289692897574757927006398065226352083957297517406623758116022122277186456728241113857981811071963429148433295510837245942798076020498037977791157056665641048495902895844836947844278076250516792179905037003666036641939485879420796738604959490967492899364333351704622532294079825346841849634559431365912788714166571284150068303990294435519154448279806534107727465222012906382366227059919739701983389819422601878177130969126573352862683877462326568611367087705373187777971607903802338030545689369898527599747900122567855349065762788885329125805153840218131734469760247089099689320871579044535916396608684118362310756808466346795961172217139378915745199381708732939877029464377814641216297852036397235770040032368823992832937966769709075060503927702133317906513859098917635426910860017540127368717852001100361701497096031879009406047672992521121229826270155392386277041328049313814643099783270305016262049206879135088354214787677729051977727284315615863577027603622766186898359671207644622459613601214306670204811427527235688729236184948403695755502347157374823767208637665307939898688296598541056997872390283063072194591902844626209662276921093479084195131252037596)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [276872497851704879334332510,309522645683402684265076978,309522350535497504375314771,6277859095046013380098989446090384022486368800665812965727,11419337375486687418088860705880249088809867621,305894981537693609132595558,305885979526585640750291303,766338758901653039751036473210358527101716712351734120,295005647150023188899535210,301058097577522590191425899,23041778062448813709110373809428844,549962108707949380422198944963818795702645,579285906007988436431581652728403278976458865303760303301979675007,23041728536384761556596974963693952,93547211899800235206610470353645038518061022517635,93547211888897904670074667828452333060389739895176,11419337388781482503668806100723493867297642889,11419337381470728734838993731502351702118570379,93547211780000237961820165628620305647387199871375,11419337390776054971114339444794685217057216912,93547211905231460148350531711475969978875206900113,309522350373304133230172562,91545704851,615300976753017211059428764651775691266453,3783451845220452324605416937881,17363565088512509717354553282828699,170161387176995477069626962895728023971,3070166259093691409269766527396,374785747035484401603123621,295005647204103770776639910,166172485720110228386743467371007908265,6277847112923456798790779485404386320899866565560129165739,36749301299813494135213,766338759793895211805604362096576601606709431970765232,309521760131528181208062385,284125314881608709078587826,227304768017763046341253556,3367337155682124784364033808822,766340221518589003995540058558907263385669090862012856,305894981753872993953126841,2416692306525116194132773706170,51428123608938643524029079799757866805824784819133256443304379,34978125583382422362556,4129908220029492986305797822909,288967806633961536579770814,281709381649664939238496704,33507511276721658901699567054592449,33059375901157869918659,270830671523630291931273668,33060384775652712028614,30831481242416236046875731857119687,275662981718265472001907144,27894846130026611874250,3109856503120181183866148919755,475123491568997776618756557,253908023169185270478725872963636599247,10304702158946406833337084407159248,85080734004727865674042408792043952593,411053226980487224038824404,23123185018779166221138430469642716,22717170333585490806856248589949405,33797912333214169733599,766338758901653039751036502929382541020009063698012641,33797822254624552360419,276871759909884331276016101,295005647150023189973277159,362693684952237913229597161,227305210955804590183979498,227305210955804592599898603,247857539806734889492552173,276871759855814746395253230,227305210955813388692920816,3981529557882280435,5709682301696517132684382637595283649372756473,37192960029470452226555,35422018535405181606397,766338759303267928402513909490425330668208663902231038,680645826161727554313344410589044968659455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4421933365413721936449345533024483259948063924412803892186396751206953208739522223649218484862064032774902891583946419513012491129582210806191342832675952243022765581116428351311784526050081725884779809913057058597043464874842557905803815637865341210839715242432034293940038762432085085749512451248217806364296041821312109806845646971628733843278573373934649832917073396518906631961253199794353787725982403399990574962360660913792624460285485969591102052110461156832991827700814665890494418285972187674658942554475929506096893876783910977331584544463567763579306642800334262918500034941655227435774007939904476024399400497868810183510000097270376436456712397482915895811212477974074590234416907334490280974587942884162513073982464526471159292237773044366660000040389786292236513800996649238208550515949354057045596051397308963660213624631012957439492911395821644094255724183604276270391965908045337737161895288826281063704244910667166465679078924903906821772241579377293778631922390972765728204586119365101393248792104438415136839488346081882138272018824975271720136257683238920450787009832860635881166622084586734396815766304258317023499495278367202331658618019266630255792491551822628285254496270347059523437035197508629472149611406794525801517826321773522203409194759491201679500213489923481261141150810352329279817964890161087798627348762485408762126744149248712379284988128303500905658183080344694648079712956056976719587747128900324857935292137912337398182249222160266809010878377985020615304084546038436461813013095436301039293685483297216122975602973309473729148519262265688122893694401635054470507684776164691273781957286163010579850773379509052823904167293891915126341408251566708278178714137525224671423997733809590612620052548989951983935628715516061892760217399814080356407499422625367436094512179284037094656478069972851790539054639102969107516929720790051482187975729670420250996392567481947000980554322334522438361225110195979185861789377653049989543394976859857047267286489911509003987275469446946610513746282161422631502849945060323590118881382661923259249179778322576670096274411916236211313351166779505494054041249231230273892011105983851115517783728441479383461825982221437639767825226211859393827770181232965878595620546865648490716228033258576927800899971631770932755705825528821077328320841248702315511829158300009685613573212538532113061546275216910537635825081585189517897092922923248933981827816976402983897503308322076005036148040482561012777023169999910341964314628646110144945508490758951583216336888977786661153956476694263002714649167409921645291810023746086540539567715099884314109538602682943206415597867278331025901805173958914226040869332496780103376610420656497427137162214785867667746332119422619795293652106970086244572141627752846139057532350100147648651745539720553947670637311641852056320696249663856740628391771566065810476528734044922114892898474644073266390725843199685337208445135140895398051038580371036351144683151017435398838724777584925081761173309811542277123783837547992187306993037073328208363305176082255194794499365565667724738771688296553010161577369028715135110958)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26861720371111921392128,35421856282648058960385,93547211779986943328983944483686343633750012336644,37783526058003408853509,37783489989615380240902,766338758901653039751036473210358526921561732680915463,47815762257045511870984,27156868263103848159753,442483380261466868974721546,459410703171512495842433547,379621155166037737070303756,295004614078322860752017933,93547390322088730923821730351045570051286781336082,11419337375488310119797086698186769585437612563,2535609513289851920638067120660,93547211823563691843936385236446019107883820718613,93547211872564352680551523975171962578058443168282,411053227052551430178740765,3109852876490368361153159928350,6277847120231232594391664371405547641167491652604908116511,3367348035571725408464978876960,23041778053986333224013949181925921,20608176124192823071773857920719394,15091123008167146522075523541244451,85080896363065285472934564519535352356,85080896432395979681468193672747457061,166172891338591740477356867314714221094,85080734083947566003203784101304637991,85080734083962073113039159651401112104,166173297363152648434486575964558793258,70456386216586847059251190246918003243,128617809089700860333219428829049656055407378111024,305892915610443749014706737,37339633152170874706484,766340221518605328906654994906525464682587081396918840,19797493857452180447151076344535612,3763491271455138750896580500029,93547390322082082268794304358226235263695759284798,3783299521305122785448399149631,2535607095586705494857716996672,3109858921414614328486222699073,2080014525801965732132583763304575209904706,461847149182795861154798149,6277847112923278392830520549663536535989815796556691085894,3070244840157428127491186432583,766340586893992893533681674428727883364636584815041097,766340221518588995353042730433112264949008484008139338,430393531643407235837729356,19797890041790804217986280237177423,34536502762275232356944,51428123579002704995784107940083604615227388896041914168121938,2337464144601003531920529037907,461828554846755158048348758,2416716486369800167415628995159,14929656121781454110374215408589401,766338758901761937419286398828453367642973451129854555,6277859094679968839517958163793516954374955647324975929949,3783299521305050719057461844575,2535602251470702789458702375520,2505823989943959364494886541922,3783298310312817347042902776422,1393962081968787856420542809837252146043497,3773388737547332177506926926442,51428123596961636490885373452347869365881166199065533777058413,3763488852275622205095306238574,23041778062448813961316353404705391,3763488851832612035582506211953,1238011374025863440584814303861,309522350535400735809116793,3763488851832612105955277445755,379621450331966117467986556,309522645737445878182713982,295005647258153567937763967,309522645737434879845341824,766340221518567217283588120463498604635989153344756357,93547390322082082268764587752211404050205460306570,32322569069099636365963,20771653705707346338470061759666829,309522645665377289028508308,2535609513290770771524779252373,309521760077484977357626006,84416120086088964778120943507185506968,93547211888897906292756570221413943734783317318306,6277859094679968861298024137962447011311152486941648362148,18499350300040024702915830128712358,6277847120962340426451381994465809859466849103212393470632,766340952447857178537335379433530642832130863930743484,3451292827882945178497734662662998933592457932933770148752010817510086,766340952447857189172051959913184603315574472469912269,85080896155026076140375294866635922127,10385851605610567035968202602879810,3793203037191682791815397776271,11419337386123351337675060856222881561049177044,1916639120953312580038828773390231022869463,138853762559043608472432178979772355539964218153949,165507384855247134843630638817909513183,7578507910348078121757959482670930722347935373677644956985590997219584252260082041098661449804863779614432255]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20783267034586863904504387997622193688405212777945827294189272083429533067454348612619267478226072134996767266459268812423107966567639642851397148865303846924651081069580795092847870115932685748736997997887067420603437396534876365752329754763227426683175120924317996609355057939905533068344129710870306826569814856057549989149585714441221505277769598575328723223506924852287984161653298982248789581992189207873423406322052877445512420451774926884398225347557744717280461858137876793522879216221965407218496932227169354166388461229733429447514465210828072719250957118690547429794961974273019672322953241729800253304469983260051913942044779826913104177908904053389585076442258581945323223606233150085422476992956272108765425141636870038683542937479285784329963958835801867366172795618608715353570805343159646492526826213366080590759207255269010338700852065717914097306343030443168458741345338773083240606851805512408281450042493362370343817172507061505965372135622858322636724720759094554854459326503021280042476196293963796633382602350360563362602307829480701263590817414424710482041913160510520267793127120846433560149935209888663653509127794088930929193835618360571735150430970116366657661851966316027168916891254263396098914559359802909507628012258862544623511520300236781945567015866506973443649450621112524446488498738865871940877856512530600395776816078888217270375767993674546921098627373363463284482922575805506568896403246050376934583658499815419314741657118030914772016499599702791256891548503677108006506504443009630922126939256109268733962237314699006655656657435417561298444435488991704789555029023461284350735557422523222609631941471821138990137515125698286661585862011956752462514258890895514871897185495496588878065299888135920133605512127748119120021780146221861155229777989431327109184827904305990813566711236265441491127769101727820174893658086657160785177741687651849158631498091302238892865333872653285874397099471242113260906288767957186732535896630883230884457597221518957626602256144617453822129181126692902727370742182806150417129365931332385368050226882830138484569152586572248520062542895123162841114352412706149851863718692498868340654257071672014999492806611434161559895165844045808643728521576451307573432186727472269196551840570561865951464084407827473936852707823357915442175140782674739429453644773357454417159912577542410437606017215767528054459253718649062186093550759684680648634148182214934095534259005082876736696391355816352434640264357281615711564448120255500334318981829033974334299789071089927255684592051679340725242510869467903978723829941403470982477032191358166105240721768214726359157440028800935457579907205246694359573762689634532956192086549193220184908253836406896711016463881806924250015824028731118603536812359449542398233194860372469181792149610214700268501989677826800396242879911965382595664693510130271153731181629550691534849031841386091949060834833975620564698927888484672622002198123584937448772954659310824181250119790165644741625657199788273786879413205969637935279974479979222188217706020773282027054568409817516171987866517245924810760585333947842834158442235741647540833422033456543117997020315163023006578)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3080149578991026745310465465489,1393962082293415348802426650084599288437978,766340952447862637679229393916854755099464546982436062,2535602259293131206179828702431,257529684737870812538510560,2535534550739288608089818242274,276871759909884336914472166,2535602251470738844647222156520,233350430349677100989062377,6277865081356719887477342408403268287009576721597014940912,6277865081356719887477342408403268287009576721597014940914,2535609512109170225729085283571,1393966071762472687780312526587237726493942,2535602251470486610076297370894,766338759303262483884643164571489602391447556417854788,421300393955117051146276940532586175297509839358561220326455188815,227304768089831635495460233,1393962081968589772715925415164569608101262,2535607087173963251170957303184,2535534551181866324276317560209,1980937409302029025061523037586,11419337386787640509991432291367783276877127060,4288357287075164736513544494485,257528946850100063522168232,1393962081968589778760702231305493233900996,6277859094680414919758135444427924133812585757883891031494,309513494981306429488537034,766338759793851635057576217212591264628795393760927189,60266454518806814855479390461737343897875137209303094761201120,26046958313626171970333243934291429474555600532667833409875301298155821451561228672511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 23151994458986760982672530542847827613707290993072103806471688386124369723163680853787498238832989917540938348863333306232036118515239752635112139919779037285738512433795402014052289116482370854725688904730552860464590121806721982302905683429763144764296938278388571116210781225295726768218391490027415070003117722061628005598424640760199765319793715277583178332578797348982272030933651465644467814795919132903839116467311374866199620944954595720521792160300090750260699101190741245816452015649005075868241678819094924843778711499145415698474576704000738522175184944140184598446633517208182497006325905962893002720958439430230472813735026207838480879158185288324524393897855985258247910161029941824222698431379335612920530531717099717246191428460545136596245615674955596918306700066894444706640071464546868545881898053272519595641856602475311034973596874819635855489085702077850290395044480127674122990399694900988172660904626686215642764002746359210507185322589006002475749240225674786361284304084603009917842928558782062424262173413715654827650998468493918468535951227350105177604156066428927899194678906640247073310383607280743539137096298001423842351804457608405214605045863390518521915744450613979100725132836085464752221738458604383333896196485906057301308372843680699112029566869840023460508190679711010254019264996930838656578293928571719314316713395497584110305675596905622296991664923362580969184009971029264356162625774526848454474302661760253505086896031260341360018910523744611083157814986165812443513306847843130253993269052855316388414824525179952577076419254280690043561197471877581657393140213129367699143874764112256918410764036853292619755540216686414947412549848439072742267593294650314576303039613524994427050038588989349124828836701684643141481227820696566369842605169112272877052869220487168912211296917471199350548759512667776686234510117990933264454283481485159907961986538485287688910347345810588852817705033994657789953548437948639569706481433238225706233786211341441984084268804541539885944979980607607122785507248882600300728551023817350824676056619105959303252831697272489351064951787416161023879659177086952504327730915468027389494709354526714396378456242406356938015409957598911994780957137094532952645021568822647556681464990694001090921678424027470232199005320917604866409443248196576644768962451365680880418627984980512685597718783621106502963477783258673215508282889289509694542731788987493764440971695911938245126763593110524850151638120567565699876081258338378620715139560428575386541284715184400389303147474626523899535872651615703273857006710059369525622663185042187419045975267268686415413227173993649995654688193042534836370349536407201763119143234378315724513448310061058110986124604353552570582520838982457761539329321318396238739385501415776728291127678454407112045951817213521284799356803162869148476745293374434140455268544729858635816502994294347960420830954613312698108783100524)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350427345129734839861,51428123573018221434041229278783502810347969378303865123970727,696982703574227486886433140666165929942696,287750321236831144302321321,6277859095046013363765435833885337776244351590924058238641,4090275999424091667344141688500,307093872184388361979371193,2515751687741274713592860450490,45749042318667342388926,34683914569881133915839,3783299521305122741461758975681,421299188113954945787806262804933734660281745291989829586050490062,128627310138254399668458335252754284172585120603855,696982703330798934589404045295049543491287,421299188113898071816920273218670760354435489431077241619229056728,1224294086692538860124117917742288672134179157440601817,421299188113898071816920273218671084912603229705232003930727259866,318456518312537983417031632709406021350940753851814093849787884676561175256795,421299188113898071816920273218671085031459982062996172863386623708,56377825827973983313629,295006385145924310243319527,411048357058066157857316587,5709682301696517112872505862614483629014392558,2436557382677474330519436304111,85080896283817785163665322033730821884,29665643473728565223165,664292329748109851069134687919590429302526,2466271563903627561578576092927,2466271563903627561579649998592,5709682289068607466861098061079554309782970118,642511599809138600658772494793726065516295,31732093114755835895560,411052931922660649335398153,664292329748109851069134687923989281120010,93547390322093383221806971511823971276067688980245,11419337375489121693522115739737089912578449174,11419359170177009295876160793718464076565126935,3763492480381300654490329718552,26714002281350650699549,28558900509164714169720502517014303,1897362866601243853750148134772234920814670930863091845452066315056529442150227758,252580904543996712395385896879654739762,2535602251470738844645074444083,3763492480381408787072150282036,2535602251470702782861632610105,28558900523671824005078462306885434,85080734143368687593267697174912048956,85080734143368687593267697176254226237,4107749086650343232,270831410996936424983109441,309521760167611957566512962,93547211823567680420349760126738799803922980740938,11419359170176035552048299542160312823836516171,11419359170177414944068233827126943021590847308,11419359170176928166237746187036768287559982925,309521760077484979773546319,309522645665370691153436496,31436620998791220076369,27747164064665387048786,28485033816619727232851,309521760167592156693438292,309513495017302269079625557,295004613916182279050862422,1822467788303400159957789876055,2535602254864903716616667275096,766340952447857178535712756954677566349088486248882009,10385831759876785952599403114962778,34724099332255402363421858569461595,253908023169185266345754480522927447900,23193218696742657095261228835840912402170638596849106693016194060181555329678677581661,37339687182169042689887,26861305925578472136545,6277859094679522791928269106679223438252254515071003074403,153549960592523462425419621,295005499630151183516180328,309522645665370678268043115,2069085621009909281962577903452367049596783,37488107906035926081396,766338759169430783456018373183280852019219330268864375,307102579209641568996368249,309522645611318701143826300,18499419642818473251706704196444030,3451282949029053004324210878207358181200342829467773018066913144807295,1328590646215151304936327138660667898011520,309522350535431527503634305,3109852884902137712962876284802,11419337378812272535281937053944940915195060101,307090182042825723286003590,93547211850786281603368603990338886181624998731655,309522645665344290794282888,180784176036588914836150370941794525066,766340586893992893533681704139288826213763182394023824,295005647204103772118818708,11419337386787640509993850290797173095684579234,680645826161727560357973454610199220723619,166173459780896683451999504693614682020,70455412472758985807693058785398693797,295006385127916516320354214,309521760131525973862293416,766338759793878878250369475147937398014878313519194025,295005499630151179220852651,2069085621009077348776968584234575009324973,295005499630151179220656048,298640689669089370341253041,696981374102595161235098221051679571746740,766338759793895211803981680194183639996035038393343927,309522645665350890280361912,290175256407680137651756986,379621155166037741365796795,270822407454413240618852284,290175256371651340632727486,3070244840157410102094338924479,307098446670588099741786049,27451854001304628010947,168831428420178650098380066081845190596,5149771113618835515425079985055082340222779902516951755305293755359177,696981374102783342633197723359360650715082,85080734054267234994841383487504129995,24340010752750362258767647353642957,6277865080991121361781670680567331412575001881503204581326,421299188604425367748846221721611747279726934814036119657967198159,15254075620891415865506705872920529,83085918475215905487503445102160289748,10304702155318891306556471733886933,19797731541939723078021076520542166,257528946796050267701944280,3451282949029053004324210878207342892806503889852253429726310981312474,680636519618447659082907559281480765579227,1257898212318335824243342090204,51428270755453715199569494950351230648367321701360019341254633,305894243776030252389769195,307104350853677382245064686,170161549465921206695674212041587204084,2535607087174017294367827959797,3783299521305122776650426032119,2080014525801965701908995551081076813111289,5709682303027043301730011855023843929941483516,766338758901653039751036473210358526921568329210011645,93547211872564351057869621582210351903664865746942,2515713000344213686165983666175]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 126235084680380361097273275771047418693666446517190797274741673541630956592257089629439497417977595751968202070297586502148596090226713979082059312133907743083439041920637970320087731827130066015312398912474308546147956172835598402881936025443648854500462620701656904552019534698082759446711865843246851798100495955600073006899450810362026981647862258326819325834298519410548286036354726200551462404865973981764166592145632324418102271077806285219196021204148079539797129114975210869643895114366771885189463839644985295124020567499515309755508746546161815896193626287419414903061006261293820482007791562846655034515398687668585795535450523980176098298875269628989713711232553499937931793213614963643908404870564821400772622918764460117997307977677811843073414857743387291105948104439716796105454827432679650512175344838676515925310932703633670289594890031953950057703565548050283780643770582075284641035114384552904361461537513313495852738084523322531478177726630590460118601231494583293629210740930627419473264860777363482270633781248892013014058979389008969180824747191882282025274118081115506971229740445758703041899109299436681299255684729220057230227261700916596174695793466380145372366797091806563149571953663928896409985268042163078301158397330103871871884528417409409236478785412282296176043971907651863301619178510395413116304815445169676527813964023676339115845291628373936134233750445190053675046549945569572313269106824486418838993920868650342798778393337888719589606694738374897974253046203763501722103893968831227498631117453485742758519192346532451636837402415312095937505507702964604246106401878809387112201584937098413569562251446040177519700184200675986035435522910362352337355229058082585037618737791001158531640186317837330453775917119981711894672158605409075004607474114799072003177092187524951152627634522986431035335639127798382221061911903631541375832611867752471780499407164698777402290308478732300528348348694999393297269681420047710432688552860467820038884968221305617033085510584356460473247156222286625912641046859961705604282583342029132009273279573901718446164367493781584634652263612284607123586960582408923271494922127260195967909680919129494344938186998190055647943246887304552616220869287096484451298232010849375685432673639172586594169301155771094337263632497351296690674221878278277567207964854730554509318370475443688485495788355727763481549131849545198440256530087513482656429538023033574786829597533665624851708550488055866746922616664936726392622547808562131228307439731359607661708238242034436205371266755593936995064417520812015702747767747942652902082038734764007310373954470772742895755845792748811316660735262739741689074640134209039626987742117593834422553640024863120249955149931494973893420542732308463050461775282507760077613863860738444928256277959094383939060035478651717310993671205806377641377342217846968022508393411078753508330650227840452385810875111551729760882284074005763844716700739956090986669411204346160574362856700612066607792752425204859124983016947117415143064985182940354466649430708473415920240004680427773914832527067202833660926286662521990989923698238699144707440815594887588231075820272516645535938222072725806979431103329030280086621699880148840647469732189320213229670151831242421258826131710462079922893352254071957633586476378152348452051280517970699122362328163760942379460671965180551841830666196899766594295133532023321023223284940572733864677429798151016957116)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307093872112330767941443584,11419359170176035433192757438957887151164039169,290168910637725959495098371,37339579102378276298757,2535609513881156649479596548102,25476925075622780022012931720257544,252573928345834637301749856926650245129,37488324114027913453579,309522350373271147880816653,2535609513881066520301169188879,766340221563206829940380081563350277705153102710972434,37191446432922193010708,37191987073785223618582,19797543379890193064615737263202328,11419359170176035433202429731192757485074063389,379619974628471217819820062,85080734143383199721626390246577938464,51428148143835996924606777547526566258473274874365483764621346,85080896313541645766305691673683796004,2971186667128732985183248457766,295006385127909914686824487,20528096412480901878443316937007162,36454045257665012637755,1822467786679834455706182000704,309513494981273472060661827,36749283285416058593349,301050276248127125394169926,162183666115914681584691928581572010055,696982703574227463913890872693261050290248,20771653671854029188350882309873742,4103816290599479792122311665905450514641461330,3080108465919231488579311444053,23204007592447390921342438517284951,309521760167556972321349721,2535607095586705448666953326687,93547479546857565739222748651398872915003620663392,93547211807230138475120254234024083038525962002532,421299389594283534720021059331602135359755114078767078379443003498,11419359170176035433198802215846123056518865004,85080896432393559910628975008767975541,27585225986601521151314490605478009,2535609512110053032422932193402,6277865082452846115475519596996608371661769464904723669128,46406870004512274889861704378807484451432675549335,500954137036049502311660617508715479310490,766340952269423994358114067034753807350180455165141196,11419337375486687418088860853454201671503978761,696982703330798934589404045295049274859787,2535534550886862547480253866252,10385851581424081560102206551400782,642517583201160738647703952827387229184337,696982703006072392492839293779185393869143,11419364614693906168208172853005673445578908020,295006385127916516319830389,11419370061872261462613481455866779465536840059,231612340970130409795154442997576926315541155394628480866524776336678937043324,11419370059212832004521608009240625854827930017,421300393955117050415570739691085389359783771232361397509135999396,170161549465921206990894181413121466792,309522645665315703492354534,2783033087606305017447221699048,11419337375486687418088860853454201676872688109,523483327700178608860340718,11419337375488310119797086698240836971561099759,11419337375486687418088860853454201679020171765,93547390322082082268794298313154235162404526105084,309513494963285467736613374,25476410058709282041891598115971583]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2966697348140374564577907172308568286511036402703931045846592386132365394764290032866792986119226387905469065910705082402139809236270351065913657963639977272625050987111630628734959927295283249710894210126261069505478866822344770868991529836167766756381786807434228518722031891437152630323021250522835969879157774983037220287269120969270293279105026553067996642257040271808469775284122894722720101140752767221438811743037895531845459322953827594837804794825297954272145034854923167203501192390828702013084393257740803133435825061053629268774473663850324839947233195258221384189727307024516089434037169409468923951257526241790441733156904117940270368567298855087762492296152984522600630097747377902805703184304349004762241261223954799756560381656609996791066029526280312489768563553633312546413754779175014922958405128527664265454898620302491276610848025147060455206147779126752395133650126353615394875508986757677982742709331628066205601304253190263723385204577361919838430971208143079581592823332107714263589168581169228041234725205005660528750494253040357213687864292407651438174009703900369068322556741392495310797991518336886050638688615445374556457824463849430514655455777300399420155457386639276327755107878864022949918359096871130210284195259253575868114643056193605524672871393598534717347586150036889850357344247020351803519085547231525152600049918984429455747041362011244126082139927902044580532822038388452279715528321735921131162330958558389725295323477926703590114319574023855822233482779896922192341904694456700771061216253453969181839894763130211405576320469535673628062841312129987622150446908772455842848211752956200860918453050122585183354181568096760850234147245830445248844047583922126312153046566314676489705889483956313656166853743671476990534439283911379200297795773357496645021021178624343111525925333547122255372926902421105767303514805484187098640245221281743693847653123855240659095470887955400772318705233678998695327127934840176958400337547496135703100693781274423795488309022282916463834946529122036219898885793288172596728915310055201490524006156846576860322257598976610271352455950730056449284506029640798139412711651084928096383589121155319209668125744241282084200740572836857084141983209402754807686951495837158382654080656619437164560919108129257982625790589816496978418086895645975369600181512283050142400327398620193345115222215235867539491089732878956540660782194069482097706729050913625345310183884969353396667251565078972314008512655947679206503555983810182516774079312634655731564876693639995730479042497507753367181811168993977425016812441298484045986543245416210149413333830991044451102559686102358611280219146955379328811683172775429473474034314594144513440882211704248868463293299606968681985839228379872069859013970259665676945262528794118586369373844982092446445875625477398947374416173229144014579960248645402879028895571230275783704478575599065475303977138783917785411251721141283001262215075739129184020053711509052263083687990456808880450723783251568942761421527124365827992659741396120980272467984998204624)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393962081968589772715925397150171099701804,1267801728500530170732697526830,2535609505025620501427032957487,309522645665328900048003634,309522645737366702875648563,6277862087835768200669901279190116281985643071821790257728,766340952269402226259167776976093361136092252856066626,766340952447857189172051771733000300221958387637887557,190089907822038057467945038040731001417,528174730681709599561269216942865997505103,11419337386123026512105019131804102454997951091,85080734083981415483359071761817641588,93547390322082082268764587752211331968421894431354,2535607087174017287769415787131,2535609505025548417440689431164,11419359170176035433198802215846109859426509465,459410260233473144847770531,2535602254864993797405307184036,170161386959056368739736980356780499877,1238035553132983893490362000297,93547211779986943328983944483686343618352285983661,3486193911581033170746695656367,170160737614932667260011315684309705653,309522350535433721157952439,305894244748919932557599674,93547390322082082268715068939943011551136937649092,11419359170177009295876160793718455277515580357,1916640452210460521723889052336133914797004,766340221518589003995540058558907263385669090859787213,28558900489821458225924685060416462,190097777941736474731517006786389812182,1897362868479044648150793104858311681221144249620768716536038883826933419705017321,231612230528695719355941300259739418254679337462826139569903326417098181157882,2535534549853682736550853288955,1764262153878697288212826769068114394389099094815617510745301460910129741669631106807855784959]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 859276904704727721217802950103538931046145366012662750480705833258769070618176505361569987426208253506828791091783825745542190866530671185324408490841332016136471576389355379342663555894223298870529111971083364130990254296405728376604483819349769382067038035803364669988327233406098723422357345795335261762729744987143739032423268110976312052275436206993964661620696580327110301095384147263299678924476406946662334305339861378221950941667925985226774551341623982786231216736994726823139910926862373793401831179123691263024531490542938533415783896706437440364865794027913249627109531451050595251473961706542101651056257602509547901057142431139215999228690939332118775467241590595312082603575821672034775405724591065957716876603624841615738008727015103515293521042396137084904432091807843862933679190436684884677855065805490985999031901801839946642296650332070583452134907131780454889872868458053667930117921755848289456121358734988289466500227513828157753941966143672209363390632206525058244196554161593445643656866044984475536946935366849550629430404574883924216500189551423347887752246835476484270476966709029699984777444519117344347865318061401351751241364445807704848153522668143928231867304369929949156674791416390430233208613682547644675795313155404298534599107813476643012953832145058449029734066125014916840131267596678060208691071283895792860793272482692417611165694214656334983079901660423768097663551108559967520490006204456085385830759697234572704236973140301744779901295662394996744875569034448697627145628148551442816384352025581215877757344634867361233446557791950950962041226547751313067178844417246457962449551886689932006635988452613999994405064216406898326177670946427668900191120656494474014977254232187507952024398051324569832068658050911679856242629004864077621169410072592462768301148796540073171480054878132136356673706630483869301621299468010064221982566470055582989406930433474491664216565482687471904791861485558039851292021479393081075195096711349861653089496783169735418886066976969666932743814235041632124419960077346183084717808983902680368005441267189117096796084021816072350895109257496706935904337740063816170131088181424811994284864594007097537273736935759479995431522847479834024822605078645297652744585552283727103464570852906576748440603463868205812159826662861883928968084804544269066551321640663583569723543017133781918218421361985296630200495191585509205450978290281148868408678555696277771856806417566243217912381010168325851031859472516388107099017651009578618452436093161231166361791592914311319735323565471450586817659792154641630386513532879091567504397811150267554139761894210948389093734558422516988100505757003313244603009829234026569021516020516546841245015252110060336476143799040122952862551587479335695387169085411736657963546579320687229110744788355239815164771331755102066649352183460219229151323617033889424188716861453047928084380276888456814687597033699365919279256)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766338759481695668062728681839502572895741317495629080,93547390322082082268774497317302503239928301692263,1393962081968589772715925343082765109077497,170161386652041195105590246787642795515,1897362868478936757351273611932184208377282552817078264142336718960097978088891903]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 408152291534030115174519203679933239334813581718488954977121663157912588837397525478005706526336738941730681600949430210845291904744890584310140485457571776094549967148847772025104385896807475123939320746425389589321091676129519319055554366103361924457886866546665378080301094705433693569899983556258302296003981132544666070422527903324195179995841684434330795108315170505610054179625516194231197893953481512660235154373684468531317782262470481386167252455709703089803903624492581709335583484693466389498116449800105535012829662114331515618441657858564726270991384149844797003550402178369136312848530987384360217263997925966375224343677538186496408943625344965318912183744611848748686501441378283839246744855789249246303990440491329140850772138121801556281348658760692596020174683241173727274841374679445528488810746104115183511503831729950749878582858190963734758874330643747586434437914837769758492673243432117008989005246125366244161904232726098177665032146542373621713272150758428345470224289916625387568052257755435121211325387911306651956412793206044843419699251358968080577292243198204416064058915307432970053310564632290795648733233092270869374002699911744151414725454218893701747378240431367801464947208064327439923334228233761696535805283918978194083622750542691949053857104724599274752066768235101676718944252288724024534519000689779546005277350501500770051319380854682387818491421039050344525741840366467081496535456722470129612225645684463779882561615540076560123223612667789508730811072856238544207576600009897917461806747064701887370623330738188647540814866177863814724078747386655372798960038791594809383884455573516171866551279002554471630486145413661438552674698007205819189486848538958524488458948677408395207100372499062769075399176577201489969178627251668390590537577913854691305371587910521033836057388909591615678388460645390532849328409812080881286056556372160624675838578402208669502537131521383048911970508911170342370977155677061580382577171707083051630806406645167696306587005808668912307832139002187369681073151483264038144182303699754505925829106946587838908516076113446582139254032330308120992744326420159375291421745869302188158741476283158626563695304231800106736161001791354379904014344461389556232674945529044082494444843148507759550838364728163487678245627434913555360250993403659100808336802931583514629950085305779117659713099221820971823265070582486051915509342986074435277700308592108774489753477472617653680426088750239419280033907457241231316083953899429640560659305407836385435142029467884442551350186442648049574018839030494524251382548213130305419795662442262164960927642596191805814928011047833530642917833309679215051863127527786397860114277855868163352157592244648652850199145134124473852642487723098781285967695006338409206253011363157337360883773338111592052)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [290177175950145438522713661,11419337375486687487420758084308907716821526078,1393962081968589781178553870534751584396863,1393962081968589772715925343098179478234688,11419337375486687418088860410660286309510555201,6277847112922341734308263600641566773146441540415736129091,37192960029470448068164,34535655960183509001797,93547211850786279574909751670409695534039935886918,11419337375486687418088860410660297311337719367,11419337386787640509991432291511922655548024392,11419337375486687418088861591432075207983375946,93547211850786279574909751669524251818501877409355,93547211850786279574909751669229031840330760463948,11419359170176035552048299542160304024786970189,93547390322082082268784400837616786275527468394062,93547390322082082268784394792839898052820280419919,11419359170176035433201220067485339117772219985,1393962081968589772715925487222163647112787,11419359170177414944068233827126934222541301332,11419359170176928166237746187036759488510436949,93547211779986943491253139341356879150996107175511,1393962081968589778760702231305493234984536,166172891338591740477356867312026035801,51428123584992669724129879514193721628178035583428695015433818,35421856179289668888157,166172485720110228386743445378624300640,35422018535405177448033,766338759124829279101657522966519716611498324692182626,766340586893905750671043395677222362733335852828993123,6277859094679522791928269106679223438252254506271953528420,11419337375486687418088860410534183326289634917,1393962081968589772715925343098179478234726,93547211888897904670114281909709627382963692250727,2831203454192218883698880473125111377218095531841931969362328376487006265829926504,1393962081968589772715925343098179478234729,11419337375486687477511192993137647208755504746,766338759793851635057495087574176657947112799164835435,1393962081968589772715925343098179478234732,11419337375486687497325487324411564545189226093,34977837320018503050862,15253956775020424180203468629649008,766340221563206829940380081563350277705153098412369523,93547390322082082268774497317302503233328275433076,15659694097567212688447393966237479,6277847112922341701640490788499575262582722757280783279954,142142453567805795482726438842069057723901466126163,6277847112922341701640490788499580098876369083750225684308,421299188113898071816920273218670679353552510907612393150089406294,4745371912606626501933211575588673671349000243124575821307120987416408,6277847112922341701640490788499580100647508830770256160601,28272909918446002211423935514274759900788529677119757853686673788392744795,51428123549059823219838900539388560132513940333522259768944476,51428123549059823219838900539388401696742716971821191634495325,51428123549059823219838900539388629513984066687044099242501982,35421009621313155245920,34805526110133196975949032622040932,309522645737382096039225190,696982702843813119293798148591810379392871,85080896363045947382709650666074056554,11419364614693906168208172852951606052204062571,3109777922941762106782305396588,4090275999424091673941211457389,118758427370511348791467481518608529259854708221806,3109834742898240070094595467120,93547211779999571887429360585877884966452022880122,93547211888897906536145485465233988822150332753788,93547211779999571887379841774495206425288824727493,10304583307029900516083011270191047,93547211899786941953096960219635820097982371080177,15543196624007204422789557642681550990925939503417515921421627725171614720499387246591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 27827017602933095739493330263897030369213321728213365501607795708574456840301052855667511198913310387318073035015820722494194815842408237177304005425240623912371124409672378722247846095584465786920136731377879071145288293030922213610263867904923624929991701258450686320071905478065332055567550799039709788153144503641721076543423414790026164589660855247835514086320241201813633838060905042272710514545298750147165310560035192851558097488713608122395223645900649138481482501978509026466962030402286144226393467883959091077167507001062789261603311741289741124636083631570122009240231929866661775880424134756099754810959629695564521404059229830172395704247592447357041421051787976203545342308146144797167928038549662272151753307381992001663277393491873826174136565650221436475484692053259546641521953108503276596290379734848788059064508872486618794670754961032426572245695236026137347710863897427913709659694149365559503769085602969609799426785687101759589433415211927235232274656284159726855597082113446105861291296539881616599347102972872925004165463944120579614749356041142367028024329869588218583081024487820024350615769551656524388665329010748732579708268511288946807389063161109596407175965721037347063513968910105096804369213385159930544518300448076756275233520528076230769547188164638637970157072197504324907839454094904162668163336354119238028460228134055467607703300152143861217364629229834657937392618274165317073832741309059631133210941120543342352436781163731067216166948288925034294393588199101504180427795827065430781932648845123597294151745954502005847000264525721710088662942367191484236486760164046794830557095050421906526541968306528134335977481665882927102922689928204949819342536082122180505992412722223777670451678957667618690393219217974279861564406944653408153763619236132117569790260521484939981987112248065514147682808927623431560733369509538477439291092094367797235096553093879404119535877603116538311718657617105752387649946625567239353845411374908329127180284248434607545097252592665123156982261581028629418341087894873157458837348141933263898568661058986335805176445346077921051043085613012824529370877396111388991872183154729685309419242152913242903757931181845430119317745578360989191243101988757239314238837433871418103701157127727727315716894512769422755340478305547152393078992426095190876169096833554573540459500962838534452523284106856166478256046293076891870783879873417656090076056178944636603505976068419749760964355219365700307172465745477855668076003049561471500474301645723713219377378497776375897497977211924284211030591393388811170644142167738748356978496930744713328047600232169821764848545229510324267711554182833420090501939309964979003016537565810310616139178632848633224605961296876044384879294810182185078456170711269332241024548267898534386480727139742525853221829163823126511385729229952619257453033662805011745908411412046925213177440006170594788859810599730828170115596724341286074898964253369544368440663287347712831416721134098507602918691385537851991966721908071239093744389852783507137698186409373138812591194145794596968568756615717566646421297751021030637174812033627256994639461556153978733228)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419337375488228990158672091505073788646205460,766340221518605328908764395209821109201635516823775253,301050276248127121098680343,51428123549059823219838900539388342275622750167277435288168472,83085512609118574784933910580807903258,22718447887706033319299944486152219,309522350427393520863946782,51428123549059823219838900539388560153067745302311609254946848,4576211425201858595,208709404108663928418359182877047793703,37783454024602115385384,11419337386787640509991432291475893858532632624,10304702158944044785323150825924657,270826244899602522196092978,92084595040054586729189921534781527564351666399286,309521760167592153471821880,38874086708073484303836869227222414715691009991676525128147928530958460986,93547211812674656183665328342757071192913166837819,93547211812674656183665328342757071192913166379068,93547211812674656183665328342757071192914509375549,93547211812674656183665328342757071192913166510142,766338759169430783456586369788701778280952743350577216,766338759169430783456586369783865927212344663994017857,34683752310534458976323,34093528557769791252549,766340221518496434561556277526863551355646236972951622,309522645665344293210204231,37339579102378276825160,309522645737445873887750217,37783489987423336540234,11419337375486687477511192993299796586550143052,11419359170176035433198802215846109859422840909,379611415068972046080714830,2416692307115411973704077092943,2535602256783509215467315275856,20609305227072589123330794281412692,30831778362528642248748757804820565,20771673518789209801711445318346838,85080734143383198392686074647542278232,64474454428919628852693996208845957209,696981374102783355931824569079836967970906,680641837260637130753822843051913214601307,51428123549059823219838900539713593774419867671874680664926300,51428123549059823219838900539388778089759994818734556547950714,6277847115481352409182499563339224750872775060348819613820,20771693325835151030095669661706374,51428221703618304733331099985110884849007431296318332809816216,11419359170173520364886720912175449936215812258,421299992196023193442079979986603957241271551044963540531882141977,766340221518496417945313844756013740940723171427658013,93547211779986943328983952947347870726247949936926,11419337386787640509993850290797162097615350049,20771713132870466933893437303073062,11419337386787640509997477363421951954233796903,1393966071680818095083151674498977835165995,766338758901653039751036473210358526921541921068067149,3451282949029053004324210878229166164126746581921418695113933223340410,766338758901778270972898603871071799075534173865027966,2816295222592486481994267772061276418857592229730685708283028538604962351026710925,766338758901653045068029704839143467864288692742695403,10142076414380894640993520912738799,3451282953047158265687223141536555469328987682045059182459353510488575]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4381116406918284081634400724651573227472192149589359900001155444617703797090840555901218292061968943623465985141851212657395150543882921315073378819735980599978058303623936999620354592447508034703373953058941145000532376180493710352513841380195861147347670943798221493452591982113822730676570940622166122374225030279850136558444500273303598401298948510710419670069994764363729346048825430837621592250440482479299514883055256092909707316300323257614796154440375371851477802999926512151177417184162543961029481818366485763510339604745588274271892364000622766923831786813166408339576340083374650000015962759688116282518328469107567040025734310381551428341521428113523831124366636879676935511072542262746155321415212542048017979282375144093903244193883643685948996207561689545908649474108139118030058201155880654231350864257534081299180937443802730287692597551078429763273187629019188473226384181012762322215181059872142675651570787894253917977336099669086215416517785398071130950475277848005427508467910631101255395941383682049446250972605473455991738662658624756033922768824573373155199187793682242648656550647197025871993019127536953437319202628178663164173766701030832985679958397898088869411070889286542421279152152309505320151252304141847439168887804230121123323011169087224966456359594514729305836225735707960212060174006462039231996815298221550941214502060242602471813842411826028900150548498333321045312139608564969790520728146092220675176364470797076100704899562680851461053531306529055945082118961652265424429109370509195548708063071279277617468268091171929851629398661225834419191283200515087034036561782507824272727823854547957425455892403002642458095369597399139585972008844813731091209458064913847398480219625764895916048476971402669492832151220949435530798408157559139303791393736987253035031105989643404830847023541889745274155875776316500846980272639372801089526907153198686920324858076492688926715712610202059097007872270916684365597432261040095913991930908399578513228507835929769111390228364013923403226302832450877871217228147431826906778538538918791405432510053265817922501960053140481248169924601151734958153773360520225880088401365784361717795299035654079075164875689381584847594835921882871694435494474924354005398305749206244929965685382807127519714455371844679133136948431075926140731907320973908448507689320126409784210255559817801524708642952360009567977429682932840461937989900699821736790421001762555046721798943241228258238646532973715975565261773183187154766449117153585011538020731786444803535690005698221329460076115732604878595985050549557466903311338424370124987894636680342647829436953056292410373670215946590207793897492954464628728309456076175962218115070649808327488414229699241186406186809956915855307856051354955213030197118429829737096273915474932487170324007422873804947371406263944910243295821821809148374582144284649730055116269758088492220116196622384038796322850232625712552247687910918688538423050920447479854885538004191259181006760927771394249995500869328360421291103900279214634285178340036101803261)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [691536856231860154286297341609638661761538,93547211779986943328983944483686343631550185352121,4326823742584786023537666192282773117016517569,93547211779986943328983944483686343618352286149581,11419370061872261442801602319918978960580357077,51428270743471957304822693712153308132816099172645203896347645,2218584417930354284949636295678,1897362866601526951291306267617872564803161217731458445491821958091198771810970623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 16813744466744834207718625017235013599958190441048950505171952101929538162410087183774185971732766202284715932977094009174241641876677880176903704591613479649155204636384664256253631736742364249382451592567488857640217603456635217940313752425239428272830773559220309430352338358084875629848625008806675352350305051764552089458689076913540027126786116059245864414145476548628941995007551098549554834502650213093410603793569756480268128674565794712580050663576590973034792750806139160032251858863430781360395085403942546384821648607655677769590944366918484693762299862465891441499151078600745858888132262000627723155239799193891944836768112460453704302934523220511081012713352168074066225524855397969337046047569345618449936507971227181090634228091810607663833832222028200898449917368312440250807103988108948431262597531315230841639869159487814377451653325765887894985545132448184885516571749425574108550315371328562250082829670001754905062994958437122884878433725902579190552207814567796645293732768981095484951175978725034944414404743689335515753556086568096975296878925625303471802584646682173495486115165341105297843628808360040666027765562964667606869783647686604130910735606449502287258745811867200121866639097099958145269959324859560642493180261881993274014674240155807546900345080933273563808823088896656347160267730079522639835729578276421036564572900141271870320116981343421129556718251230436346594489753158112455661429416526836482950400458364568949276593492749050618227201751805658076626023911691632807521541801178010314299937276611147854355401069281470682479350879747253601498277457469990600134984644302507406368097397775093125491049718520966677088272663123653973333844211446535240270399883208041286678275559711810994942227591284633014705124426752372239030196428646614376834912988545319110061235307284771045443692741097301283701552521557559122235719569611850375848221492457554090863378632097686122468065455544576515080997392503800081583894424519576711387786869402621148931337918685890953941882615211623588682962145148746944135716894738706593759493926231475960710758158741179120177130230653093545696184847413338377198955319176350769742637145156181854928487019844690224422886560155760681352258983401758701690150138621201540291586270807851899000546914530707389856077500555748077742525288973059336603702125143947761791445056842214430538313772517934518419044779464606876894292090666819673918407164221136298503943176007526661285637296071623268017562156263856372529155026012709012743605929708031846764616936824069312203393925900300619765782384405907229717848169755535714121554149100760238339536340391668066781364691409748651735185667283357341040509639757672953599131718063791864420598124786712516396311728940135222195229139119263469387451517079322984353832436242535170700)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [528176726389724579388730586103256936229898,11419337375486687418088860410606243117474655434,2535609505025620494827547569356,309521760167585556402056397,499301269460948690666630350,766338758901653042409573713269311131166338465263955198,4103816290599479792122311665905450514641628415,85080896194686101006411829217623584002,64474454428924465145944010310200110340,85080896363045946349223546603904478477,309521760131561158234909966,104510035373382395821664052612957919237990045494550,85080896402656397139494066352808701208,421299188113898073278466577381500486554482853196664471589951548702,85080734004733910303086432145050840354,11419337386788614451940479583725704714811878694,309521760077517965122776360,309521760077478384851758378,309521759609104021457644844,11419337379476886741170084026215462792103669039,1393962083834878487144057671126270792903986,345595289227533966719431082320817249759504730272712275111294379212581940178228,766338759927656106248922254958761116814414613866032439,1393962081968589772715925343098179481578808,11419337390775324497353433612787041795154980156,2535602258555153288664225197380,23041778044314926414897535674625350,11419337382135342772358832732433704226135158087,93547211812674656427192892870977078871068884381000,11419337375486687418088860410660286313000217930,93547211888897904670114281909709465229186512268624,93547211888909205623146764567007124748474757459285,93547211888897904670114284327708894608007249931608,1393962081968787856421428271593579946650969,27452034149688306281820,11419337386788370983784980891626690525067685224,1393964742453129325341650661114027082460521,93547211888897904670114284327708894608007250226541,93547390322095378443311524362021369908749325479290,93547390322093383221806971511823845151087251959188,11419359170176035680794063627839852614295891350,93547390322095377063800648885633200861679015308772,93547390322082082268715068939943011540116049767923,3451292827882945178497734171959483637489620809653874777958890624265727]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 29758780340590204195756282965181166325478700270233785653426354493910861704687199349375342149891043557985614711753467930484741937010540790568221986739914891277111165032616903518550464145228079932240002620381215111197090613001774841940810826573889987263034900041489854385875841553584166670702946628571381652331415172486296305761583260535426556941327790840548690748057109957767683508678876106594478754850572854379978565032393983751388778918396777991531233338316536654514834359546802641179957869966515695356222936253922800951425654769566808065588429861284699574529114930780858907611678593826178165842219783616993934836289098953105119634696425378067093045385706675519007197184849432851649494047917360628975621055805950440462825490593868369577912350763344093933925442283273795371024602468651005324850252522284318524144760525069296204168048244309471946583474190683172447956523759819009887656712669742981111815218617831191704270065286784443209943545211337868274713374698221252488961020800810515444537713517630474357421107763770362202345410321883301304608243823603249832850159950712583281039944634767769940676235843084742459277183654506797541111118048602285639055878246962182267410689827531361483558438812752871519258455824783007353874405458375787465752032671892924412019919042896202212442342321855099985941921121095127975116599268719607275437826030087662869743706195551744694645898320242592444294904897371452525680112976468793168658551933909961720519151823820556229805165005184653861778942032833886243897891753047715003883700642048314367258116583059320153792999238588005370255062946036987347640298506578355300005507815356619151200112747185902987820762530264127299127469083538670511059388268711110882047755537538005597058103778303587117259296577213161079556031545582987976622715134700341189726597427226858607943971737733125193424259779369946876616940883322262120106304307476745847899473960627367879135789382598305875397281507682948826961323674386215117366978644462012885068721820233860305330043964355939433625488584792285438113806251583553957910923304178357305274592852623506271794560119574930732196249742750680142970164398691547867411972654216198722986190694030495802200403792329634877584027306618572826954242905083286757596239402495599919960525870679164645610263278934257564164449524316277093322166914262420752394550182256521919911878124921713104194152262010043662908119338375638225478993725660827666033751435215539438346262717225241469708937957120925646292914154212090421056262603459398680308673866509507328077947430873550732456760199261520333363761186747804850664219280344431703318226760346013704845418872531998221110216476690686788180119706872149731440515859380896177727381270652897428408687392523989508516142083667083250682430793306155484904244145390982070007323150202251277536644799840861918305767935049967174123324561109279769685883500090815914701496853634187800211370219571066726669293605644227414245259723070966301329158657254718750484514165194886089901361523720582728008)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419359170176035433192757438957887150892002903,157530394208510958271350639159535906396,696981374102783342633197795423546388786781,12750215706919901289882457379028346459157338937164129243793620650262365885361299645889897250303587,8544962699011977930109504133793997803080150002968514514135868079751780799705213253982071049236087,500954137036069310561805299013702625373817,4209129131350365186308995198587,85080896402675740247773828800002207358,25476925075623961496402958776446591,11419337379476886770872180864995767709277662848,1393962082699063566264525601990033166773893,304684728327076422745992847,170161386959078131027821562958112042640,11419337388781482503676059803431331204734693009,9456506970121574787337265120356641258624954005,170161386959056368739736980356785417889,1393962083266971009777706830434067350564569,170161386959080548879460792216461455066,1393962081968787856420542809837252143099618,1393962081968787856421280697640990270238468,10385831768342660890769587916549929,11419364614693906168208172852951606052207374209,11419364616689776709868339903929930033297043330,167497819305048084817698669675062669193,140912934652882389667612260199467593611,25475914766627096899858909533482893,93547211779986943653512416170570206441203425521550,1372170053591882136320180748812267599703961,1897362866601243853750148134772245151460100080497494733136696967702070455616221107,11419337375486687418088860410534172323388075961,1393962083348100672372453235941716033220538,11419337388782862014544282488892540938678480827,33059411727627567542205,277152800152191964793673475789429551038,1393964742453297722664579324600455837724623,83085512609118574784699723400453337040,148890736813886204884583397168866176980,1393962081968589772715925343082783631093721,10304702158945668765415752420274138,1393962083348100648192313512129856354791405,421300193136901374252610047487007915942609999090313802621154996221,1219695633581194545358282367304011451641855]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 206717384088855241432844306425747734727699686339108692543226526119729653717772973073727466090719413068123337467457068242228531824107388599854625834148585606628168636579989868466642004718035132914610771250226213683267355883996294267765692118841870227088699651846929218905102062035863902541158440566710475938240483047270664708916340007868255529477360652712645070464815645850522130393888103860672942570231029340166775961211552331182818764010041275723559554866407964797133727754246090224965664274094093809301623829226621230915348867455491507539453063989295712955649154222110570277051977751759852395726432536813662012202815376118053729108701517505551168879780427555916220992606854768495684320836671767666295762854056088515223392201641826359316559188551194197805298985719959236560396690952142979793160208246749624537615796238199696904485824648028462736865340229098180653947550526506095689951869458495886600291736002188723377224926481952846023034859176802850330318324957001273665789149655675808020272579103974118277845730336307154326968804197710207280292541757559481453156598084261243062925882658367573996247767193945511084316783065049568971734941673884377529116208088265693522609921641226323791625047500776122245418506119674300435380366265626319321791487559454234996736501937629197915674857764657555844260593734870251557694176319403946908958758281686164656364666109670100427092704993296278283997108667887940294587705233780783392738712225238528785437849853178673422683201408439853647997363467431057359088057605342490910101284599495103758283217589324185876413417400043412768894087535404325289690915576061053579518712020921774585322484073926421326337701371930209239717102094785130853413281381116673424968502805061176984351275767597795421893213398624776766667672085421756825418970300644234702578458690552272620267863822520292614428625487911741759054193015340581686390137166182958205201339770322106406933251797540097581262486718319107219547437076775533571303477994306469011145156028671920286454077449323778899885838587947896275035487996187029754003868168251838390072193377090149657471162318831296948804281088288959482456298578408389226071321060169051679948334996181917299359317511771467515494599456976212605984832515876486487515030435204528220294050133370664795230772528718015548179377722954457652354174675914985693526418802329531521279740338933064282636447431819479974817700555328357494860018922839982981994927660785080210715825404032534951006049382239932625795006515786256264821759295845130750185998645697668831393354798894932463852361560056590004198579964293552457232173378427803533166182096263066782255713656237433808722723714867989352754431181963865312745551416877926831366101176558704598146456416617998010917496506885775653064299748728799041571384451388427912351684895065860871175260031293899355853315295583820497056642660186839347055607261944756086056659460278728611121484282923832975072502896076256836362180533730706863719291788243300137909025958436379035162843562758247649843072086978284523738524153)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161387127453692406288270523664117845,6277862087835054484258769128779615580987534325896111206491,1897367392822466997400303543673131258397650561876769561791628492873959678824919161,4697642923237931100428044026038019707561611818180286614390965983239684970969842854807300533324034734861922542,11330150702989952705340759739331250743233917174,15543218857899798034991665045450551593931826431130254697414585607341045670074131591454,28272977364398047779691295283491024179910826029811667914104518260257370409,15543196603197389703842754769736777173719159275408361996640455529464019395841372598600,2248734769240925425828576018896990676398412,51428221703621958665846738337190142841785291490521272195952979,51428197183685995742179271248566567857713834161554783593181529,170161387008611448634891764133348192607,170161387186874814291986523718822080966,6277847112923189189851055655166746844885398072098898588106,1393966072005861603024132571674604741931467,170161386959056368739736980356781715937,93547211779986943815771693001259615700219279618559]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 264894515704560173593091016433683662846583736364798774480065729053576676107844194930071957019358630433193469731307496658155666064951262162851107581136753269356134436103698096237933911108911391299872291571238853562863778327704659918298212424465788094508485337543111335588885258307863945542756264772905146469789491033796036766877831845974773673587261577144534181450203660539636884527346390394785093291574139477431415372708275243636900216955924421517002975865232578230485292543907183502107063889351195576335877371175227736340195253411282425010171158901984048870585366023992881368627448831495374057987640317858152809579338758848904312205193742376343925595488558195665660314346195499542120815626156671507769803102847817545529127306474173738538338337086220962795806700386076620701105334390504114995313284331626767177483053984800943886925968181235961994280994212444853373040431008971771846397468203445842460865874105774835477676419871589349442736156062129204792775300009996843264525700424976050288353950515890754273646105746719191063599106944070836057681686629263692641389478647172850849520970292468310359645910411862875889572456769198258284568587778007180366116009701655717336298863460311792547831453336486891539948030536037568214845341550220145940508832643605700157158356481543307718750907616288258382556673145983914982055648318873126829557816883659611350066497215314999457816520205064043949469019404487978867148941295444554017099573504743202090099610072229825403802773464383134466991536692031196765343730876656294557014737647012232459155018920845677416246909536287603004593782519832676351560213818674687909691132736106897409044828897318809808705366098790607393211877598373220003564940344293531530959595229899484304213650113187576816734769522270698245911501330049293079217383184255440085515472498860664538998814986800859673617491041440775720209149192130876191331433922436679942174272370422578381631408553164814954086683784737464051806310824382072842840742833423526329150744383321863046630423390499413224828100152391393658820941888038334498329875113460230541725760517230735241626736599003324197295586895833665394168041918873078399216928089102150418194435464037074114194193305058971530842149570170453848117107568282827817362987251192027448266786141374567428071653259102795824491169512448217573925434256886087693478501068498298761401791101209911729160413311514629527789373465881072778786206828613454430970613432035182742968556470152750121618516893989061811889939622834611582949593660526676159900355135560752617836424720098398927719255497173971294361228074221487275686534976360211632500658073062659507762087333906795976887724743814152107922776853344860299493068697459655920350031122264945759868492847621980397690295749887941598315274289039516622181375057006983679414119049267770814662820037912424892600023724328797)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28272977364398047681611587610519146778281977135763475985252440908307542607,170161386959056368739737002349970797257,1154358761000931089820376807230789496124114,421299791328755684062377599601562684684432421090905824749551530713,1393962081968589782387479690162577855165289,1897367392491061852994354303997186975440461751821084963973917890817936594538640259,1393962081968589772715925451193366627693489,418003155650317624902169875837587568004101300512065792171974276025,92815345717145290177642745872265536439532993164224,315254232048581692109141077578802190334949513177478754026354760055062472734578420785704146727110489156551931639673855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 8542648914121741327587489033489417737270499845019911982103429023566861416594875180838714416282331248220322300445908175306689152628070280421022626891328928629827882641374379829057761028024898470074244096449779703553738385838099706760202465626869180123047553244826496171105886298341673608815080761352518864074736694284052424410669689800365294845944269224685605077844861437308253268634678040272314478118922064657436064788924169972646942673368293734703089974358450783210403437899446795932818588732942771071801996979122151851738637648094563758571130473846580123721288575829497303226412365960149450474815940429543832944130743711431614628601747849438459510603903837649163831821448205242446911043500130476290305539039015885048002115245889898840303239105356473671101236156682844511103709428602117466850996214289101903789953237256391249416469918717846114584660759339884821265893835913703597784564400568157077971704263383050275964196107986269609463188882638138740778417858886402334213467634437548277351732410381384785114720907678389649493150197678664518267930007776982030092143270131809155652901567538142453035130746889742226289185237805397455663641644564719420881248908192234925989762220940394091253646725888356063440097561030439789965701649640650312504330221907801578035200276480912484678767806151985466521333257225509088281811730092217020961106238038923392361273577562950563305731103128686258788011479642134384437670782447932258961752571972272982782470942191917766504425342112013400359175802455988688804722339479698112419841665593234334835207087004276914825805960142235908366214264224905506807554863606209147613686774230711899302080105254814677629584727859973190867427707681399684242668172990720259218126217822459596205843276925312355087812105722305291337213476349441067030606419774113682818368856862173597494107391932566703952329615896500781850250121276257844409830458247713147358396211683650626141629530274665171746551111292408441491610297187467629702623368143849296456045277259535658147546293044684397039424988296466549208669606130540679069709143344284334010375162406712514763449949447050947707324627778781121691170691578289036963139770265511333709684821259521378556806832887095639297201860557538713937952403533834044250467159408690005279189431664303544740595379659749665571879651094233413729242831174614235967121509942052080899913250595979395162331196835295147602704160265942887955180986636777857548695375509553184230595869921760711711778229455896991954097401205483915946243094094144580981854586905764837749568205538317331835047899843028964838643566776693042962630946667783834213086871114841243355644242188691438482782143899634889123968781046452269056441487041145098419643113879158344861758232426281024682166285499981058969970198405)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20771653681525435637174924359972218]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 379 s18 13312 (Replay.Compact.unpack 379 13312 824281480624285617289327504003997654399498365908357528827295998850338195789212199550154505669185130960085856119161271056088799867939641739707719691014830627442961464841004948623549113182287105724800578722896464713467820320365202942180691782239540358901996269553930477407983741854208496688405431504112968629347723487067886919966687571937059953280744189499323130073989545768778047381035771377325639317776853809288929229665844256806243228169882173626641037936081712511042243244540698495501111105128967158866270912262481579619514923523838520630280914112215428149929950475096161234975847059475916887949547396844196642341121820799549749594540728338224173686802480569188241015882314800531297695144047622813569609835943360978427439400630127071777186470168670131330449909593766878946953190210341782425216963536324180812745507253905996747147417276240599549855366069000839142340125380965574347028285707403357640257620646334932538114120182305725398185722866967428022647262457840680834467533946703080548569257650748510720029526491168110943009892117521022376475773200654140410878961135849452454223733519637258365292567392264934146782135583898444305753619845173024321700234012722818431964844323785754589926366573390621524833038369776079365377950479633924858446471118766257707243802408232672335920073055987040055378242806022268682944782677600245933141854592124195208482173770062644489405568903437270887131690931691468265988972018772608173076169928011137390009223007820765544515270735890819246200808669900877882170509242993573403831038521362309359815336146241890419239422772576417028644420313093372575519920023954961993494846124962620549145438735432052117284853336270105712526531240003102332421194003624472972508331450299263485462865756609567161575599085364493157174221521428889109004646345995678517505257903030155961584484194702672300697971769227644917860532709333180805742586165268952018510181274340980424277726833318088950058374223194956842588089703516470554608116573576386550640032672616200173221115063353160697253030195662825032253623076)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714961442674880031672316408067803970035872893815614778819006491176992768 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13690
  rw [show get s19 13690 = 116696714961442674880031672316408067803970035872893815614778819006491176992768 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (116696714961442674880031672316408067803970035872893815614778819006491176992768 : Nat).testBit i → i=158 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=224 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714961442674880031672316408067803970035872893815614778819006491176992768 : Nat) < 2^k := lt_of_lt_of_le (show (116696714961442674880031672316408067803970035872893815614778819006491176992768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714961442674880031672316408067803970035872893815614778819006491176992768 : Nat).testBit i.val → i.val=158 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=224 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
