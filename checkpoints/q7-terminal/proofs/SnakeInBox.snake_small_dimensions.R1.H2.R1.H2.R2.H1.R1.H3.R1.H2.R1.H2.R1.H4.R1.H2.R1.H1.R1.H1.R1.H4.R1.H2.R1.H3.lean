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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 37934023614467) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 7379454317793767399558) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 95118293049477))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (leaf 7527046286980775231620))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 46731190509587) (leaf 15944596496389)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 99516071190675)) (.fork (leaf 99516339626131) (leaf 117110136283283))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 99516339626117))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 50031738707987) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 120409073868947))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))) (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 85835946946058649289785356)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572181645) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414157133615890572)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 18144022470673) (leaf 18144022437905)) (.fork (leaf 18143888220177) (leaf 106113677893785))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (.fork (leaf 1335331) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 1351717) (leaf 55528088969251))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188)))) (.fork (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 8486322021408760414342) (leaf 89462576903014139050622984))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)) (.fork (leaf 102816082665643) (leaf 102815948431523))))) (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (.fork (leaf 26941055131685) (leaf 33538393350181)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 130304007577771))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130303739125925) (.fork (leaf 130304007577765) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 105015240155307))))) (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 26941189333009)) (.fork (leaf 62125695688745) (leaf 62125695688721))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337))) (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 132503030849709) (leaf 106114751783057)))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132504104607889))) (.fork (.fork (leaf 8855234388183685070992) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))))) (.fork (.fork (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 103916265447589) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 1515577) (leaf 31339772715033)))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 103916399583387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 95507501207548606221221916) (leaf 106115557187765))) (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 139101174472891) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 139100906021021))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 1564735)))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 34638307647519) (leaf 69823216672815))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 140200686117039)) (.fork (leaf 140200551866543) (leaf 9371806279240076607646)))) (.fork (.fork (.fork (leaf 1581121) (leaf 106115691421873)) (.fork (leaf 106115691421857) (leaf 106115691323553))) (.fork (.fork (leaf 106115557105825) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))) (.fork (.fork (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 55531042054213) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 13490512007))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921869))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 63227757764691)) (.fork (leaf 63227623530515) (leaf 63228026183699))) (.fork (.fork (leaf 8043744303020015894674) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237781) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991)))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 135804116066455))) (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 53332287332377) (leaf 136903762043093))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 52233044189259)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103053766813) (leaf 123709890928845))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298154428528259072156)))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 140202833862871) (leaf 9371950412022486253726))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 123710025212121) (leaf 123710025179345))) (.fork (.fork (leaf 123710025179297) (leaf 123709890961569)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005126304)))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 130307766132901))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003056068993060733092)) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143297191) (leaf 1908841))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273498665) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 57731139051561) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 8855486620552901755048) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))))) (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 1941613)) (.fork (leaf 59930565189677) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 139104396091597))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 8855504637150434525356)) (.fork (leaf 9298226494919463764140) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507057856689) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 114) (leaf 242))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315731)))) (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313715)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732661)))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696187))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178765) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3358995) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3277083))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326235) (.fork (leaf 3375389) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3227943))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))))) (.fork (.fork (.fork (.fork (leaf 3506473) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3326251))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3506479) (leaf 3522863))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (leaf 3359035)))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3326269)) (.fork (leaf 3350935) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3293521)) (.fork (leaf 3375445) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3359067) (leaf 3211615))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3514795) (leaf 3375461)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3424615)) (.fork (leaf 3457387) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3449251))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (leaf 10604306462))))) (.fork (.fork (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14228185172)) (.fork (leaf 15301927012) (leaf 16107233392))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695755)))) (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (leaf 86871082516496)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 125354526933016))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 86871887822876) (leaf 92369446043676)) (.fork (leaf 94568469331996) (leaf 95667980976156)))) (.fork (.fork (.fork (leaf 100066027552796) (leaf 102265050841116)) (.fork (leaf 10469629980) (leaf 13892812828))) (.fork (.fork (leaf 116558702215196) (leaf 125354795368476)) (.fork (leaf 131951865233436) (leaf 138548935098396))))) (.fork (.fork (.fork (.fork (leaf 139648446742556) (leaf 92369580261406)) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 100066832859176))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102265856147496) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 125355869110316))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 100067235512366))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 131955623329876)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 47 (by decide)),⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 53, 45] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 4 (by decide))⟩,⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 0 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 50 2 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,310099059052558,327691245096975,362875617185808,327692318838801,362876690927634,362878838411283,433247582588948,59379265671191,59379802542104,332092513292313,340888606314522,464033908625435,393666775060508,94568470122525,367281180872734,376077273894943,499222576205856,19596021794,23354118179,27649085476,55572729894,57720213543,53959954472,57720410153,62015377450,62015639595,57718050860,62013018157,178140481753135,230917039886384,459649822396465,512426380529715,512428528144436,459649820430389,512430675628086,512426378563639,398961164933269543421546553,55572860986,58794086459,63089053756,55033827389,58794151998,63089119295,63089512512,63086891073,34536232497912903700547,178141553659972,459650896138309,486040249208902,521224621297735,521223547293768,521227842523209,486039173369930,521223545458763,21745864781,25503961167,29798928465,21206896723,56109797461,59867893847,64162861145,55570829403,32174977212080062009436,208930563919965,477245766996062,490440443531359,543217001664608,477245765029985,490439906529378,543216462696547,208932176760932,208931637792869,490441517404262,486042931925095,490440980271208,552014705430633,490440978436202,244119770468459,244119233466476,244119231500397,512434434576494,525629111111791,512434432610416,239722258862194,244120305373299,525630184984692,521231599505525,525629646016630,31947657335,33021399160,31410196601,31409672314,31408623739,33021464700,31947067517,31946543230,31945494655,33020809344,33020285057,33019236482,26577834115,26576785540,22281818245,66311590022,67385331847,65772556424,67385397385,66311000202,66310475915,66309427340,67384217741,67383169166,60940718223,302267762492004626020765840,274909317206161,274909316681874,257312835670163,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,556418656276634,538822175264923,538817880297628,279307900653725,279307900129438,279307899080863,261711418069152,560817778692257,547623101763746,547623101239459,279309511921830,274910926442663,279308974526632,279308972953769,270504289996970,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,552017925607602,552013630640307,218839483159155665702949046,379611858025047785011482808,33945864616760112255163,33946116849130403926206,2416686261896018120986900336831,2505885644570463920013420826816,218841106616742743149580483,27451673835331179581638,275661800586142430563799239,309522645737434884140306632,295005647204103767823323339,23909610725211147210958,2416152784,4026765522,6174249171,10469216468,36780085462,38390698200,40538181850,44833149148,3490025694,4026896608,7248122082,11543089380,37853958374,38390829288,41612054762,45907022060,129757137703149,120959970414830,120959969890543,129756063437040,129756062912753,411265941475570,398071264547059,398071264022772,411265404080373,411265403556086,391704363136410020340699383,33650536567599693697272,394124871286943072905269497,33945864629959086248186,191337842970875,186939257491708,200133397025021,226526510551294,235322603573503,222127925072128,110874169601,26714110299565811962115,37635807919851809476869,257527913381994995692802311,276870726549865660946780425,111947911434,110876397835,114094936332,4209126706414113260082641113357,158197117715687752731464747466059223312,301056917940763964056211731,110339068180,3793203039553154290014651683093,36750364204313750999319,31288614639056880046361,126291426936989628764777006963582243100,2535607094701117628934593089821,84567363871,102284103969,116242747682,102284235043,233350577923612072974618916,110874038565,309521760167592166357209382,1709784646780773366659653855012440492937512,113021522217,3080069778227238724361444069675,83086161844304760700203810415336296750,478750269027835068952154415,37783490022612003590450,113022505268,27747218134252147839286,37783417958417406103865,20771653705709708188292620749050178,8600633083084023788327799076557124,470277161668759962972721477,67797605706495997883648211980384342345,3119739471842978618173023195468,664302963572076130396118206641637491347789,3070244840157428127491185905998,680645826161727554313344698854611398824274,2416744297419774144189433155926,309522645683402684265075031,20771653687573164220604610439745881,680645826161658229671144717559217047867738,24015492190628864552925920927945051,696981374102704108421036125896660724355421,309521760077484981921517919,309521760077451992008266080,170161387157184808187556202357419348325,70456386216624327301416111297609929062,102823268711,28883300220580992939598538756723048,301056475002715806500065642,37783526058004213338478,102286004592,1393962083591499482674106430390532521005430,2535534550296512689528778559870,19797543375053751772243895710323074,83493163396,111950074245,3783299521305122734857978089862,3525801946881099906468214346119,20771653668229170118764887961440648,114095001994,102820712844,102820974990,284125610047548079492993424,309522645665377284733538706,2466266734841771506305476989332,34536232493505190302102,10304078169458791172989369094705561,114094805402,309522645611314291016176027,3525793483219698919142050632092,24339961175909654795021939850645918,24501695552863879513411458949484960,23203690671332491853376231406244258,25475914766626949163754738743677348,25151356598886822673028004585443749,24501695551654658545891650421952934,29856974740725743986936139547644327,3793203039553154298817187156392,696982703330798953933988280747377105998252,309521759789234812412006832,267203895542187012700934580,30830530399284500837764638853992885,37783526084399740719542,252574090882556329508221058759427494334,70456386216624323759461067773664432578,2773248033166826051060619678153,37783526090996810486218,461828554846790351815905740,24177890131257704209623073411109327,116242420176,20771683422311589903897313771753946,2535605886513257809660708524510,138854074883811930721513801549069012697629703705059,70452816175774495827795735522111001062,70457359891139638563532955323616924137,110873776618,115168023019,309522350517465511801360879,2535573241531253194586615353840,75641185027846977629742024993401953686893362745854,130087472816109308461992601534741739686213767533055]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 334089070513999782857423991011866441078023539181029648703523881113299176858985765774410763560916269967614636928867152988909478669801595099409414465106290524522422371150173936323736554233149304011365891457264417527960432276441986053135214317452997775371571874370194181921038458882654837731494660540828053154572721061744890621310297914038042514700079038331294667844918364969318737679886697382666356535747770193818292591446093276558691939633101925057359616731325800202895497321109399137348313757788290922437143423616643621345275159013582973661750255810600420240309718110727274083890258420668373797301969053028755993105985875593380477981563176477694920503962744818067052994542573781720449503275598247914165557911975620345280924263584976409257875896944547569741361473392181005111243726261336948644943199484130441177637757875542449608487811164381137155030247941917808210922848684436495307455652750259441604036276471460636049961731845323042044615478730249650406688138361542085191161945012498248188413744386119242443710996414701243760828114942505103585318537654245311042763211193750968457669907530175415585682643260301458979479928766308439276535437955920858253853406360223852133083024600717286738550455062984707852868294479780590184480736808943794260418328612013865955965130678874022900359147854015166766349622178333880271626519123559062365178048724741250003313894975736162399628447417452553026668038372615088744265634014438502259206685677264110621480520681809436431485736245528655849484323317313158987393480874498966597198021302304928184954055925267310973419723076795930486404280820529095153235274841112634656301630345974841973482418610718564940154846016989115686889370602219080309065636606083622173349252336089282689844538061405530280908466896555197251579823883972302431496623659743213381163731074791857713470973536313021676181156257032620718264546196644352014868692870677929094233805213176795851026578825838717123246539576526150884848183850311493622003826080821389146803883975677928765286689932170977915211987844161971056486701035150344910707018661188696497379769250053830148589739745841316120358538728038962353895026712564660762188482410161025203927149117473538670112051596200737416940748940965688882703759684812293393057505556224518885153626332523641989805637186528980588586124733675977615481664957384296090857657677297840877333407861964736381245596427140011267667653990913039600254008451342383789049176001321755927146940866578775540750473455249748658977435157886097356001571322968934042312435613818409419729965908506319178629376048028528115068912860047632722410586580227089620044176107050920840316756236722219175347169207959340916277455048055243792112913848446454695441324470399716077035492523208308560352551219947972332685906655093075994140698863900741414354226542856934424072020739746126661760543208743316988318989767664162002813304135529769334274566157084004292144772911122483751009974682155659058580472769803764269416527389312349691803316827691851420965269705767002399620735406495192814491142734543228021514701947390178581688496042443938385661697917130847490695017515649184665229341475282002983523918154123992608517403413644223327350987664802135601971723396902066625848258885179301060013089763024172251710112277524667915729437598466319950011675695379146842759275171472544490469406380900143594321637815260098046907663906827744307950261056039771776934272690380217955156661384660650674336053750918861455175660233697716508282713989684611087999382449436965976936935952937401307636732024160187429460649659710861499043766475788179581209520708482150633978006376844687540901963621942074481503597980079036559328791630150554515953663508775436469128943225870356525607487447682030758374481713539671980554024466261307266553954266840101557591929219398506391597374180735931097725648769407031146833293146698213734677463584526925387886218602646968865689868893864826784631174709974788634530343029101214552501988251824672061919712086967155434356065417566285671438270425209537154352365769574265770259485279003678681315668676297369271738039475850294406104772146063765557494971996456918153997215396171178681686783578722264099359958952079614974840119707609623015981058)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24015403004544226530929624579445250,2535602258554594675168554422792,25475914766627096899847914417197577,22716853402797709424417319644860939,25151445798269497118827035401425422,2416735828444972180940004954639,2535607095586705494845100036624,114097164817,29856974740725743986936139279012371,115168154132,3119720129029576518541408604694,2416686262338794028548527788567,2535602259293131190784249074200,195868859424670205243167262,3773383902139147591968094884383,227305210955793596409877024,83492639265,370280109652072574320164642873386931174494077705779243962354930227,27585315141253940271372237661835829,2535607091896960308367111754296,30551285354249441382969,30830530399284500837703066202313274,25151356598887265412911171535934012,309522350373275547270025792,116242879041,250275687062285475521106501,14005995128162472637909275920262976548906111558,30830530399284500837764638585557575,309522350085045171117789770,29856974740725743914825768682164812,309522350517419321306485326,30550834853530427363919,2377126585694969509073384542840,2416692306967892101700038824637,2377126585694969498077462336194,309522055369566930322854595,20771693325837365504181198795838148,16949960312965323445640860184023612549997564630,1146472047507948395358967249220228133814533056974328661,206047134984473323074829330782702310241,1146472047507948395358967249220228133814533056971576319]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 23112443932097774197356667084070962901899553322715967455851078993041692541669695669230612741763243408495334312445831429825741582884239905083102795455143839216198514092802822728296740028265085208498456172187254000304682211342161831311335089861391827992688474409381566590249473980802198662245426952264706561267624576457642803320992284094983613483073903773127349941966861661075251865124268249809223239004746146554727469308967081867818617310704039742333476760132604082045808019753452327796481488977750062042459344065010927278298865659691054605377899683927663099264131001438040479531723873282689572497177398539792002007284866465266121842297687218266567790826730566775154294080104284318086335330921035695034122776647581464884039771480048444328218469468841550809050504422641494689924482727855622540184878597808594438124852390675195077348311182197352473798954365342791148527053029349995016462288786717202382923218720141117297129795053345671381496521146921486859503366876648578405925870572061613472709934087229458296712142819924748965401806535300450074696696955351284005104894946918205388898337652004236502392762618745076008125624599423367656806234017897725966130339383035868598165006474483258084126898563317458160989731156089867401632445715940604651695853378106857087963673878159250511539562431312075520291986298294026106012537813358504546400319268809794380018767111172440382196182532392837397172891454901177812259572275246480496088762155125674483829817340066785121230245194568029050497980064350718762770596627114461887649388099458272544991325684967013304334123262049692217734540448300071102819459156087896588444552790465379037344213211472382687721757923752150884130743779619096512288044861443701221100488892588538056916078151622978185624082575246213583525909003892064111028764209736559675017977579766128175828073756481461853073395186141878779719349248319159297107260472699951595856078458604351523369589647811268319909531632284493011617879332060726292928221829910186824854599054759329422049298216952267917893590571163464981492536703693054614023049583031306303423644490211451741648680807954103778502600656590834123494414333793083046425423475325832299029309713317573230455659440102320298861076051829532836884293634723444807541899487390970052122333578552423827807689151693942908417296385149085004513194288335920554275425156677359884142716766110924027025400433397554995356854254475311999185816247184421725311688588798456357682455689105489065317679642620892460319776014246731772802161794999078409518998019407302582375378762524945848702682159317187900758492037156698398779439660771490842780390038052671953768467512676806237941182261216168220838741707813441143283380353496482854325487592583222848021431037714216652688589439847836071907535474499522056325564425587392570687664000555559952985072607168900472509981134421910838931357835644026098303547673254572822792161399066190528116444420050604699649500841069744590821377013571018558194)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480676610742045980365824,139950201111810106855342681789578629616031867311146,2466271564641623431916009690155,90989360994344750922848337032367651130486981661742,51428221703620862405721696212332086273919368797830365370553437,84566512861,41584254813190745088123063501379328839003755090722037747553534,28272963879486593128433992768918302522599947472063855274928680019492312422,1393964742453287823982034463446017745622381,309522350517430323134305648,20771693325835151606576214517126520,6277859094680414859857140428378585197190755867315034690946,93547390322082748018636839136527007851786973189531,421298183360781625024862621280462581619347560176333444057005987261,2515725091521159483890588390846,301053966065349217121375688,1792746345404554734455266416073,3783299521305122776637540636108,573444107519348492094137267088716798844148657053424964479458952141001704460346191980056470577397723960787,1556422815786268989464308866163494291694848038151671650563050898483840981699516296293800941055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7893031243831444859265264531465676284481988587706543556605711861015501384393547805735475542192064171265457621661339843186458367680712426854049706681099505560469177659121431836002189932982960544671950343911113117688175783544571431419098193615426868213736448092596806128362183177132891790698806984491374421411244515892763463643666758827643375837093065951159443818646804655328531763839593335097225469642049688028552398642230116519149652276956241584118180517956433685923123952536366009521565424189978284032136246171369325123215686585648226657922786032656496464327858394599557899599450611602949984152802113206756218811815224407662106457694390622205373722784572311011436164371499696341503494847231030260362327013629123006962309255464956585958096567423647826113041446213100526802735250723363391990743259840002372520016710172174107258718154491290295222079929891638536230442692616484768360174643334428832323379800158485687083749827226061134132874152424962989585859496763705703953218641451791136066871338532033541667502524159284561453918275175261582420566624316414745468070066033844088149040432419067065034639952731201842814898044963245126362749372903298108602358131391894669433459623228168805592720941394637318981006231858265052931749260942770918982261053129553350531369143528976355807905934253096057547085848888883477101724120881736751120438154943008759880295191116052056446425149135490320150883573805468805693882444982875220515400363554927363860249282964514606909214400737847783861443142854110640717423278288609062158511138134574544264203994867862032921170700219048933132529641977435459634708384039072984875557934325463686802621698381001260713538682371843983459972101017963953674534888699005036303549299981887373211305228517498861243980018374988878058880147977407709017966427756289148571723609821001565934442261050035651560726401948917530897055054751029571907343711618724376540202544849832912930719127301522893946412901123768886726008835074373564439225359501222266124727842729881612858110717264076695314863941232026987799700539835013909186846229552670784735895157857071967486992260936952394954773674729187074482974500675552896150097134504468501897158485650497770451508024896346908466293238624235644310770975766551372406674159597354419258958198139020769362734125344074381289588229566727233151628916097279292341994094857504064496740869670464560623977859803311336850395547239876035334606725116132211482665322570845889887738444245338722292224840741433338336664477174292375360846919648235618504194998076723372738045959867165515111970594248182327387670275513300505448354372165440051895897486251371483214280791632468711244597358519304047669564527412266952408479564651298938864339664184524023741939727474379201245263461223651552690639014832188140280737729889853128252993042808767534871488922053574961204411734166358)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [102283253316,460609887939227939716798087,3773388737842498116878146016918,1393962082049858073713263793277646969739241,25475914764209097614608468057954283,24015403004544226548948421135439852,84566579181,11374605205362290656371536806704190833305393151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5531542116675211435245820889012500353385932021506546436076688406433235644582271283759563750553265866280113176558938038324682169133140814805010866634754871467377641983304379158328814798258828457208205659560455517925090496900708603159798267336846730801287515095335291144338283865924944465059007252041102793210144632535044549363655838682143487167371603986636462096521736314781591086956329164792467737589120449521454068310604852027956947831164685625077026713523116057924930473249738350435810816872558917509336820210901397775926199732644984816881791309405946703866333351425784901328596385026924403356982587961959328314849217140872247955134917442640823668067588389822407228147785622829641084989778442123011764799018822965964787760741346511964689113421737206954807686584780177049145552169615626113286968315480311958354554210415385574170331717052043164998220020124001880539405351414120974488378375943568572134018300485221446687266034334324549446903936698273894112580710189536195464503201815969831759283299988364318068333000741361368900475690835288345334181065151751605584286157702282484678316401336615627948765926396478486884529091780979471765064517624299081019587448311961857910098465173169756387388471814371350258621325463209216638343411710338295714030533746482528954809520723439237184633670906922893707274436400751271044012583120282031809922860798527804910720499874535459502113225605749782866203725876389816676050409032477682738176266343182095949642642349251332085772143238172226863734147436909342794977969019221309328135960184677092344730725044659532927484014719383707705611157873288759734459087692972284988970083033378525753196525706848215968483645418688189473866781289527686791662296269503219995352195163147463983872478848666294570311614932383350386539927486890370862023518382964485827461952474624928664087301467805308629789285239809420674452586900040430819155398635810222154420485941595113462597163269379910869114373093507722924914858340186022372575083912803993877829721424466721337581250830167879183166465530895304581919060354099790721384391943606631802623321878009676010846064336340855294473872172808096052270974928972047457893758886488434597244953837950003078659598155232472518668836426642024044064843804972889455583047769943061995386493359726168259689027223497793291885594414352743121807460856295206659325366656478410961985762420447838603818885800911625255982313087471466071463042547143462226778846935397024047618058086890038207545486012346109069947407363222069286075056660491650825991929211666246816634129392011512639821528020974207432950688442519086306779104353062023179980375114018578605019089486013864696190301394093697518560377808890208303441787023189305018913560840982629717051798855747014073763917443593621431364173174560144748288825326138573384)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2773092081588683954088936249357,3367345621852282965716307154958,170161386968976815638826146640337770599,2535607095586705459660727425128,3763492480381408725488492255338,3109780340941191465814249511019,22717170333585490824875045145942124,3763492480381300654490599135341,111947454574,113021065327,3763492480381408776077034002544,374776154674522877107837042,3070166259093691429063660083315,114094020727,113020541048,110873254009,302259497341767517918795898,461828554846790343225612411,29856974723799011120428926998321277,309522350535497504375314558,37339633152170875230336,24015403004543193405155310282774657,162184314905398927747515689559831189637,25151356598887265412911167240444038,309522645737434884140308615,3793181271361012626553895590025,116241766538,2535607095586795566837647448203,85080896313544063617944993504364599436,309522350535497500080347277,111949289615,3070233959382329738058779629712,3783299521305122770042350180500,37192743583977506773143,37192743713720954689690,696981374102783361978372380764608531011740,116241963165,277154422952952319776017004200585205922,36749391385007697303717,23909826915584906827943,127895220419994674564521869248765150071068923041960,1065678039078857287007594720008810947028783441850046634,35420667275173707651244,26861378024972473800878,23909718829193849739440,2270441056083287990353557031297974744520885,3773371812585659403318149388475,2476113429001218344082526771388,23041728536384761322409794609125565,23909772878986988361918,32321614270791040506048,696981373615698460698393135481845781010631,3763492480381300700669818607816,307094610216265481500694731,224887063195659512342091980,307104350097061633353291982,37191554706249824999632,3763492480676610709047746140369,37486702611429177891027,27451565702741574981845,470287197922664710911760599,3763492480381246595901639006424,459410703171527897864083674,276870726549887653323348188,162181069680248259861680166990502435038,276872497779647279658539233,374785156793719442012575971,93547211812675321040982798103981762963534151620836,93547434923573146378204963536924903687491005913318,766340586893992893533438285514692989139163846705879271,766338759615527368489974021773356820923311647001352424,11419337390775405696322535048548103925360957673,93547479525078165109485868757454116065182031747306,93547211812675320797663220800693523094244283324651,93547211829011533758424508723754773109557476661484,766338759124834737576827861915624829323502135263041773,6277859094680102649431671753571995983853948928570812012786,766338758946363427816509914302754516565214434821347571,766338759793857079574960144670030034957434397659437300,766338759615494695399925239508160813105447537105574133,93547211888903224178295370860185739310293477169398,93547211812675321041180881808599247730200807676152,3644650234838908650420291541242,32174472690159508330747,32173968282603196324092,32174472685761461819645,27451601799733551110398,34535655966782998518015,34535439789602838223104,27451890065298370402561,34535655962384952006914,29517817271173190392067,29517817253581004347652,30108185121534821669125,31584104822205691009286,309522645737445879256586503,33945288085635041663240,28485177969164619225353,309522350517419322648664330,31436639013189729229067,360275538129070279925766414,324003335781555780356020495,423138205676134613663029521,305885389230775280165755154,406213243949297436000262419,2535607094701117628935935269140,301051014243997462827768085,1257819624170995367112986007830,3109856503562975099229216086295,8600633083084024328786146398640408,493257378863210619048630553,4090253029095270880087980480795,4090301392622498481251604568349,115168221472,113023031585,4169524721794883800937960511779,116242487588,475123491568991181428037926,484794898125908214825687338,108727408939,109800495406,93547211834453392605161450202033356921830242097455,93547211834453392605161450202033356921830241835312,93547211834453392605161450202033356921830241376561,93547211834453392605161450202033356921831584373042,93547211834453392605161450202033356921830237378867,93547211834453392605161450202033356921830241638708,93547211834453392605161450202033356921830241704245,93547211834453392605161450202033356928429996316982,93547211834453392605161450202033356921830237247799,93547211834453392605161450202033356921830241442104,93547211834453392605161450202033356921830239607097,766338759347858530428528714238335339529242698522433851,766338759347842192222131746114395902294586528635689276,766340586893960217120319573182940267024781563366676797,766338759347842192221482600055057259975712928286775615,30255578934535570725185,34682797512225863113026,1393962082049719411130532114872558103796037,1393962082049719411130532006764173056252232,423138205676125801732086089,34683229879785960839498,766338758946254530148097769018285680311751362102106446,2505862680439605006545725823315,24795342688717003561301,766338758946357983298476910091272653826340634537630042,766340221518550884394833411176975907999114016399661403,4576066273292425565,30831778316589461103425851427264864,421299188359193147365560902608408263278971856146990598288128350561,302267467019820483630143843,664272391165903886098524722651838063974757,94230649190,63810651965122397204138449283530168684,1049896470536797712518548265328,2476164203885642158507327035761,766338758946254530148097749211245051745666963716053365,2476109802223759500195002423670,766338758946254530148097818540723840521220395141306743,2337456890013122228009368131961,34978161647371867462010,11419337379476967900510595471677461299258923388,411048357058066173695498622,166173297343346817027320409715485776255,257527913490109977001728385,2535573240645593299669373327747,309522645611320888891644294,2535573237251068093547833760136,23041728506157336133369171758684553,2069153403604909313644324564816465576991114,28485214011174031923599,28485213877015359723923,28883389355890008650011861386041749,680643163324250194075370870743721303120279,83086161804701564202666733377900812701,25232525848965277569521101042522526,25232347580763326756366459656608159,42388588039088110638547471222378470547784763152807,2535534551182082505855598107048,24339961177118137820708011818654122,3763492480381300674281539541421,3109856503120181183861853428142,29856974723800044570495395517995439,244588337076039802588686110220977740208,680636517184281176642360187802761217317298,392916535835196397548018099,93547211850792928311423357317292988798235694700981,37783490024808610929079,309522350535433726526888376,2535534551182082530049686673849,51428221703619035930186466088263038187027647602987883043953084,3109858921414632362678089488829,357857391305911442713319871,309522645611320897482627521,4107742508908419522,2535609509748491449034037270979,6277847118039024739887036121072900775139306434842040211908,51428123552062113448947754720832749639801523677226028227238342,256315593253331624262572488,35126023839124121131467,914746799889189085788320324952080806713804,3109856503562993133419739552206,3783299521305176813237878626767,28042438110221288937937,2535573237251032055952574290386,766340586893976550673931788132706823288980487971740119,79734544856,2535573237251068093547833891289,2535573237251068091348810635738,461828554846816746537982428,766340586893911210477632498072502943419565258771995103,29856974740725743986936139279145440,2535573237251068091346663152097,123626479682905264308842688850356738531,272038565550731833475996132,304684728399169200084916711,3109856503120091105275994413544,2535573237250959980765545142762,2535534550296422617535426107884,34481304692310739782954165007096302,301058541308287839143500272,28883300220580402643788181124979185,2535602256193645803445099731443,6277847120962875704226506298822366351234146786617795484150,6277847120962875704226508732800652890262592431100910574074,220049884916230249637976572,2535602259293131190786664995326,51428221706616941609825387991405095639886021489557279274277375]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 30542717145107737873096206556286706205887858688663063537210149539383919319470622289280238961462321361528057000612157124051457365611975143956219858902599674872850394599306207815159319583498024570902806205560110529906190393547512197414141093804706943902615935888575740032068991706111540231169149172067905904274386108235096859857143839671304125250720896981875040212077834560108749668727378043378360750636335851073739938425299076118445253706779315230728097448719042964238592526638396323902868016983280869012534335508756016162757549766280427245381775883976772806942067438320078440592728377657207026599147231720173235437469275547537304797092772851024000054614276713745519830587635218691449178582129941908220369953632435694044752990298464859912556850590672160349365759213315241427028108486002165591484175914207733179894541518801293400174308524482916901537227493700411525275352213114432518185245739072797491482353262979643503710317360989618795988680076748755205621855196457714286124046503745642850495666653785612468384308734690753865539278523376971417824005993919785538651918246736652140069061297800283806106953465159524370839511340585496327753816178703658464815611762337758344630946216560641813649844605280095917091917858550508544507721894817095503704621628237172315373796747652691895633256827433960440780755742732847859914209811362184884152112649657468994288516820292126500466922061212890374367955350261390125086990320597039616427623111230343872920566781295478804861221345642602176895082697832353425070177320112874479614218378512391796122354002714056098035163242218692620270178243591716195594369052261933475557275444629045100051659054718298030372889611421109007164906101188235629345496316209193654934310779885925537500530032926582037151799128473820219689663021326760374092224768319234554577738356922365560577681416184175144960251806791185690434812807331963144883563636592434254527255791771473107253203610756341409490914431049401016462484476799389204461847385339192367624053651422140275233749610904233622515391348519230015705213426906445051891988710976560554211660141507565905078670110962504665380971527723282161882011241462566979058389290394951229669567832511420746654360099823236506731041024661163376807971431396762502067790201596502960743897362223346971044112407304465356931526969647200186586367880759335793293346067072827971435865545839309160329731926904224469317172258517146084673088428158449364994597238399807474097695304959109159517953671394775868929134581167802079886295709008094840882157293742040808728212963771964687635487111209925371780917834545011567946490685310054964318479045274463396774546625860800191228519070360214117992849201623572895061412066387372115819636187162409843666865043520354524887106635547733172213959874624925100527205280622012487638410972883370346954566832765014363496359777218515769550023627018013276547010462064364911938061341332817441186937866303179224503065795069925561697060830395722256363139422506986833428601899342217641865462950489547797500077280451050301314334950634617826111235515251743988719755735229126522094166962308864584857845102163309553276794252859365154022075818081661053314912032814099978200293709020518080507465031988563781422568387636509540677010726455114850678418099776504915781459965435559504982988225576473947183117077041245247560639567697455764578334289050409947567800137372733867703495785496627135316470657562971170409710516499989886651246577425273390652249798986182373804859136810731535835839742699606104520234297825091587395530180334457159787342688262651445462288357245283983624867921678743074593587547155933744485054527355091595792499896872214486197353016027200564159381327101781225947861541416614262748883103685916124833712309805285673907571258432761824013900327951836115859386581336940520551560857967596216159426936321276549325866028123060)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6277859095046013380105638182267262724538789094362140482048,766338759793944213129432293225380302373394344646482437,102820190726,309522350517465500525959688,10142373488557809100456557798529546,6277847113287717110973216436960539847589652371136295344651,85080734083981415483268999769270229517,309521760167550372834744847,3119751561396466806824578521617,85080571794990405781694210867874372118,93547211872570335180296201878812530474944368417304,309521759789204022328334874,261155133526676654541412892,222466703393909317098969630,2535534551182010465858578979359,20365421138231644363140675460995617,23203690676168342795868127764093474,23203690676168195185877944975694371,23909772878988867476004,2535609505025548430636440001061,2535573237251068084750935562790,93547211785444754372132557898285463447902152235559,374785156793719442013100589,93547211899790266077771721899204923646499415595570,3070240004454149668973682399795,6277859094680058096946587826985521189428759929399507098166,309522350535433719547337272,308304569143664240955300411,3525804365175551058874964515390,3451282951440244741357617738676610693114882943017817706017165224254020,80808417861,30830500685095894941901854964881990,2822654423304230979103673424455,766338759615527368490217410688600640968399014016784968,577178715886279451109385750502753301633612,83086161844304760256977487909752543825,19797493857452180447155474391046741,51428246223543668826010292704492743347029767624978389735217947,696982703330749374669967986717291393096478,51428246223543668826010292704492743347029767624978389733743599,1043086268183640796962623149659181559399049240556355979050375470052901348334022040353567480830,1393962083591499466957333338044546042076159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 33506944179937364651886987819218131230448098446185005216816448241439814762008652921398202147750051490656828508076748783222357928056000217433518522016930549677722812752977661698718938688770561659159200566143210208218300049314865070989457273712595727526819062734154569184491478645246483212214169815842290425717280719635580895297241429700513468665520611916354028642053672992847974002234170042010246858302454194956901683627839866657524767630746304091746883257311045667651248221356186236642747305380581705036240433329863408904236426929391750062731369354827612022949427211556942727711934106450349640544557544500534561700932037550546740888214934035389716472012082456806486989419781170328995782298775935135077121731122237518916713157632182712443118438248285751827990519319321175234608009023653149588890483607404578321184937877959674169276497946480484203603337876838477326798295719700858264471573092062569346467666627013263961143047315097669867350507236021249247839329242431061975124498547693423959592336177674870498084361768838350164229350231299083048096749432718776178971850500957917671565172688068224434292392451593742487852549051006002467186550528184550442905838011121426355481592654292163272469132889286428509039959092712184765315970807448624960470154675294073024310724136788495589822247225173495799619604581040501485116921686851495617466252446876991091857931202136998550235550342894656574635140561015785845407783510878773805535956241706017785654489245670425592325945624495375763939484198588510863219260614116181370829805249708114585258306307681690768056277745328717649249029748311165320901802661240630621190581367714673366519323806647002955039138675479847195797530023122497674242319010457050901320594864660567318308409377783163985564500552411996287633428406610194205218166960194371267476211971779998856606189606107231122653070674981927926849513459669795745772328885446662773073578815351479565230270706530255790449805159625178551298383671607159216002720646344912554593386384151745783431845957105364383325401022921171355494199024826664504823691826863126024249438426667362247184054692528264801218290752709981170581013150392899523069854967798422712534721562818666415543127607786476395218546163289662320687275382282002466926036218886026895304871053523920221929635962529258201492699161563648560657505781370728245143795191751314843991909788598822258367573954296489481418269015755465992574054868496521885440688626270487111410777300174088939073721161880022592339325415820404469976964810611258004526795495477799997390981277581050745044193088954473847136799726936266113245579230647061161867965799601716797449680075768808582358196559490917164852203374791774556849597562643247791746375426020577653630847202614731022714767384331266086547050899948129333506381678382746195789179384235509974042685604823917105122327851482477837521670372818322878505484685582689657298084427672675909044776307579001845351379754180386995593106108354835601678209911509)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522645683402684265077803,631635859755516942799583184777927449517128,22716853402798152146275088674102365,4462595629039074310625894534257782,282917126913740430216600780,6277859095046013380099654060088276480422820701996929883343,305885979526585640750292182,766338758946254530148097709589909649363971236170702039,305891440483358999166459097,3070244839271966386558696987866,23041728536384761556596974963694813,6277862089297492823678043687179587606929584192570894785761,362686601186334227162307811,309522350373304133230173412,5174388188365004046107196731675076593772895461,91545705702,3783451845220452324605416938730,285334093019179959473773803,218841106670827709916257516,17363565088512509717354553282829550,3070166259093691409269766528239,295005647204103770776640752,166172485720110228386743467371007909107,36749301299813494136053,10304702090029222445108341492194554,309521760131528181208063230,284125314881608709078588671,24014927624686742370886763183381761,309522350427347330101255427,67797524626382444011397843746247810309,24015373314535170207209913720806665,305894981753872993953127690,2416692306525116194132773707019,34387757689040325975308,288967806633961536579771661,34388009943404070903054,281709381649664939238497552,2535602259293131190783443770641,256315298033368850871622931,256319135028193776497270037,13630789516704225927292148277976343,58491062406781639478676247560183127323,10304058361208794047365393947499807,2416686261896018120984752200996,3109856503120181183866148920613,2535573237251068084749592993062,19473341744925124201599600853818665,411053226980487224038825260,3763488852275532122114085494061,23123185018779166221138430469643572,22717170333585490806856248589950261,33797822254624552361274,276871759909884331276016956,295005647150023189973278014,362693684952237913229598016,247857539806734889492553026,19148456740462739556785849406528839,3981529557882281290,78432889818080562102233055728447397196,24420932359207715757531639950384461,766338759303267929067127907382883267120109995019148622,680645826161727554313344410589044968660303,51652612997558112591184,35421856282648058961233,93547211785431461199718958690174517738029129014612,766340221518567220607226264995996722477258806553615701,37783489989615380241750,27156868263103848160599,459410703171512495842434392,309513495017311066246389081,379621155166037737070304602,93547390322088731004951368765652251747075518045535,11419337376152924117689544634620658717068303712,308311652801468337530281314,93547211872565017294549416433108414479389560085863,499298908349725261288807784,93547211888898569284052752034915739711846463249769,2951402603913293970901254085994,3109852876490368361153159929195,3525804362961725590651708677484,93547211899798241445746431394442346488861097663854,93547434923581121908310178708224466944154120691055,3525793483957514632296224038256,1911606726310196707220949704053,6277847120231277195882061432651830712604036947128896822646,3367348035571725408464978877815,19797890003100454939208970683391352,29856964834787577992600490628914553,10142234890053606314054211425574266,15091123008167146522075523541245308,252582202588480234453816423091140697469,85080734083947566003203784101304638846,70456386216586847059251190246918004095,83085512351595613066579389929799949696,15612209523925131172426983630989572082039037313,305892915610443749014707586,421299389594304487171754131002063360340334275949872802314429865347,37339633152170874707334,29856974723800044516414816594992521,2535607095586705494857716997514,305886274782577214113619339,18256377390677105801151908094942604,10304078168249422613473980783992208,461847149182795861154798995,696982703574088819461061451322748981091732,696982703574088819461061451322750323269013,162184314905402554967696391214505008536,3070244840157428127491186433433,93547390332987735956498732442539048885409643142556,430393531643407235837730206,305894244640800547561446816,2416740668871193653455987449249,6277847120231277342902655487306692125421338096800285007269,1065605694123323202886403400936096342299163153603370409,374785747035486605189782955,461828554846755158048349613,2535607095586795531661597351342,10385851611655196043942966307626415,3783299521305050719057461845425,2535573241530982873046192790964,309522645611292308568743349,1238011374025863440584814304697,309522350535400735809117629,379621450331966117467987390,309522350283243135798517183,309522645737445878182714817,295005647258153567937764802,309522645737434879845342659,766340221518567217948202118355956541087890484461673928,51428123579003069746772575107361365683537389779222477371514314,93547390322082746882762480210147855951536577224143,20203696714369596246749858442812882,20771653705707346338470061759667668,116070898748993955215154646,309522645665377289028509149,84416120086088964778120943507185507807,25151445730569651220407800007073248,309522350085040771729628642,3080149578991026780494838078955,274510732585297806310147881850239229420,2535602259293131206179828702701,766340221518518217285337212739251076686814588743851502,2535573237251068093547028454895,2535534550739288608089818242545,2416692307115520097479606181362,766338758946254530148097709589909649183800862796258805,93547211785431461605377070001181357882821415640575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 46435821132452834300826301112146450077890210248596815763282726737927672889293313092113473426368933672446743798909331728921619012279986800972616142569771776859541674530690053543234106568362960568127894638771333931877442148773068655461793135073956811467044762963837885296623557285057447018780030984017923777076703636290992098588211480733824354088769257771061749073015824779630511317253797811392215026312422597247635011970024133159285033534461608516998027066279008037740776785652726957842580203892428298329551946111020840921867461844212256326075589874908714259029452630939831400239909793390294754229882913320225915674786451687655109365141572779260580835875344645900000929516316899495214263522481548255555911667297073301321585307700562824902581602001828970920960004224442156724422239880709084794282987073293536839531995457787115108636700084352742382021499346493961828979523076847658036735084691032967859318195122639396410902635890785505645382623949737808333164074658520829401460003416067543035657327988259557581937089420786594853564484788127134531606239924016287726378620404042215213522300811859339331103755065647492274037395348344617293434620532771215012716530570151195523449517542557940542302666785924303505928647999462274135284943336667565984496648495857373397311566629855476960661152635071055795518854500493394167166050111575612637702235115912855507868276718345304617337821472440077738138105894889608566145195102743340611118857185314563506674079876742070303809872539721822108074117864174881780665544211542368888228378493180840435818503407346654741053671351676881050860680246985480801485877710959337266698978992259913008160477015782365417226805054888894856773438915907213002979900328097722611092884359013478719263940036749294771592807919035227029027613096165035215356297639214532626024731244308261102307879838721997925285469030832305676306873427163505737949499666817690391479757449519436549636558353362910025185182546149422207981900111805767841617608354520901920660826636891091874996393793626249643481396722180235689637647467533258184890010186752071953486630344903817957941998240379425976314356499078888596518716961910957675067440074095705697248080487281290868776576919819784613531047337601674822269486856919604757536629359877418608881151938720859214479968546034346625056298155836290349700768747646345702322668986441295822764801604633403254394645670545122667829187319907322000205569326484346640922674318314890967249686004996805114778593203024638005503358517184895901774635656169565328682789492884680454916055520112868497158261251153268891009668464297394527468166015284383818574347112725340354709479747957167966343601779768625161047878395961497603167315322084673700234931959949242227755949696889563285627957942036132951394459249252841427261681483016239739732204564098882638884802030943524513193454525330523346217239485950724778782524389528720841144829267421292280573614449847907307006589585019088322810206192770655526211906949353605090767571671906140415366269868071981769991679190349515768702129242974860270371241077750918514252363996138150499199467584851954918995435486817650329060144129429922130400744902333543164627244243092921470564910407489660248829751428841667056082535796788421939723797288660834322138875590500952221995674751911341580293872158191431203787185720894844004974026690435348288562249511084601444900767535525072160662854636904602541258580945834075508059262919066962129057982685759957899014335109726514091041468674962054309496811930264692203830905552)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [276871759909884336914472449,1257898212318245725861173304863,6277865081356719887478007022401160744946028622928131858114,766338758946254530148097709589909649381992235507490512,83086161844296297776240185505529601746,252563461612305572102218044180695785259,51428221703615014971821228072899267492363583535761149265289007,766340221607835532957016820022328202058104213944508225,23042055352555132608752573768671078,766340952269424005659148239056928026545056711847387048,1393962082049719411130532096858159589990313,309522350535444721643167658,309522350535468915193946027,766340221563234045218736083862746938047204767513812915,93547390322082746882772389775238955134659391233985,93547211785431461605377070000443307762555570986972,2842385291865181458482221227997,11419337386787721639629846898031464667372789727,11419359170176116562837216822527803449403613152,11419337376151301465500130615288489713886142440,766338759793857097522053225418836957843060754347139056,1897362866711671805173030021659554854165955166131041450577756011618020956857278463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 50747601070883619114771488993041225569733840646883854756394805646792699892808963125750030013557795219313339611372306983895705508144832543298941663023339235016972183359949236302152165455819190904162296118421112494827042066302591369317204556738454135660702551444325703045065612776160616490858543213847529682725870803966690539628194085687104754177677585266818508948650962326762930597833930837156504245606765152844963355918344023437561157519372603608763402153968619879207685223658728216302683369617578213770393793025164885319805079986265831154392025815107047323393884957889274419130267111395191857136714889809237753471826971920977354178890561641158520100790694507133730532143321107245934566259356517134942173046499222124341516785297657814390188511445356877151898444730745226265135481785266581758481974505212504693614266845782016216127080406702090139129479021485538015918831654309932574963960782859950719238260277552489788131743299006419377097544356598416268275480008291617030370666690002712833304095631104744178857516741707274567550855979398437729408208647210930599313490403535506776687193613358058484054120964975656878208862698164296476006428877638280153506871188056557406688730607913987998754077554713086937941287622749007970774146161976934292802288918242297455153418733226113077418776111337968372125801271215572254732447035691266522382471832918522639449602500448230205357871377873266149862459760556045287560048678797562187631224999610144826532007371668698996309642081144625856527725279756493795503071108060285733304613528757891768872873900653690032015823744575153413898037208149869004099981129025807236184325076525264348034917816087471375794293785312443162229523292246750664679415646149727480183260765415479385614126056814521280321092326694415657602051834635397479856950970992144156879439314039118415528495973246525087073428281928381110646487529432907861839700119786549078213194162929256960789744837516247615790549560234193580115418408620993765447485369740570040260338940771794617720882343480713059830329551255105383826186697396587982640622352821555372667522352664436133832864729181124873060350840409259090876305344225127110287504282610310884614326129107226697405654995245332143767958278294485488125716606185073153817286744284018320271339375008150453000906740815847864587724566568875937806340762963001678365799103894809101995268208085571721175718365728464263036469730600302563602023684831986817136872469123325513161698527625212545156011570600695144954742923438159540185184051614897539027812797921072313027327726439304196768429034009524614169136717361621511366155188704783456011303389533368872409076315604781702818728775038254733751756074562016806513540716681458980677428305988023468887531881442960318746463138043903435149293729813683684727083522521346507828402153786635862937566852405858993485755536664937650735480298834326833657380465045810597579261095156577596017378078753072036993632613186306297322866925280675421198146936804958340426735660032144602046)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4288357287075164736513544495115,2535602259293131190792571592716,257528946850100063522168846,309522350427345129734840446,6277865082452846115476184211053924369483240887670081265894,99062620438,6277859094680281120732128773712460759591907161060410794361,766338759883163530138219219970969405061794697230623100,95841198461,461828554846766162560098687,17039707665120274088873382851348301961787220352,2693850619857224027070871642498,696982702600533162111968560114199327711623,2535607095586795531653274837384,3070244840157428127488770417034,421299992196014211784258406542336025530002890564421120105862996365,309522350283243135798518158,691528879971449522330355999681588249731472,421299188138418000470774489507886766176196759052876921361620148625,139579116047406914187329197901857014482057622167956,10304058361208794047365393947599255,45749042318667342389657,29856974723799454220597860818657691,24015403058946036131662312263229852,93547390322082748505414672042166545417547938996638,85080896402679366139698865363563618719,295010370147117773816504737,3525783811222792113366019252642,28042221911050895466916,37340263730859454898597,421299188138418000470774489507886442053825020954983348665875308969,1164430979627470521112365722008436207823176439596982698,1200348843866514791230139480457271580611435679459975595,421299188138418000470774489507886766730849513586902279910032875949,2638438572861077586154090882634582408980989973980984134297863381572359614361641391,20284598508946780599894638330552752,56377825827973983314353,295006385145924310243320244,290168910709783553533026742,51428123579003069256096286389269924924883830015253880957837751,24015492194255641885658020816921016,11419359170177009305779681108001506275489685962,295005647258153567938290123,3451282949229920259856584618048605733304934534186523310344525232415181,24015492194255642137883793501069774,2515719046891646965199987909072,664292329748109851069134687919590429303249,31732093114755835896274,411052931922660649335398867,664292329748109851069134687923989281120724,3070215825937757376390993781206,274490611761449387114373338842778411482,307601009946541235600629174070518309489649516672555127734378583812473335521757,274490611761449387114373297056504291808,3763492480381300654490329719265,233350430349677102063460835,93547479525066202057454468992065623974582585336293,29856974723800044570495393638949350,1065608983126449843043044246157962888101693704470962667,309521760167576760308507116,9913357924837503295104451229541896316198763395723332632912730663823538072715267527356077035430399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1645110127854946625594012670196996160857600888940089824532869812028948567196225546810283373672173450627959638930142781111588570937143206198010474064143093101890356707736224071888442354254790250892927384901181583788247619170690369988432060403488283500969055332005768589812646298428629879398324451819531192861953398382516723835681442783806355876234011719089183179231402405515825687886905583162243148675932704663975251080520779749660779887698715340142587073740427988206202627566214753015727272007583111541450171565345943125022081873765988857388830454808277173085556259707573159799227962177890619228239846394990587219162736365446613302120868950458034497882570774219103110256043431069572271245389025483064813994491312654881781724992454252974277407572698758559765563765433044368224414655302740558501225554842398234965000560395854749044583323498972642309103598377186638190972508001917438606169461250498100460687275423624778580524636579481607568793216574409782826725628906855275644992080906457828942261293801837907096384091028521751847972697368211436772273174542318995727109120599451003885615829753137706203949573328452899853644235228325732184934933477941202169252028208464949478514495500356395367855569985406122755596842079146112012164792452167641314880010241122178624690989089040079707449449499120158196893495258435214860839924668036945170208606755428337290010517599183761162222264342216249465932290373821778040149141914945801810693143435935390848863694966733153855846733235607527535555868641676399298206362574830744910825431104971418910691880500607532361700583754529128166923605267855168129301549000553334456851343551643398618991890387429369515287011339644547244668243081644961401409503503017593015175190910487390926825004833134686571216838053063103932643641547887280526291318459710320789534499589651800419611682499612060428301626703071382546887700252326432132678132970366671511905007724306445182454229893788027112198101364548872380737778341916672328408350550540884200779945858543269171701451004423019083530547193926984019207799368337821189968207755305862815908554949489385899812905966344903143197281168350894844543409736131932034050765135328169666407634403429615525416316989776635474181309848194966698944685152397389885928044894367546788510124074627134956085039275503762408121074775024447951416463029280276612460152684355223757935481337750532500776806091394533272741353624173220921991417018570504042228192671544904370373902057545853891402641394162071239031242671205234272671089493279187058870781930727154715846393287509201133931251929417450944823853431348031560932933951290677199059604169670005519878923479903485103795671289718257482784241634556560645423996160646981088270948752919728795402734334357404303666719844534298190673642720690721862246392585111870083376908633500648545941869042473845927722128374620602079898692469680411834962939818847910987956526579375803288746414624141482977407226704170994952972946547909317198985102340841325430108524179608640348037552790818992427447813375468668582984498860561035930132434938263598601957540361145900)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2201207643900971632234686843241776869328483146050721973705698719753117865060016643,6277847120231277195879402814391070858448160333520901382665,11419337379476967900510595471677461299257287179,3763492480381408787072150282767,3644649027684030510063299109407,85080734143402544896157597950016791073,3525793483219698919139366248995,252571818856393613757007678943158772261,2307781390870665064049204208166,4107749086650343976,309521760167611957566513705,2248670961509706490331322045985120718823983,11419359170176116681686714148842008612573225520,11419359170177414953971754141409985220515406385,11419359170176928176141266501319810486484542003,309522350517430324744299061,31436620998791220077110,28485033816619727233591,309521760167592156693439032,2535609513881066546688106078777,2535602254864903716616667275834,766340952447857179200326754847135502800989817365799483,15416433952269241792575318232867388,10385831759876785952599403114963517,33507134947786305012361049418703422,85080896432375420562882314982115385919,85080896432375420562882314983457563200,85080896313541645765621162123046724161,37548951409489896923904928475405067067068554826423419924330771879515333186,12489898257260267394153936120323303738756768323,280462239031545252298229724459107081146431718645003880843363023161150503952964,11419359170176116562831172045711662525780730438,26861305925578472137288,6277859094679567393418666167925506509688799811793746600522,871576285513700948363704836684,1257898212762012445133373874766,421299188138418000470774489507886441974569048572075359719070671442,295005499630151183516181075,93547211888909205704276402981613806442064738722391,337597330832048561228486412655002665919065,16993864823983908972181235327724694644591043176,307102579209641568996369002,85080896402679373814427116549086618220,3525783811222792113367361430125,309522645611318701143827055,309522645665335493895430771,25231872200905842596323598260544116,307094019668240366435082871,309522350535431527503635066,309522350427358332196889212,11419337378812353664920351660608622305690722943,159522613688678429739258135161049981569,93547211899790266077771724317204371037519639421570,307100955878227854523048580,220049884916461150569636488,203121971530250076620857994,290166991869980946915369612,93547211888901230336301693486376383599703056654991,3525793483662492838916586087059,24339961226686310358480019850044054,251482546468226288100483736,166173459780896683451999504693614682777,70455412472758985807693058785398694554,295006385127916516320354971,224887063934445564301451934,1802643820646927767148326331041,220049294404478009749676706,309521760131525973862294180,295005499630151179220656809,766338759793895212468595678086641576429924170024034989,309522645665350890280362670,379621155166037741365797551,1633476334599445428892840872563091457876658,252573928227026243896456886648697660086,275658111003032741124416186,3783299521305176819833069085371,5149771113618835515425445360464415065952320920204816543018008545501887,6277865080991121367226188551302346827988995598212472709826,15254075620891415865506705872921284,257528946796050266359767749,1633514881237727916396617031826245684044488,680636519618447659082907559281480765579977,220050180064157419759772363,24340010752750362510993420037792461,188614861694848129923719887,256321348637542010306765520,220050180064366329922527953,93547211829011533758216523916822452691711851438802,305894243776030252389769940,3783299521305122776650426032855,5442013464301227563433993512403014267075601120,5442013464301227563431575513117774825011847905,309522350157131355680285410,421299188359193152481307309556615390770310702847729117995945370339,766338758946254530148097709589909649183822853028979428,252572792570564106801779753887656190693,2069085620035798989999774815437126276391654,309522350535479910310224615,37339579102378276299497,577182703813962776174028575769620801659628,2139382854588404916955612619506,309522350373271147880817396,4090301392622498481245430326006,588075060921531483399199931770689956389626,37191446432922193011452,37191987073785223619326,25152703707364657795374641096368897,24339961226686310160317237124539138,11419359170176116562840844337874453273810772743,24340010744287881575528233358893833,29856974723799011120373950611497738,3763492480381246631096749007627,170160981320802880477821166983538058001,309522645467177119419147027,2476164204180808097878546817812,3525789855851890149130914538262,29856974723799454148540266781778712,51428148143835996969208267944587812541544711419662206508147482,1393962082049719411130532006764175471878951,36454045257665012638504,1822467786679834455706182001453,2535602259293077156387230491438,51428123579003069746772575107361365683537094577274102490243887,2535607095438789152135241966384,36749283285416058594098,37634745028551598252852,766340952358654198407096718011696246682865213363331894,25074764187238505604950032813241242109695852318501322648985029724528001915099347198778,93547390322082746882712961398322365458621297730377,20771653671854029188350882309874508,4103816290599479792122311665905450514641462108,11419337386787721639629846898103544252982502240,23204007592447390921342438517285730,127330231009123793211282561902517810971191628104425114478281863934585874980609098624312228,51428270743477074344847099970757395132890122701653069954163699,309522645665364084420092917,309521760167556972321350647,309522645665315705908274168,231611678321561778156168505117442530172716426212107393016275303710450366424063]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1761916509277115569041437428616989614130739479760748555527345057950149068424271846379006471736937194963333726798499523482040337449674045189848316917634494110271141627926281163249625354180102861796336381581799764959860871577689968690036897605597974813477402770874640871899843081539737504089379006361142965847759054514976732340839115935549951998408912592152525170289622621776526293544887756387955637356988277239253748778009938115428922649931455845800574306565031229184146867371495849862847869990742680468331070594717105132451088194929820893929709852054849806597177973716085623728714789771647000364747091170741361108510256392396202724101787380832830842211229147546374370768335102869396855249505546777081209426004326419113592538728532521860462270953139785825564640434632428806330923292288345944545332692747255432227048658125437603608620600458592898289641263181111706279694152869895110907778600570556501482289363011920307152529271696313394198281198174060543650042084671536285206052685094082736950047330367827553538359910064125868828058908864091509165936171417457014494743019064694762518726732988838724244494920188449879850132595701285156106479126582087677377156027017563246848764789277952312118161560593787111367905865981412669138034699724592061792488767073746361376614412238253573583762652378130878741533981410116339075865120946363553846742417785833354169243968550593825404515986276597794446820726587938393073827950425201383707141551393662587222388991213731383171335872285919092864864492846657499831556169095164325068896790238195193380910634198932114074233236297721673018966247221380439040845618962877155716468554847215556511983539934938680161844563195832728065705403164170238807168755825302822598276995061296896116452590653405713063461601546045675594844085170577085671030949916254648457851211041051549235551713607484063469111163209559938995116250790082437558541028743872722926356935588050117038595495822743825345435717854238238758259952789785021120352620544434883629642331265593080392426685595932037980543279936475563882281657502965316760444727719810408867351845160121351311300905675076088536658571355764027698655300272395148140462235034554792698643165969863967951962327896774707535101016442352946071502166333199914521693022804735740848455346289876238087584571541346665901535397918046738333849558132343686586158639260390845740800822550002991283608589184929986416636764226138012727529055299611953879407165916192316432131767450008923709667674389236868192621418568743386838134397539212711682257714435993888848347797280077550453954921804240056187522931215743984592298664420819907659584063220142094406965920670495497981746860362191386925769451360210684814353941608971983861060597493879258034285716528727991933203203528440573097393122997937038224826416136342393956074971112086287458103501337816994913756489736250223483534785025009801426161604945169844652906491838809634460813586535791019779549618639376025593807619580189989581591447638754482904018658423546543169069126597075428323105594179551837880381090589140958774240034402768822321250044586614512745465825902042452961975652924677087700857787981759371788438790956332681467743792259333424383523900214445756940227610919718247128472339588673773971693688941370793205042528976339127887394646806288195774633328276820613225116219754729186399654415023561814002208454309421600225419378187496924362250322017941196007015205241996611245048232)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2535607095586705448666953327678,1393956100523738388681543802483130968056896,31584104822205691110471,25232436770474742363320628578231372,2535534550886862547481059173460,1393962082049719411130532078843761081590975,93547211807230803089118146691960534939857078920386,11419359170176116562837216822527818845255574723,6277865082452846115476184210994500829598221366235840586949,500954137036049502311660617508715479311560,766340952269423995022728064927211743802081786282058953,2535534550886862547480253867210,11419342836624208407051328820045483436503803084,421300393955117050415570739691085470489422185839043091099117888719,309522645665315703492355280,1267801728500530170732697527506,3070159005391055660314035692755,766340952269402226259167786879613675419134451780625621,696982703574049205384822085774369082189020,680636520592132038016979820284234238829790,23204007592448571530990749651608799,85080896432389934757276243146665600224,85080734083981415483359071761817642209,281709381649680333206660322,3451289536472071460187244676660518469610573621895604201086126612456676,93547390322082746882762480210147765857553525122285,3793161928547610526921206998254,93547211785431461848765985244263353061052710790385,2535602254864993797405307184439,170161386968959889054020020356950238644,24502240263407307255064125371786677,93547211785431461199718958690174517722631402661305,2990958649203804257904779109819,309522350535433721157952957,2991073499665550957883872814526,93547390322082746882712961397731889502077401408969,93547390322085407934961907684895811839653258438094,3783451845958322087553799005647,11419359170177009305779681108001495277685319120,93547390322082746882712961397731889405308567725522,766340221518589003995621188197321870067362680841676243,80808814036,11419337386787721639629846898031464647506044378,1897362866711671798590007431538221834152544347697438378521180078742008611254609395,3451282949229920265843261279839174374292142514886034879191775112570367]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 911441958402860309101929199674960597755107132246848831021408932864825132205933866176734664082086931015632038978487105587886344022255604193236875004662797420838380304127934435654225115451260854015188232434098242598009839216410381647141299322671394664905908476794626860653880132484521928583632575747961451515126108109216170797427500418132026617666859028347932433951704344722827124936249028146022634815480754255545639817286348052487666807414747648814684014214302911828376349261873141226916702829478597394646280997949277712314874258595453265720767952693160439835565827294914083286740849394573867345247687372138187756651697914547390249006108633374463870891063927123548510758257797567116686505400555927026508783551489147607498067189586586680780321692996170970585712657244353524427715905451713159741547060748251252349732268387256448627468406118144255892193361624866816364753016444947401817112067361259858253045371880893657659856969483310185383046159827832534622251091165281718784875799820534816237049344016876916257796731366949855636509198514736580647954873088451568548465272003543888965491046225804124952500723670667063678480235870939254022606000955053866343600962512756781544091612588437972686627225186838342151842485223722629198829028908207096566426215267194768972821391542657148570597876270585857657736445843644627384421346683869115640565768276916984087439079718793101708557411499795959716923050471004526974558189178758125398719662293265994390077737168324113232272353574284664742816765633187348279141931906152356096550813307422007909520805430105642858235782287559453465254477823891260354185007634504500904186290277601896225306362981800514267831390398116108920413072638899170425553865313863698066450668675190426885536830082993772892297173675345593794782306606685084442204993720792054029033580249829461478332100043999499319485393386634802866070266642743415913528865717821558896483427327568240901084625884862244549281665988461358800269806063638956816899821418076845333010679342461670318252916739331028968040158716091045858798602691457308715334089122761491823784858505524506002873109748730455153695279533590549972585797726553904588288008104855569811445464158401508698298968807959671224456845523514668225030195971863147521272746389773965927662807201829453703757092798372398947701710737378636659911414085332142675998818795846522919631766332867015917315159417983868387020893479846618788035737840248903412808531779256666362607206305721143570269727541887161408738829856819882614239258793962942771321699606736609755649104720966806008231061039899164154841164430648302048297922744686707608318471581807216965890854237171933962925331695468196403116943132913816073058796117602781669033369630575027772530308254314359229819132477959911081378941543482874395667908627399364419621402099643325424409732894787160057884385958083379031061424975864877370709729684823297660315823312516481462075884480253492365092676747146993488297080390985810818920965714140839821463089690027215608110399136727616)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2535609513438434796097339106931,1393962082049719411130532006764155604739921,1393962083348110551712627795169856524363604,11419337378812353664920351660608637700192741205,11419337376151301485313216020760809047938443094,1393962082049719419593160552228341566285655,11419337376151301415981318199538237249974314840,290168320431994189867558745,275659882268902548737271642,34535655960183509002075,93547211850786944188907644128346129423171566577500,11419337376151301415981318199538248251801479005,11419337386787721639629846898193616245529913182,93547211872565015671847705790002230406191368251231,11419337376151301415981319527757853755811702624,11419337376151301415981319527883976539100292961,93547211850786944188907644127460685707633508099938,11419359170176116562839634674167032707754108771,11419359170176116681686714148841997614768858980,93547390322082746882782293295553238176858585311077,11419337376151301485307171243854574141264242534,11419359170176116562839634674167032707754108775,11419337376151301485313216020760809047938443112,93547211785431461199718958689584203886879338538857,93547211785431461605377070001476559853186798987114,11419359170177414953971754141409974222711039851,11419359170176928176141266501319799488680175468,51428123552052978573092589051255669196023562128293865803884397,93547211785431461361988154756623298917314722146158,1164430979627470521112365722008436209048305091152717679,142142453567806460096724331299857935525290092668784,93547211785431461361988154757804034653223430530929,93547211785431461848785793495736506412713471518578,93547479525063541005225335792078133447182037428083,766340952269320527915049339723948332002311204427409268,93547211785431461199718958690617239479221738547061,51428123552052978573092589051255708829449403514026157215590262,166172485720110228386743445378624300919,93547211785431461199718958690617239479221738547064,162184314905402554967624289635704153977,766338759124834723619528257981935130605215033960310650,11419359170176116562831172045621568527429674875,6277859094679567393418666167925506509688799800795942233980,51428123552052978573092589051255708761742768439071889814595453,1393962082049719419593160552228341566285694,766338759615451117986715159537745026645995051164247935,6277847120231277195879402814391064813228658361406644955008,1393962082049719419593160552228341566285697,766338759793857079575365822589592071922817308946737026,421299188506312715269333733788542656806501528633212451710140032899,421299188138418000470774489507886766493127543292376420547662620548,252572792570507286845427869371210311557,15253956775020424180203468629649286,1393956100523738388681543802483129890285447,51428123608940104847080753437540617151137553248265156351633290,93547390322082746882772389775238955134659392350091,2535573237251068093547833894797,766338759615451117986715159537743993610266336572712896,766340952269402216951245075344319672503389269229807580,766338759615451117986715159537743993033704423830824937,766338758946254534136025224532156554467358409619810286,3451291181574305669307591317408594906678809118036067950077272832878587,2515648913992136505809347323903]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2596737052002895165055995789960670953457470213358092618319542575110294781238995314516626068127311454139778801665740668073314094915493876607976219264469001179341794386319498593219092264203303121488863264976511194006410955605491253641393481861984629110942438038516150325801787547499539606999613232994708607397762105551598478450530703343010956121687185804919464623558766533704736665737368388663598291325444629536782786434768271690860442345141192813487045940715518692396513728879304602954784223750413671685758821473253335132399923560047249748688418708956201577291876923072434329136309662835739948232545692304113594150292571873916918767536000516308859823373784075743640753017547239734725476677758487783486517226751282031488885589806778964705552089100741254470815494542293629213280583730040556164129184672362033074115295982897745602277261869758468715746791852396480655549945383452182237383027065436319021984273967745145656497149091863801491900505168519652174464777543938342906226320386670595227093679330857829408463596984527636103102543619171613819998736376119497134895025394152761793959465176530690415132919645074236232192291196999931128176998816279127183866330972824780088140586996551153254770284771853678625967558039139047415528315648522459735574063727445475922858756488176218951824221430367809395351729050119092526575898166818906457872500603936821938627475327200833783896500716268050193504157845471264152962599360748614717152976441569829869837484575995427646615419915326694783220354788355970443413903953211753675807286286148068712237299870609983343274781266755719741812027370928082334174019917395006308751781897987720229594590389658671849168916008406570814173237103006325793877947654901023281643072426868378964086896240935859581624318517742032743466705377737788098734173111341747785305214246429503406101664245721054637684924623698531741849140856518947276946644413394122036237093297928570745804717376746584884901790029782197469605401153311678664980541146048809327626954261121594134714533874135328761762473441659421579119018586916810820735409889256055727129333697041218024205727871109734498273012547087563419675909507362105514150304133062177367072485375836479102696170829321175204557243423587737686477934794566886100879667308400531275094807801650960024455820607038312088445254768897158215896499705451401203077780146302389535439493681291886265636150767192469798781298674730236239377082921430493021282861991941797001414467660692085465721955367468587867919266539327162860207471281458781717237446222415369875477722762451690268011048197907445176970928780860378984093507231522861614514073250114157367816126546518770766075326651904608306268796455854700161749572196639965572651575271000298340703408284089571638392171974274887695848013431805737382616679517014647083623257652757306690183615896910831045943473590613451268805182673237187417567558100368208845779220583956250893071713076307892690113744924770012246579848980440097966248612220106942900213361724931775519616328554366322807918627749121913324735818268327966207366579619904619060585642346311374677553287136840)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419364614693987297846587459615287449950824480,6277847113287717110973216436920858056155111816405761271841,51428123552052978573092589051255708814940226598342881743874082,51428123552052978573092589051255708814940227138801229065955363,142142453567806460096724331299857935674841929885732,6277847113287717110973216436920862894219897889895234152485,322075021101205760028575547196604297971312252683225602331282115033241902786598,559522977612762107311262614658550427363344353831163345628054562856,51428123552052978573092589051255669158541400799427610133440553,51428123552052978573092589051255708777458951505874079476787242,35421009621313155246125,24015492190628864552934718363150382,309522350283243140362938415,309522645737382096039225393,11419364614693987297846587459615287442699724850,11419337376152842988051130027938962920276895841,22717774448322596055099745503848547,11419337376151301435789569672439363142078048470,766338759615451130615273555436244171014591854294083835,11419370059211858032862002873735129139380627708,83085512609118574784933910580807903485,24340129601038763005572956227250430,4543804501660824444815410620573953,22718447887706033319299944486152450,6277847113288876809617890447095544570926618287509223680286,4090256657201417730233872263455,93547434945367169083941573929830252289288310827302,309522350427393520863947047,77103905656923706592079835640368343338,588069079395411783856680324378734598072619,5040556491922684325423984145753546039837108525,1393962082049719411130532006764175471618351,8544983081806764935632128307452904309864285874339605671019716997389349787464545937476823454558520,4576211425201858875,208709404108663928418359182877047793983,37783454024602115385664,218839925862992428948924737,24339891873029890508270741239015747,19797771156020980372297468034066757,1328613909814428330285396546129670698346823,766338759793857079575446952228006678604510898928625992,10142234890049179077453326530685257,309522350283243137140697418,93547211812675320797663220800693523094244283754827,93547211812675320797663220800693523094244283296076,93547211812675320797663220800693523094245626292557,93547211812675320797663220800693523094244283427150,93547211812675320797663220800693523094244283623759,766338759169436227974457104804117192274669452618705232,766340221518501879079427012542278965349362946241079636,37339579102378276825429,309522645737445873887750486,309522350517430316153350487,37783489987423336540504,499300237109910068563388761,11419359170176116562837216822527803449404729690,379611415068972046080715100,3070233959382329738054484142429,51428221709610096115574522414366637441034952122597817229158750,41210530464960220437513503869441190240,93547211785431461361988154757656460700633754118497,51428123579003070371307778864168580321240313422677910940166500,309522645737439278428793189,3451282951038510254239209211224389298816559039536835857646496908454248,93547211785431461199718958690174517722631401941368,61151628056158386512653881773671623034,10142076414380894640993520912738684,51428123567030448378397423746257502275884051924734396313250173,766340221518501862463590237881530497905067509992794504,231611678065389624453921033145968960821360260235561098290697421822240804776400,2535592580064127875622203009489,6277847113287717138196471459378234730367167644135505406458,1731689471186801901392818742688842402991623581994199407819913833168084428230159191986337360383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4083813590814227717459029632498395429085157381975270101892405034354341856609515262593470273194610798340215141118239645487370957679012061881661494156179816392447945045673092655884945239023307841580618421681866898548031551300761506528701239855023156207498600952285613797575658462275400657123014728346774854522928960085592257568290863737390108372829869296898368270280214627027176459786651407030134397878407999807015703097826482522697895938287633234582367473479746389732399313211628382974353380963387102820456268458945639577335468197472163029053503197933279628772228784324225007592181933423331161511964233056858603706409349314305839012276383727327864517163067591280577213203853956419031049206397745680468227992624580309954252482895138310168509701335907279669367566633746453998770621937349042319627540447405819992607373888155314847082221526248475510202435357136453094690292998983421123914500863286139882594235347322912908668677148116539752283264717327789866877044430496413887811725572542429401599935652881287511705095953770643901346682789635272186272778603249527294789825105946745352780744672891859535506365096004430900219363226427155745083688544312487037145275273272147641785872440222551748191774604643892854638908714533034593567919710186502267203089383058943869029469272719543098377365961673433680613145266384051269999249758799284028730895507902297445336404894463085798837561388025320499132030573822419775056347245908332405360217022795826608789744678374046210005636284717989740706877370871903146307970871761178154159491541008915106354945458157524683653315739976493691834059672252187657045416186960780726305471773893595901510776998223632127554637547410664440613959431475404671409407296442519978218430991880856067372473457451555276193721021570707843046046439800067884042563924499610016580335071623352945855027796560045291428664397407455689336320390153553934914309149707412257987614490037035953010025237651121937025047179243407891285125127114055296114798745844283235319806024507096235531285935887993089561603675309829988608513344716625988316472240710772356965493922620919281477812646489114655113233591631099788386023283519886420563245351437527141172629815376267939181659376704434683110824211397656715410432023016391648460960947817583232259273531479992307860813684943568765037205973573105009447807540145553716597709760994796825356934673177138681381892375065125975583928642389422508906899580081393966160340328988118947787846505800051025215681346940862644208692045163629174919098778329975433790895580297504363206399079088094291345334978751492658388686828257711107375349494233647921549588161975972558842107048622676825241473443315405769745215811127027743639569323298143568761051324108609816211351693863830958704591546475158622395698865852505178002190848906652794312010642635237274278033544402961366592458838421419122932902740784250517556469482604119760673538409129114387921247291416995428818983639921000371696724752867844707847641218418082479949335536656961046001348877538655248887754661034233497580306415562093042715765716236303515120955119752245271390179602996646328420167071718946741840888569974570158578227727321596127323650929924873865522053737795461101)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766338758946254530148097709589909649291913642135956206,11419364617354390717664318154664873563607968516,1393966072005891290610319039142894588865340,3070244839714706269717056498497,1393962082049719411130532006764175472274252,309521759915375184396987214,11419337376151301415981318199484194057938414415,15254214270175963456093280316828498,766340587072447859104859342027292176258252338489109334,3070159005391055660314035792727,309522350427382514473347929,28272909920091506768745141191053938588507425504350032095070062382011689839,309518217960325056939207536,766338758946254532806634959551173641892020559101209495,23204007592448571512971953095617432,104510035373382395821664052612957919237990045494178,93547434923578463452278994795221527161236788030371,421299188138418000470774489507886442202387498994877821488386419620,11419337376151301415981318199484194060891761574,18499657307960841639601579058703272,309521760077517965122775978,309521759609104021457644460,11419337379476967870808498632897158580840377263,85080896313541645322899304354017487792,11419337378812353664920351660608637700196084658,2535607095143641321729660595126,1393962083834888390664371954168469717461944,766338759927661550766792989974176530808133521888979899,93547434945367168759106094323014644233068069661628,2931576218994883743416842464192,309521760077504773130824641,309521759915375186545486786,1043086267029943990053624348818534772542939026675731820582088195294627676909791604828822711247,11419337382135423901997247339115400014871866320,1210126699809265538953180081731188515234574574885086248372547338137771949264923410619125705693,6277859094679567257302396248381501607929287144559091264481,11419337376151301415981318199538237253463976931,5983545101486812027486200462022147222205739430873706965989,766340221518518217285337153316918346437322930377599981,1393964742533892522623410977904065906387953,93547211888909205704276402981613806442064739347446,3451282949833306741994494832869812471165309382872048526568868526304255]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 414304237596760568854094269008534569148444836314151317910207003661688597402392346366593899508342704096415018822434052096043527266001257683464738670047342951889817616069653193044510025546637022449962124984941206438570232146524150932813789810804311864860849096654714706753657698147404352857041152608627836489556727021276627568351719135325805909990716917447213760804830113438275818767714248197787289588705200886488352424765530125688804693291135144966688443483792681328692696903081297247667016440226421641727861108923977900699723009163196798743231686767301231589838540772220026034647049472924508750747408307294887662668258205888381484434802866652068929194611491137958420293249516269127604639488052235154571170155835893018172025906652321708201704974985239949192084540310456882666127774679150821050867867043962851384246028919640134641066356050822601263219242808265914106105283753468633887148032165236379133493868625796980850179429354099642551071307662561229011055621171058765163376891148609885347595151889690868828785978370797753780257816125016824411215370819573698135897989744920795129251056707596538557969626121262082882841483841378886990379783310414962721761232534496043098022000595351890679756892332101475761469560580270823221921879942286076045187481708723786383131986632743238739600272062704446517531198422526583958065197012361215359072519322517485004963089757599154398856949059510250512044598560192529385341097068651926424274840484525558175105333213513255753238544971125906620956433334736755282499123989958517304403609724559617229264021514700422017576840047397836858157654228749004576472075919167585564364446349092975026262027828762008800536011240409411158356677019331599311256040408070398336190961995618656165436627456536607953631586942467492711312435961474791792195186079866542197379117834259570247317290898267733979041821091351857155342034251799797545947982146065729302460445201595373089489493531568489868039462556357198756609273267054664935922328646810129506187021681761745965492120653744540028710107944529264689365689345151791190660661188761107372618408638554529707897300025351614600825267770070191320652210580648748531387021142970371652874906050701727324967939888531154308697774891635936630316135134216074557181095174502130109575024218160761898841481741657125514168235197187338042203236451030738236305182904342560030565174283201421766995604108560992065153817928051256004712894928564607967600227859587838319109287540328793883573217128947798640616413924429429227508807457987292979683537613910931623929083420830698728611376595900102071666669924885219014387819698998425465322492188721840715656345211172919109619384228082770795103969907066542707323536778938244303736553470926586477590643630621614454078871075768941988198197212649484017025909907993238232495340509912350212318259566011201014041593786527852327640220432150849756922519256067272325670722559159713617625156944129863918837786909312923990136341668)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [166173459780896683451999504693614783522,11419359170176360268672364254547928965646003269,27452034149688306281544,29856974723799011426673701659520084,11419337386788370993688501205909732723992243289,93547390322090725171780549926269131161774756670554,93547390322095377144930294553942590392605363580000,11419337388782131857702071638206267005651070071,11419359170177658342886997961455061589726473390,11419359170176116760914877548568093734871182520,11419359170176116562831172045621568541387664579,6277847120231455776071544935685280489704237097479146745029,3644650234838872560057064107207,11419337379476967900534775611401275357690539209,109983440222614745822390717655264874065014176001229,766340586893911195189076399887494856930677870004415698,11419337381471134491995179287567721326850288852,277154422952948692408208216586257214681,138255939232536870584416698647663914203,69124399585317286805828675893178707164,307104351142024307969567965,766338759793857079575365822589592071922804111585979614,83083889986636094340876362341111606497,307104351141971531410648293,11419364614693987594987257508015060908619279590,28272909920091506768745141191053960367908217649070441627978032941730671849,1393966071681135013777837847963286287363312,9456506970121574787337265120356641258624953588,2535573237251068084749324561653,766338758946336205226993970029611440609377959190637820,6277847114750646164784856298616145096303889794000916229381,11419337386123432477216995777187617350224456966,93547211785431461605396878251916461325346456087860,11419359170176116562837217117693751617257418043,11419337386123107641737388961579561126224276817,11419337386123107641737388961579561138305641879,11419337386123107641737388961579561126224047513,1393962082455684558167797298788752600018336,625348784360476608943445587573241890099027957637018967198033391103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 76825625820456592392782973563604910987326969454853544494488867919879398868512748352194044167613929370986484598047691155505849457034345131913722484377608182717373452172808084511427526770582612950806144923608940866779533509609562836674750165447397366541053991880043262076841339365998042365812613586870762822024364797958132073869569351165373462599645853985228135417583704488492109320639749618561166249199030356843033411918481161973182664668513093367148846152273463598445284256185351545450948919444526074779480893575872624617989993520638166304151280151617879170605101802615321491578982881742529810401263778328746605778004359377612058713571625700333777652859649157245212040923782769863618460912029850771799921776979459554479347217997417324738767803049272915016992721539534994515491907092353956589434443690661540890057546802659216185956117838839028612769606397766422617359568171150480668220113253438281838268634930807383985394017903780504962111720774871166406604218114246662001403648420949747801714903596126701895580844800451705164931311183116443428062631352525763772833610171304496461460516116499910884091857777577025301170352195823706261173091527513841068039738444076585447344390994052934080175254146377760928626612761968337080931509313578324514051354471001281130595938567776781669178663626372416348565831782319581034104941644122677659295612685448322636560399011577853572152006651483539702570769244280033060455862610574211232877258796964522425860049680948115451344940466733368340835680528419271016190559676614208953949824708324370882296119959517891439813606407157501891890384062422513212124889344866233516374309270217653894614835626248919483526893112400907130974391965759607745482643113663649996157623957788741513356069919947462781894870369751661492658884471604423964052734192104443762877041897162710490922378723832241346171694511188509905988813514551392292673239303582614954251111916238995113915353620490515536416030011681884426988279497624193753544972133494172058478979453958022400089099587810017188039829701834218329028010082687056080439345257084529148033059458248449475347991715689216553127029798483943036538777021416124089955164870899461688172498155049701888876226111782580985980401066110110990940735248990441666713587385178796735922437692053507005794342757430580771292244987159186351104651959214502003344963241227974934037306340810717480218334971577187474634361441736202972010258102233498277457237933768263783769764092255225518918519399518395106537074268185895572744212854124755259354779945485631019433140347843962942461022587473348482673160088518662658281162235051135687700997949285447347228612887578353047587234581411197070269911282947459373380863599052234107228764350515285668588913908184017391997356949780912243277536229033652099673707237167085537117982938649361518483599054811802240336155757551800837685476766565885354566226121490253400628210638436171956289120280679663866514477885234957029730954087819606019498531498202441332478781985358356349920346812356)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277847118769998756585862935301128283787773638134322900506,1393962083266980913298021113474067520302697,93547390322085407935209501738267447726305514040940,124962523350801512203106679185605832301,71786506460147886157128891323620044401,11419337376151301465500130615288489741804514930,766338759347842194881074406562693499254988510383877747,83083646369913287366921568327295610488,23042055352555133149195526585757306,1393962082049937310339882126439119674355324,170161387127454901332107885152570388097,93547434923587768697524281010728100389751423446666,2292225108767660804200202050021423756127886,93547434923578463452427547599935772794224682938157,11419364614693987297846587459615287442703036212,11419364616689776719771860218212970033466781493,167497819305048084817698669675062669116,140912934652882389667612260199467593534,16876945707096785960011804034150211,93547211785431461524247431585836626207522040491844,4543804501660824354739020026654543,991013920283068505849352402031613328535378,12489408329086089689730205055845195754647465815,224883521871146326923390809,12533710338428981771783705806350588877701066588,11419337376151301415981318199412123263851835229,277152800152191964793673475789429550942,1043086267212306368038640711837510401571094544421209717941184917192729593534058826023794519904,10304058361208646221211225138442081,1393962082049719411130532006764174126755686,1393962082049719411130532006764176542674795,307104350097136416519597932,11107012599856605333595371543367794574813998959,11419337376152924117689544634620667514503999344,93547434923573145566660955113603090714271488618356,11419337390775405706226055362831146124554579831,25476509113259813967637035065782137,6277847113288564599183781384717666844138649212383707017085,1267801728500530117955602395006,421299188138418002297696208447295154541897207120915065344627781538,6277847118769909537250244469427754608612397554054927953832,533222284281731114432396714293819656703520949999966466838498027144074221387231070870003741926844563949875912640475135]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 21599460076127019630216555817867561491026793329240140351850948477420914308846700760579853474906300840569373641057555684889846803787766539541461840299136448092941031523802504357334731364255055959547967268162220431450357923703290391051431733104763678673515476460862356893232650957836900194646486170252500236866838799811879330136682682445820905262219075270999298673440784505938570633899111279824267810837255978770977214246550658834324834878281945485284981080076140663241311458914042565696706202397988573685664933880898299468297925945848582078971797768122335778012880961185891046086759353284967657838393507652336671790210635968426873179180464498606925257266460130286679386693517174350584691092282577050164237152770692670666959635218567501238606249441064740393466552792377159511322018082571858599490068282101657697840612766386804625300697485753434300661084870232759571390951284612002599618270203725858635666123049265331027987184755707645115914977287761236595764761084985074854807628517951020355261439514165808922236249475798749008756275842961319207623903707526987148091376015059970407614467066310495901007145092019673817227905123057460437224420445189220994642541449083758129715753274068411180139734721261359335267740611988684439679249491362884865994787660010666038739003457933916950981668034870187101823642827406668193983299012578865312761498908465467911208965682911040165261721181784981043997972439052574621885965491823189074396772552952007298819949781224640074945531069769542685942666968194163386219256725087759952697083557088403874068500192125603823092564035663390009468108551404954556291122074983284619990660668162329209862732126616065751269433727142321570477559642708655324538793325773973263829956722962147149734857595960580352764018726256111054097355155846640363489047232624352531623709389571026231810649277096098287677732619520974539646569060380777996318551403672763985942952978154324696487054023025166566716397997006673503405467309167053087286315897374664839553180844871788976054757914475624715658921478140291879720427932978842446866636518211187832248818874278855286162068732186712239792083314306927861171847424346419709683093090664315604614798322671987279338199395312090221080090122538560944528467516302546327239589671339674252010078128663891261154372922751443517686804091497743269217826556181101237259817463405282096069747067703779371868861338087200079665305169042379479543948214996605619070974420462945633861695676161880222565212529900372858408422349550950102678809000518196826569654009786168331972230565110338984773334194144838401374309912650820118928112238161755036430016210986837871631420480816184861824548116642311175404061832480251507679632387741296790333400680882663042634420425121460102967965920963108383816353732686714890448084868782194251794822386720805880534949846770413410014570851885938193958464759507062515440987257087460029898186200146730230044435054266410108199031717548277892357693742328521050192)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766338759124834736912213903637248150003767401626120370,11419337376151301415981318199412063867943989438,1393962082049719411130532006764167952281791,214005550966275606895308992,281713662087026933195387073,170161386968959889054020020356953682114,252571817994780091531137570765159182531,766338758946357983298476910098527094187671366991098052,6277847115116155443940934266999291334039759626835573911749,11419337390111441022778170329317180092386848967,170161387176989433030284199979258523851,51428246223551343984521878228484317877282605008484775937126606,3451291181574305669307225941999262180949535518373068607691935768981760,51428246223544766379545876608181906581214708857464335159669105,11419337378147739667027893724156718767764812146,5665004580070814318837735978870749604249907572,766340221518518217285337153316918346527397122751771005,61151384419653925319165112859818242436,3090490889243560013087712008108500001507808498622909992265976466854723414542692750,165507384894864844649883838076757127570,305894981753872993952641430,1393964742453228399231305162919690393039269,8544983083797515142347294454690141259176771643070115283274497275601427473206504110325775151313347,93547390327543218085654765005336117779602196410844,15543233682906275393811104300112440701040298088920491104472087539752438437706237620723,70000501422469244349695518363861763051435393452958557219260034922899610932513909195468990891718259199]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 18209159080721263883013325184355846815688745227833302522563667144634055389746588319438112084567110333901934909979394852278381665690830055210019690595054348680932405764668794293359567382862717925329256472392898206554112096971359789679053116084984488900335229079989657750283123911673869137926713958990810745492849167550823266364557831520239460498530955690233023961281069822146885936933350463195865949414267998817331433562842514624814601004797454186997438109126439764936848402681845279925486396213576445682782089287342911637564357509651721995070651676009326841215120476790220664187365847525688864326163032958581863009869338680221422808743753814127097264087389087268995335406598450093806896336237612582109367999034333803456880763072487928401305330742728213264922333736733372129005456733929357220892121276070885346681830321239725726332551002996751929192045408552461050932024176901229218100472226622878151540515169045029666652779832344681421643064359455465238204172592324085462185469538573307564592724214149491740152746355396511612529849857472122147953237243274667250859600282123295552649989973027735135720145678072013534126060945484312940296522893843145092077463233556214449855090384518405996486072316671038594316563603364118177854448260520392944226614854740894380293814673348907887949086087267387798749117338925019250102399448492546471835831850413833528311177741982945940873554173644419244962831673383287090269296304448614120232789873155096894077597445385323062990515740549304952916069426855955021068853065805720800025817486218722190867175644407590437776463206585506594617223406073146549359322848811863399623798584740461382934492548951058862564823810203583746885260820068962668624375464321605444039898642575083950047142043993887787744995107275246770569616580862326897695511760845999863486884427554530523074613414093647515684604168103558124049288943096315225685579894068780890109083113469096451410227029859772606684347433513176081064350953260436391181716051521619847205279872603291281232844334927016654788893078319281771923532689522452841151394963397954205367761656534451736871141296407883240012695466976021737790817331627391114884014527125096912197686719155212337425517391728249428310300884210341429757246724969378908400310162534092350506397397965025448613121162654177910119927284591029937599025248710196585630667810337512954157478015087612641589358584897068913197165574720073850087277728521057160643245562248959338895115320965923375658316421936259792871490953359644598132561070844463142268837318334230377125201906697868789414768181962062566156653680431711917192112261699739829332782068191023869725511944828495996665946365993836249360505169198674291436211557044161335348942808908349145330246097949138488936879942427058725745248475322308431197187300246192716219602210666962228171851187408)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170161711725236722273099005902134915675,1393962082699113097164281032961949785076317,6277847113288609200671519908713983814992394761537753723533,11419337378147739865111599079529291379085619880,170161386968959889054020020356955026124,1393962082049719411130532006764149967598372,93547211785431461686506708416673483298546795328453,11419337376151301415981319822905765535723992030,682503003356964839101087159420795139955049331547845601,1043088755285667957267762062827549648277987511073686978944139309071663042892733771266839688169,51428246232531905322902931377945915552094234101462312118301695]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 513853187539352926700237514869486334303915502533057514273282017230901998889838668789741277951388481573705947103061240196086535790263580425791175256874931604297575504078895764369937842675223419849893576188980752834803163600665030298231825494288171104963067076302542980380235932774159370009830550121154385233447652514475554797700470384134742565534330657577862461542105642844582484138114392484821270989446265921495915492702311473098682950078946530003509165323381605668420804826267730705688215678154296028763824585449875794080769559610773249024666880353797367661164621913957680774098876149543073614678574315497343175545705452097404049863882753305997629994818812205371601916318432563821767779737550714138407334269251621236256748755307472963905713881227130962105188786382158829158807844363704740741838545487344488254596254126302649949075595600449692877433860392701278840274699410494598404809308116297883554210632145820415410984417065644170920153743757551404220478539544048297302324010127162410577239347976416974015050648450997692246667337058682269724607402800443693233887108330417737032128661427860486666399251118567536478066461358836161984767198482864754654003763850440654957685657982993499726724125263722955438995901545323697913185301042796769221669668290166931211113301537485705089849353733538149404004707323874396346527203615574678321760595418027291789021814364796499404119199680686681779876710409615886265232253176174805676906592360888014250990808357819748246145953414039049411349058219153270236210611604218194824091699778856223976893279302839554899927708337696230346712134096425912637351900794238116933873643138891424895280265697740523718287018103239881136420972488043136842536933690830073521034089257515377350406110056764878726708368755610776595858661891680399510242211961919947319720738391611487309920084367436858568984991722801806290332302569844135827267099726500661056333376482667033661216047655385681155385180995533968923051743469483240489011040217308373105110786985085401326303709677365259695968112684740883512212158780894249376011659863345510479948951126142501793730712071602243953254361895048461967549411350153881279427175596274889153140438544500284913778969775065966536007831039417593099935355379312307625938156017381292997845759353216641132705821509532162748490560561241769936523232179096280417551193407161715969733940974617382177067620402858719730825544213603933206624781778714895133050485319236484328238955977614604101366151114684123655092599883562250675391203992242645579923038438347963492352609704786437879214619193935147438070463374022639068114710268985376683600739556233761714934592484980654412472670691434425703220073910265512147302549181030215473807261753818712102045601510343338547925143626843782230661662140137029923286708230233733633062529)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [170161387008612657560711378762254464074,170161386968959889054020020356951487813,170161386968959889054020020356954076523,170161386968959889054020020356951782805,93547211785431461524247431585836626266878756828640,421299188604401421043046509670944982034650469789718523756749829631]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 16479707080967502411968793647640463878085933552281314586298177358076407190093327900290042118617455079130097356394114767955252148245312121859201365539923163343116838306317675592467467290336414285526547204904092659410475978108067195811110402527174284197946538268494197600134456300941399638772586810831247232150334892009617155376469720308124892129570966754336531231649113837987043008809442419861434859955913735558983357539092743729364026369460747027424978214296392014748058898634693231238779033379530747153247770376826483606725510050890359269641097307080652738535456879613109814755638307434707231732905350839754876755655832241957951383722358884382570865735743973016595298943234896631119246190348441072107639938064827388076273799155949975988051661484269004031299541611725419012909995370578651884677140666242227427671778096788562229064305475511453394868015851825937875613123906935962254408312885160967208938901351804777149804964438508010413144652541530237746123593376250251774270105041985950850956104982727160799149448982533104814880113650968425817365922711880425765070990098026569229536596934294754145918825273393395741033556611214222909829368103897603227897582595816094605023334759694202082504759852770190481875526404191001971995649882544648047875097148474402444427950662687136162033113693381193982702103408906641743180582344626727798175592893411797389438617957429130044088890957859182845052062100881330906392827747530699200793584256148676976250904270634074045940953179912859016252281826637249220560000636124106082209050407536795977072699170763896341669932200850831387422968892172059659673993933825614523212255763431989398596590638980824848764778137320604171942416678217970978068045924156924572585785156936698894560954297696334084717935944148785974227043292484435221426330424470303479504181271419024069451167999004906710144221499351730557880420908834409240330844584681971212886290309920903174714937633902472885484551364985279604004119501655883636261062553252576945307864448469714372479959547191716082059322753922895570430708176715336342108000211692579745918776450581465897113029174335279058470434995991704903904526092621657689794696136636249429965977863527802531885140644551924975498132162819421143902441145112645325027971263779959153784468579232014086784352183229424404739742014138073724034345924112166642399722156783868819866746946183317310314104508280099056880370005136290758856925162827165961069806903987979712294239053679968983391225820977266838828380352649684865887484030372087849352351322866498016514699526959651043254727445167224347061651296305784466260564401829004753424089682183473248619181844042466888844160167243405744150488338483183668607750437548269272058301430640614583715595458802260224199817348110581293368791534738776200396292540780)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771653682734361456789553266243188]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 117 s19 13824 (Replay.Compact.unpack 117 13824 294749437334787549409892490331592482732109030602954229213643415037417401991433146167733748846908318215741988389160426156243101701335435561352062245585744556127530032904094292973786737268024059552826805897607594568741065538620753052059910679532122867730745988505075640835585483371354981248806165292803541684129596420340778601768154237675018985359052268647395630494426805579108842492523910428332547614117014512960431382907862637806728744733939995054959801849091941836717023913308521934700482504066442509673348632685194548084167878830468779129486169171239226107979426511334315519725926377255807202496670556456696668408794649995641800)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714988402621547182311736930663734278519486387642861950938455676056240128 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13940
  rw [show get s20 13940 = 116696714988402621547182311736930663734278519486387642861950938455676056240128 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have bit6 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714988402621547182311736930663734278519486387642861950938455676056240128 : Nat).testBit i → i=158 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=225 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714988402621547182311736930663734278519486387642861950938455676056240128 : Nat) < 2^k := lt_of_lt_of_le (show (116696714988402621547182311736930663734278519486387642861950938455676056240128 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714988402621547182311736930663734278519486387642861950938455676056240128 : Nat).testBit i.val → i.val=158 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=225 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
