import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 84122371432581) (leaf 7379382255801213173892)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112711552966797)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 114910844690577))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 45631141994499) (leaf 14844950634499))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46730922074131) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))) (.fork (.fork (leaf 117108257235091) (leaf 117108525670547)) (.fork (leaf 86321931657349) (leaf 117108525703317)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117108525670533)) (.fork (leaf 7822230218758660702340) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 47832447000599))))) (.fork (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (leaf 7896026202252887867526)))) (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 48929945346069))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715631349911)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101715631349909) (leaf 101715631349897)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437539397651)))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))))) (.fork (.fork (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 51129237069845) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230797)) (.fork (leaf 121506840682645) (leaf 121506840682637))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122608365609119) (leaf 122608365592719)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 1318945)) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53328528777241)) (.fork (leaf 53328528744465) (leaf 88521357631641)))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 88521223381137) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 8265006124671624741008)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)) (.fork (leaf 98417364983939) (leaf 124805644050563))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 29139809902627) (leaf 55528088969251)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 125905692565667)) (.fork (leaf 95119098552453) (leaf 125905692565637))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (leaf 25841275035683)))) (.fork (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (leaf 6715398561535624495238))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 8560118009301034123400)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884478223274941366282) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 97318390292621) (leaf 130304007577771)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (.fork (leaf 97318390243469) (leaf 103915460010125)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044)))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 62125695688749))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 8855301943827497287824)) (.fork (leaf 1466419) (leaf 63225610018867))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 33538661720085) (leaf 64324987297813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 1515577)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024)) (.fork (leaf 9150449853405433594008) (leaf 1531963))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124557991190806554) (leaf 105016045559979)))) (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 68723570860077) (leaf 68723570810925)) (.fork (leaf 103916399599773) (leaf 139100906021037)))) (.fork (.fork (.fork (leaf 139100906021021) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 69823216705583) (leaf 69823216705567))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 96114251527134608856825886) (leaf 140200551866527)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588483047582)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 44535120453641) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 119311039013063))) (.fork (.fork (leaf 128107668906183) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 59928820162635)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 121509793849541))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 132505178579145))))) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906966672) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 51132995625029)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510599237829) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 48934106488855))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441649815) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 67626341195851) (leaf 52232909840411))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890978005) (leaf 123709890977949)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 122610245099679)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 9371954918370892693662))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 141302345490593) (leaf 141302345441441)) (.fork (leaf 141302345375905) (leaf 8302034753247350751392)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 9003074085041039229124)))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808365639)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65428391780423) (leaf 61029808136231)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411765419))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368015970476) (.fork (leaf 1957999) (leaf 69826572574827)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (leaf 140203773485287)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 70926084202545) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 141303419363505) (leaf 141303419314385)))) (.fork (.fork (.fork (leaf 141303419314353) (leaf 141303419117745)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 9187586568371679461560)) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 139105067229419))))) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224719069) (.fork (leaf 141304224653533) (leaf 141304224522429)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985919) (leaf 141304358953199)))) (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 141304358756543) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))))) (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 141304359002361)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358969585) (leaf 141304358969569))) (.fork (.fork (leaf 141304358904033) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224686305))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3326217) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3375377) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3277077) (.fork (leaf 3211543) (leaf 3277079)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235)))) (.fork (.fork (.fork (leaf 3490077) (leaf 3490079)) (.fork (leaf 3359011) (leaf 3211559))) (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553))))) (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3522857)) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3440943) (leaf 3457327))) (.fork (.fork (leaf 3506479) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3326271))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3195205)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3424599))) (.fork (.fork (leaf 3178841) (leaf 3178845)) (.fork (leaf 3277149) (leaf 3244383)))) (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3309923) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3260783)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539313) (leaf 3539315)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791)))) (.fork (.fork (.fork (leaf 3506559) (leaf 67)) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 12214919222) (.fork (leaf 12885426183) (leaf 12886007872)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16644104312)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 105562780467216))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 116558433779736))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 95668115193886) (leaf 105563719991326))) (.fork (.fork (leaf 123155906297886) (leaf 105564659515436)) (.fork (leaf 105564793733166) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 100067638165556) (leaf 102266661453876))) (.fork (.fork (leaf 105565196386356) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 136351522422836)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139650057355316) (leaf 102266795671606)) (.fork (leaf 105565330604086) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 136351656640566)) (.fork (leaf 139650191573046) (leaf 105565599039546)))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 12885549120) (leaf 13893107776))) (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (leaf 131954281152576))))) (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 136355548954736)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 42 2 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,151735020720140,151736094461965,81369497767950,151738241945615,362875617185808,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,182524567982107,59379802542108,340888606314525,393665164447774,464033908625439,85771840229408,94567933251617,94568470122530,376077273894947,393669459939364,499222576205861,27651248166,57720213544,62015180841,53959954474,62015639595,57718050860,62013018157,178140481753135,230917039886384,160547220000817,178140479787058,230921334984755,477242008440884,477244156055606,512430675628087,398961164933269543421546553,58794086458,55033827387,63089512508,63086891069,34536232497912903700543,178141555494976,239715280654401,178141553659970,204529834561603,239714206650436,239718501879877,204529832726598,486039175204935,521223547293768,521227842523209,486039173369930,521223545458763,21745864781,25503961167,29798928465,21206896723,208931102888020,195736424386645,208930563919958,477245765029975,208932176760920,204533591281753,270505364787290,208931637792859,490441517404252,486042933760093,486042931925086,427975384820241810414702687,244119770468448,230925091967073,244119233466466,261713567125603,244119231500388,244120844341351,239722258862184,244120305373289,525630184984682,521231599505515,525629646016620,31947657325,33021399150,31410196591,31409672304,31408623729,33021464690,31947067507,31946543220,31945494645,33020809334,33020285047,33019236472,26576785529,22281818234,3664450022650534889795930886267,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,266113222611087,274909317206160,274909316681873,274909315633298,257312835670163,257312834621588,257308539654293,556419732115606,547622564827287,547622564303000,556418657849497,556418657325210,538822176313499,279308438048924,266113761120413,266113760596126,266113759547551,279307900653728,279307900129441,279307899080866,261711418069155,261707123101860,560817778692261,547623101763750,547623101239463,560817241297064,560817240772777,279309511921834,274910928015531,274910927491244,274910926442669,279308974526638,279308974002351,279308972953776,270508584964273,270504289996978,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,30507002302834934255472677865918653,3723878398533908715133967536319,35421856170492501987521,295012731564574974149791939,2476109802223759500190707257540,3367337155829698736959615799493,311907879299243541086212295,23909610725211147210952,2416152778,4026765516,6174249165,10469216462,36780085456,38390698194,40538181844,44833149142,3490025688,4026896602,7248122076,11543089374,37853958368,38390829282,41612054756,45907022054,120960507810023,129756600832232,116561923903721,116561923379434,129757137703147,120959970414828,120959969890541,129756063437038,129756062912751,411265404080368,411265403556081,391704363136410020340699378,31289353326164871090419,33650536567599693697268,33650680682787769553141,394124871286943072905269494,33945864629959086248183,191337842970872,200133935993081,186939257491706,472847183614203,481643276636412,468448598135037,481643813507326,472846644646143,481642737668352,226526510551297,235322603573506,222127925072131,508035851194628,516831944216837,503637265715462,2525699939344351588937154498824,2525699939344351588937154597129,101210296587,110874169612,3050428136091370625695794991373,379619974628471217820340495,2079965361398734984301899256081,111947714834,110337102099,111947911444,102821105941,110876397846,3733767402735228284338795843863,301058541290304230181179673,114094936346,29856974723800339790458176694391067,461828554846805744978694429,461828554846755158853521695,473913975381508598435877152,494455678061052546466844962,2416735834053376898483818205475,22068380863841420033864592079065380,2476152119350389026202514690341,2476152119350389026210031046950,2476177510334592010144664064295,113021456680,82956423465,2981099858849717077200128315690,102822875435,3050424500902124420003460845870,301056917940763964056211760,20852783344124462227777016631529777,24989077512599129068293972283920690,696978715322273208257674721511243397075253,291385511383846930658562359,295010370147117758516138297,85080409585223917500413821525277937978,278084965896596592349352252,291386101679666085457367358,102823137600,232141651959884472465232193,84567363907,116242747717,30830500685095895032031022117589319,102286266696,113023684937,102284235082,110874038603,101210362188,1709784646780773366659653855012440492937550,232141651959884456358908239,113021522256,83493359953,478750269027835068952154450,484784271504135513069195604,3723878398533872666537954611541,3070237586602510439716137668950,232141651671581512439763288,101211738458,267200943162201960253231452,113022505310,3783299521305122794240196153696,470287788290532664729211237,8600633083084023788327799076557160,470277161668759962972721513,67797605706495997883648211980384342381,664302963572076130396118206641637491347825,3070244840157428127491185906034,302266286590364541470970228,102283776373,2416744297419774144189433155961,24015571433298488652639064568369530,302266581756288517379789179,105505788284,3723877189608053071708579172734,70456386216624327301416111297609929087,102823268736,3763492480381354750471275680129,111948763522,94768894339,28337477658498314113412,301056475002715806500065670,3050424501049752422387882791305,83493163403,111950074252,3793203041324257920268678074766,102284038543,3773381483992414502928971338128,3783299521305122734857978089874,25475964356764217491936660864536980,25151445801896717317554086385226133,82956292502,3525797111177821447951515521431,83493556632,114095002009,2941500292524776632087035253148,24015492156778941603716304036172189,102820975007,3080149578991026791500423827872,116242289057,99062419875,284125610047548079492993445,295012731672674566863458726,3723878399419406515654096589223,10385831768338971542009828030419369,297430878405763610013012394,3050428136091370625695795515819,3773381483992360453135567819180,10304078169458791172989369094705581,25151356650877568910254172615152046,114094805423,101209903536,3763492480381408740881655828913,302266581756288516842918322,555392668548685884668290331002590109766068,3525793483219698919142050632117,75729922594317519256485578309858745209281148339661022053994952,24501695552863879513411458949485002,23203690671332491853376231406244300,101212262861,25151356598886822673028004585443790,3070237586602492414317411733968,696982703330798953933988280747377105998293,3723878398533908730519077163479,25151356598886822673028006196384216,57159562523592106204728568221783953884,308312391481982579375968733,24989077542822864908519858592584158,70456386216624323759461067773664432610,30506011840789780536712606355067363,372358007887384040822149605,115170382310,461828554846790351815905768,3367340786149004507199608328681,59818018515166774244110451217749119469,24177890131257704209623073411109359,3783298311641415349487571767792,30992789678531565876414272769593841,30992789678531565930457468298039794,30506011840789780536677421177147892,479948568225676996370371062,70452816175774495827795735522111001081,24989077512599129068293976579412474,479958604479581744309408252,70457359891139638563532955323616924159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 40923785266095934839626397504654976381980037176723351309095037294670353521648534874671474015844834004457357579328146807325297188344311341058822559299596981753788746298812022616573124407866466145458931954153129300150095761810896010743644391233092477714864992120017015367341980934782081837691013374753444646755897164822140575056365829313263703518271000544481958949843808333501073024900708300477269795315296994116885904277114621686020183108110522199564787577941256064978464111663900331946330515074326307043843802493909164321413209029424357646424651157132766085798205708585182473853693145412694574395987275477089409217577109495260531066791436662392764705807208472669842510795561797851774526299344661433996751781453872957554365758293065401900940379130321186255114391696558644753705553670424505880985964774696502160718569530974829636384416758831385323556287101935266650306572934539442944959821258797531008854409853379465575513690491284760840836437007797783915213308900670128215376548458050619761415832764664747137515631622960954540441170700422387183334820718426920817895989145878247430772092921914987439197087762500011400069098310401337500280022374340732109507310777894493177171673640004524625237118281940482961863050911668675118950477511244137836201768780278705657169997751719638094842696687351278383673925247670006666984025691411935316092558349903447768492739494072390456365159669752663311253430511304845013675846112565308267414049297290103350294319917914372682485118701116666764956083175282419937214604175046863204874173008500486410326633358986673963735231123370565544288266297301508537192526573856048279988314570553529317196763688354454266944179518251973448224677641336717618537464749341689100042970932861507518064888778062276297344669311772669091543892624317568995944081155903523252848904192926022677123951851834966934879243618455950364619493341208944738950832095951488195814681308169975811855886589140080979474213001615517280637597029358089840494575476518248860161025045064456584881080742796290376167314678046564057391240606157675070563684328437012201914173338251984464862141074362684368803907575777074617625785925005204805483283319480002119430383525641913202659968604441731032955348896209287874131905315870967920445325410558930673967609648604183099633542200584737684470533264275582135941031231896540266854429202120312133297592573756150113981805886605712099260759882822657748266529906287656752325953108903414850997060089825427573495607706257969913843685586324575742392775670718563567501643206313588995313535330168669187772093158974217374742321305946225737485642576447110364853610470142121020637080385233557379036132366601028749988646133406078985894329897061206949553413574250730179177597181419350297800229781521306148362943552822336416065420293905658035424052374276285917633585444130633396740571275086721452169017406452027479947856884416788208569158812750879485816748420759198462294362418646915702483295354343840645768944609133967958713862898430650626516552124286284530125398221266068792828589374322183877003951382895130180114286415258439612306998633090489921716147074043248862061659619909291454142042176207835347364161587074949226667719656743532520183244783761961930952861769984046122028238189498387113583216703748281584077708033113132146678048522472742158603778361080152051603012690816686742003112514766700340734907523006173607714928933234821731996689159056293887569211047207540349627918674785661016680274327912817467548290602768702012456064185900913906880388622978732693638852229232910611981561351153276699813652793939853218847291347407471412747521553929090949913332448709389603918050484975347424383669577301736410073704496915592788527149591598852968602461826685937639885089555445537652946600854889830288852171000663841431467304967669151779711477743382616956532889847860311401104268828957231962121531554695538325596412878850773815206116768827611310713069240720219033208078458767933436276810909199513466520902504157726875017250399988969637526753494104327455157460390916399724641008431666409003787392882850084724761214969574967419312136520354805374394922592914385585366887834163131183222144150433030237515470616061244865460441357148748376361550420188368242079767792120747149162494089551678912605023876288152142117619733461472398770450643190109866206321048556184408505469170342842062454381489821434457900545551598794835970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [110873776640,115168023041,3050424501049680358194627777027,116242682372,3773381483992360453135567294982,24015403004544226530929624579445257,25475914766627096899847914417197578,3733752895034952956850417570321,10304662541229516724192954207572503,30506011848043778176258150432543256,3733752895034952956850416652830,3783299521304960605267365433889,25151445798269497118827035401425443,114097164836,115168154150,4129908222390964493305439719977,3723877189608053071699988222507,3733781919733707576651456385581,3723878398533908723922275439151,3723878398533908688737902826033,116242879028,29856974740725743914825768682164790,3070244839271966393155766751801,3763492480676610742045980365370,4080536903795363853606105649724,3060284498263155432327999656511,28558900509164714133691705498047043,3783299521305122776637540635206,3783299521305122741453168022087,115169989192,3773381488715303467134850044490,3080135061402197639036995768908,84567298637,696981374102783336583550534367036677165646,24015403004544226548948421135438417,85080734083956028483959120700346536533,3060318349957280364977865232982,28883270503974387380156560709915225,2337507665930509660763399033434,22717170333585490824875045145940573,111947453022,162184964378319173067663356096038965855,113021063776,374776154674522877107835490,3070166259093691429063660081763,696978715322154381729348540043094071054950,1383073708244919693518825412262765475566185,3723878398533818651929728488044,114094019181,20528274693986792055417306857509486,113020539503,302259202175810550217937521,109799772786,4549820300882864046527025410208304708802712179,461828554846790343225610868,30506011840789780320504639868670581,24015571418791378817272311907095159,24015403004543193405155310282773112,3723878399419406482655862362745,251480184924657299323392634,25151356598887265412911167240442491,29856974723800044570495402229895804,372366714822651027402134141,4209129124560900398920001327742,3000909317625070300434263118463,305895129976429694563029633,163514598081719703039442622885966910084,34831632655246777520774,3050424501049698372594478256777,111949288074,374784861591768861665694348,3070233959382329738058779628173,454574557099129818909020816,3624823851101936661010415194769,297428516934256594264887955,2347400303698572666690706477717,680645824944624516937202231289189549871777,10385851611652834860714722671235752,3733733552221550857218802979497,489630011036498777707057836,3723878399124258614864468775599,3783299521305122770042350178992,70456386216624325530816945786311742132,9317956058027188911068416241286539404453251273538647954104,32470161148251430589114,454574999821002989960434365,29856974723800339718409370964759230,3783299521304906568672933286591,3793203040733890052314860622528,29938104371886057809117016161915591,114096771786,28337117550869238256332,4576057476125528782,29856974733472189105270564448539343,33649779844097590301393,26861378024972473799381,2476109802223759500190170059478,3793203041324257920268679123672,23909772878986988360409,32321614270791040504539,3783299521305050712447506158300,232139437269527187454071517,34240472037204135482079,3763492480676610709047746138848,470287197922664710911759074,459410703171527897864082148,295010370147117757173961445,20852545630620338130295177129366246,30506011840789780536690616122512103,33060384698677232177897,30507259758095331026126583596061418,295010370093067964573192939,2466254643221995685269370573548,468280382616925646485327670351186534470382,2515763782460643948986347033328,2515764992124333326563903804145,2377097571032919215550838608626,2515784337298918632445968388851,2515783127635229254868411618036,2377133843235266664079709704949,278084522940520851268702966,2377115705658155273135950140151,2466258271770738362762127217400,2515764992124405432545580159737,2377115705658155255530879193850,2278072040624667082946726859515,2466254643222374073399976661757,3763492480381408751883483222783,34535655966782998516480,26861594246142497985281,34535439789602838221570,31584104809011551474435,29517529023204852634372,30108185121534821667589,31584104822205691007750,232141651671449569433359111,340930363327552033328272136,442485446296811935570006793,442483380261475680100225802,336094069753274360757031691,319167042135229309839872780,324003335781555780356018957,355439244482743809409618702,423138205676134613663027983,272040779628476411782599440,308303831273901288814711569,253902021312832249476518674,454574999821002981101966099,379621450313938522672108308,253902021276796855387788053,3070244848864345375677988147990,1267801729533547841065361478423,1257819624170995367112986006296,3723878398533908715125376586521,3763492480381408787059264885530,3109856503562975099229216084763,8600633083084024328786146398638876,35049271596843900279592537636475677,67796956609947007405797159546214552350,696981374102595161235098419262847787504415,493256788495342665231176480,493257378863210619048629025,488421675800973269150012194,4278468282136083506145896502051,4090272371908672979719595070245,4090296556919147956344774660903,115168219944,4248735956100614165207198208810,113023030059,4169524719433412293938318611245,475112864947218479671546671,475123491568991181428036401,107654648626,484794307758040261008233268,484794898125908214825685814,489619974782594029768020792,489630601404366731524510522,109800559419,109799379772,109799248701,109798789950,282920816586847326348251967,282920816586847324200768320,282920816586847320442671937,282920816586847328495735618,282920816586847322590155587,282920816586847330643219269,282920816586847320979542854,2317694585100622575629924045641,2377127796244516975121124037450,34536232493511633539915,30255578934535570723660,34682797512225863111501,4863988760683451216,28337333750042583896915,28337333719256258319190,36602663928806581244759,37339633152164432024409,20284796639806441709977091107197789,454574852247070182097589087,2505892906980683546669371757408,2505892906980683557664488035169,295012731564541987458782050,19797969280834683930549271726265187,1901686277344567759719668061031,295012731618624756815860584,3723878398533530386369204687721,3070237586602510439716138193770,285340734711818994744169323,302264663006639271734514542,30506962616218127946426125511299952,2476148492572930182314990343025,2436534410725430145565474788210,2416735833167861145145346495347,2525695107773648276458404778868,2416739461273719756116578145141,4576066273292424055,2317670402747001198388252251000,37192960029468036305786,286545674791597047582167932,249913038346299138246847887147439756159,167502525477800362327216208234809529218,232141208373131048906036099,155537688445777277531608459808732091269,1377629194593401295419422526826369738511241,2416735833167915194939288753034,696978715322273227600782983254887592301452,156867889997223168684656616128699700110,2476164203885642158507327034255,2525624985795799388758018593682,2179039251643550627919248626579,308312391481982578569745300,308312981921943310526550933,32764300128355721909143,2476167837747515523384649094040,3733781919438559667073521161113,455783778066684812883104666,1361285005128513589723976244844600268657564,308303831273901288814613405,34978161647371867460510,2179001772729533281170834887583,411048357058066173695497121,308312391481967185406956450,166172485670591416561271010844742587299,1399406601462274136352246328366729336624037,3763492480381300689674970960806,277154422952952319775224271699651990441,1274163412410282611471123490908825880368045,277153449070441320806481346283101098928,277153854956322717085961296525457658802,85080409565402373451361176314947867580,4129908214716200112151453111229,85080409565416876133923917786426348482,25151386309447765522154606459917251,696978715322273223973710376501422668944326,3070237585569438710798272664520,28883300214535773545715035251446729,443691420259010822885675978,680643163324250194075370870743721303118796,80426731772140226843980076709401564111,80426731772140226696370095322706187216,42388588039088110638547471222378470547784763151320,25151356591633120091309052928168921,24015403004543045831202720606360538,1611704907308857890081905950305162598585307,277153449228916991009379161167478526941,3842681951956134581177951196129,2476148492572930182322506863586,29856974723800044570495395517993955,24989077562165678022353925388538852,2387020430027524740010880668645,28337567983399742739431,15578673405128584822055051307127786,36601709328421623698412,3921925832277013384419533460462,4120010748181735229525384238063,80427868072397680304756257846635303922,277153449228916991009307096971806905334,339717010757789053105083384,282921259308705095377490937,10304672454427731070294098092790778,5397411971244736611456535433243569084359644159]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 594944429622708072407093098692600047236491030815512807283791888301043724610391588570054971182574118672959851178218356559730898194058247148908991425840576738396124804671536782252985464012092191680805262623619644945765846921774222178373335291654149396054739796093549531424213507004694630663240262869317714743026595302677951131023422592376059838439924232889649086075892097639066160912966008620236828607101982085097854103195212806655803796673149219250255587273915893247170192292708077631036446739034319653942531142519638708129901333658334045688828048533612518078413322953453400695686149933293316807341089945569885745042923757794823607247209897404727066066097637099193459945243202573306118328274323741606245553305682633338113821625464951021112905021885916232188936985768508436840261624460437145252886122051586420194199469680048267516152626344837863414409246822737976544751272672227019481913161953921261152089583327493969759040661015778118975957082637282096984818014148830002606628613205567887154665890742007938672711254178485644288435893858627253269963615560938335601309709562652141603040685787393124300622960170315031044715442607981504730782123263004965407712661542336337244513452884065160411816200880282486293248801071467879105622381823299354021444156413458514745373373654101225390708074951353886884858177825940798687221082085037844908670292799160121586536494616257636878853126118679593887825725306378942377346661881475632973188755052380592847669256348978485188941938063918722533817255745216516203730860776996951768146438670725523695931087314020334207700820711344841703137851525568512662933762348228627624065711562888482255556408828501476953388447998904846379177271322715840904228804993393259819414710649193790551538981049900284039099693958711026394050836346143141131608080645980992606864088920429233620393021344195620898726301291904091883926274022325123160419636573132099502141755568210536481069805001146370734828916528372949367672616848540060882332662860739174286146353558692454147464437940741945926431601783599254634450024162528774656101670138390930659431124095122510106595294148281312005369741956824770119088788029732080892758012756452928284718659590403713145951895491748850270078678121499850934138949618922604959401816601636733849963990575326268457056767576909649789603406074913824549439622798975462792623087802095292548528745679784716815601896891273401202359328153850170448161482118995954810898026885413576119651929824141534787038010666108832262171078243822911988134266608229043612432195796750195173441813150029621484941850430551705396807738449521058942410617211087945777642214802759848658927167851270456404495275966728886152879529627322278609290319931883697554273877961025192145536634134272621972700904412949673997398911182697434053556045812850648604744578546445079482505488318851798907773918898179952706641433239148093682741563979114588040290474028877619023550785546030006487759465791924049548819544093234834825624780249025445896386462640865046929859684348823406867141469802697802947961924812544921865656770497308922940523507350950617426325750251839101916612510259191632391327435905082865505354183598693335866724664453914826393651562658443162679214916548161210787257613346710062781316792810429771920693667496274189454523056262123937426719804468460225627852864572192039023851644306371604782367480642042765932772712472205953061259540343286389066784856903865092034943292965972756299850938076316523737659797887907863022640080545391935025298977118950298316175161669986757111022530069024347090072326899032103062850227377249771868107486201598209078452418132285154003453674353864903904676039134082546883061191478147893722373575852498002598803835349805289378032570111450632729992251929803724761250952706826156183232215251670507869381041903257391153007980751995031959825077387904773774578822315385302075311338700624934796446880359825384713471212574468449835089130204034049051795407282027436106582852976622907566802498282106716294282477671884477917502379127189056130094774069295143297238303150)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [80426732138609165279380033112810230785,1257893376615039338133994116098,658865095573719212305854200108931993080838,305890702469599640033039367,3060328028448395935792596390921,307100218566825491315856395,3109858921414632362678089487372,27599608148458812937230,19148892559436573398894741836928015,4040787420632753455921579234334,295010370147122172668810272,155537525928988365603506984596575097889,696982703330828670540887690939094566999076,287759176754973586400646181,287759176754980183470412838,295011108088942715088802855,37045314008291889779753,291386101481450518387627051,295012731672674566862410798,29856974723800044570495395249558575,2337507670653596706381431477300,295010370201160965587342389,1328615238961551985241418645183443440243766,85080409585200949090504828480282989631,2387034943336042406934912078915,286549217611371284277498949,15578742729772703643040896451089481,36455018197933184128075,2317670402746496790831940244556,34831632655242214118478,277154422952952319775224271699652514897,2179001774795568621825156584530,295010370201167567220511830,276876335278945732292908120,19797899952564673418709661704131674,2476109802076023400422259463259,276876482834883922386097252,3109856503562993133419739550821,308303683537808117436683366,10225193418219527299371861103900852836386578946086748230778,3783299521305176813237878625403,28042438110221288936573,680641837260320210849177688211651086849152,10385792179644418643879110057628802,696978715159984189434856885181354175927429,2347411190672353560814115886214,9817686570217893435538939128550536,1862070986719092325309359887498,156865536980183764192241651472345666700,1285060426603059688532029074533869735122063,2476152119645536931389383808146,33208084954392925541526,67797605706495997293460516603259196568,1361289658887149247086399658056507480413344,25231862298595339648673559995782306,2357323175976059072650696004774,58490900147502390790198005455315539114,3060342538067312797528396534955,85080734113695610434880810926969328813,2436561009897618968197820126383,276876482852898333780481200,3836152894397205858900489783390719197829010609,24015403004543931401038843736167602,3050424501049752422387882267829,2693894148418124077380078539960,2270449032992933821782380903406934020232385,9817280525885007812789975659812035,1238086335986491268133580739780,29856964820279730287453196325000390,28883300220580402643788181124977863,2515764992124459475741108606152,34093618750726335108298,305895130084535885419648204,268414002169590742817281231,1901693530899485447494716495056,454574999820996384031806674,2228556853214911784722152953043,167500902667128020416826783050263827670,461828407020607583086941399,3763492480676610735434146157784,3050424501049698372593137063130,168167626293139806569753700024512582875,3050424501049698372587767829724,10142373488557809100456557798528226,24989077562165678022353925388408035,80427868191265314913304215336900891880,24989127097901136785827552086332652,305892768649011490688341230,3119751561396466806824578520304,555407955725550533873889756378362844353778,85080571794990405781694210867874370807,24340010752750362402902629859857659,74445774203715787254945616538280203516,3723869934872201397276067009790,1252378030173326086046960588059817795392770,23909772878988867474691,2416716488878863553430177355013,10385792168764824173152388099904778,3070240004454149668973682398475,303470489268775985860318477,135596834322724938003780128137981990158,1045472393785732161168188804388404248712463,1045472393785732161167450934625455866647824,2227012519653604516969650643044061765899537,10142413177601617588666006243120405,34535439789602838320406,85080409446566169586263853060223276313,36602664199287515419931,232136189759849295519192348,232139437269527187453941021,24989127097901136677734560738088222,374183153098463745821511475211967241250153042697917730,577178715886279451109385750502753301632292,85080896432393560500852723380489983269,454574557099165003281634601,3050435381382074904257051628842,3050435381382074908655903446315,2505892906980809517703680070957,3070233959825051595825124316462,305895129976429699126924591,422248705955122,1901671769201714720458137408820,2545504569648414833844825363766,44214974365898902536844484252674918008472383722808,2416735833167915194939288622394,44214974365894249751705042562472903095274088568125,3050406367162404153156858975550,3050387024349290319090063021375,3070244839271966386558696985920,7601558050696443016214319091137970288889610540590601213254,9087618902005669670419954672145736,2466271568626570575564973413705,302264220284781517201020234,90989450219105611911955673714253939524076925097293,261155133526676650779710798,305893211515041631793321296,2466271569364566459110237279570,307102579966384845933778261,1285061755019650143322314373052444067239254,2248773312146818621128288048869790425093472,253901939080186295048263509398439957860,5174388188365004046107196731675076593772893541,615300976753017211059428764651775691265383,275661652363574724636480872,4413800345921787245,17363565088512509717354553282827631,3351078359224915313,1198400919546586452236937336182,3070232750013770233668269217144,193449531919818644378654073,269618795414092307576657278,3070166259093691409269766526335,295010370201167567222084992,36601619197035313534341,17688162846152130068757161623688583,74445774203715786664649797383481398665,284125314881608709078586762,1187040492654556085498254464893342642607499,24014927624686742370886763183379853,9813373359747259914436883490899891325969110415,3723878398533872664338930374033,67797524626382444011397843746247808403,127621060600771240447890036323971503509,459410703171492704633394583,2327604145616478826740408554905,264782501767774641478079899,2268154009510857614275298366877,232140323415804269529699742,3070196483124643542324197758368,24989077542822274594695097619355042,27585225986602111447124855753577892,82960653344020776061809729323238482555638678477301037907711404,3723878398533602450560311924141,33507511276721658901699567054591406,33832128924828120125821589575046575,1355847134777367443422545915224913008924080,1274166737914488048416515396964290939327922,2317695794468947829082900403636,3109856503120181183866148918709,10304702158946406833337084407158198,3723878398533818590357076350393,3723878398533872664346716018107,253907698650631610280138872415893886398,1017715208382050300251315152331098527013199878228743619,205375867702510262222590531748359706056,2179001770811017847711100736969,924931777783629687219590047155542843048823326352020957,247857539806734889492551135,307095494705136548119057888,27585225980556892053241351174395361,6228636629681373801434948812329282313179481801331787470335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16167500180326030622592630625579484485112015032743738026885767295837357381544502403536518265057261280645286858733427317234532946334567051985733317183655248970864718065177124928997921819745487170931164144227338096602627914421801708641328820451136439872919033142443381749435752718634368264210098888985045255016784878019416586770269550232228019772496176469507619296047838216910382521834064087954581842930181301203985170556137410443404918935887818754432358589635971978063645469814664869798091362954405191129982557239503170061724644241082787173517042625585095858871319079644687016107149003469260570868799069595957508937916033066381740409087909596794277961149695309067028965957876570755162917594673425943406811482058269803334055489307490146163063176014584853462415954687777537982267210727481903403586480881245538616054027431741537489594401120425569733865245584052858235125851435111281261716503095288784495926613191537971427244139500468865288177871391032103832487971870801211324422047004847713025344499014796666618958342885617816769025095048991164207057204703462765233905620909548196844767302087478483354122963210823156978060889404373265366524822980729450788468699518473406497781466851059134297265878843027592908938020406847391333785131903647244095817315179306843059854072881096575526866688277029195864301117930278078435476080805541230361996089040713491605938124489697054615511247743186125623777258412351669160672608559383580714573619693351045711301750356275444836670150025588595911609784545516337707198437524378377435539360257502022468645196743178986571194341693697020347311803170853680184041991430147391118606843684955316542830927756289642200029632936519879924671487358270712957004187899846909531370490626979435482079383022999424088544991472724440376002444701257561881941277021845115053943300165728848950991843447465332669869024264604809120699734598206894811386239273422649096310641928788091002669462742322078901626110464735405413951944240616246613607478781260937131144471426508586428993066699907328070109339971358862797679644240339682497752559944426067310045482276151892514313499658126645699290830732869199916800244516765117374046310073461702031266055616575477433087828121622445418237331414124500525065031571594380885991780288238990223845133380249152617468608282117944593364041538017621735550842179755206809908870741626092901798910717349376901770963054803405761458070757021311065198253444091274016521381799564857733642212378480558673266916134795584793854950490344788133773275839066609849747349767042077912079613934877584069996115712958342237508962955344108819847161619628097590452469523070921306641363524206121458468079900443495994317180013531931555166918678840280818883301058280287139731367282862680080360587054805211276311705621066216613769276647479996794387054037267451115827640485285681769820311982086537520853256642762161773885309234680349304320264444486703679765717746834513001455061890590842997762548732018893212372731977961564575308191891716072043671629617356348913765730928310245986024613752986267445510931866416307071182628250767009669025104210199757997238322749446586788262048493424910380990908437909367161760299155472211310037212424391103564871608562996117299872191351413284216873687589870602754600086687130121620716288075219039410355234284233607390508138799788552130393992960385894657383335792169068051036885295512175648291387278465339574053108700829380028536696029337006411462363391661498722173864865031909250948721775969414789859948381253657794547118388831617133898098237602331140838361364190466622240657878556206303640581081832108241900705881397923744)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [555392667169343382335576779598782557099521,3882326258719940343936451810819,1862054061462415769927009310212,1862054061462415769924861597189,15578722946913690846580813026465286,769333376336357993797512518157089150719531173895509565,305893211316826068484101695,51629088872333825855746504753747021316308699535857596163724908,19148456740462739556785849406527087,93912765687837396491730141307292340991190732248702,3050406367162404153155515979391,304682366567314857698268807,304685908918776304995669642,307104351286161486278301325,1901693533408584952474291017360,37635645810052944598673,37340443892473248224914,35126834603619243169427,1901671767873459075158502282900,19960278086147424687383575307228821,442483380261466868974720662,305895129976440694243202711,308303831273890294772242072,276876482798848542256010905,302264220284781502705276570,151133585935835589569189531,459410555597586292834473628,272041074776381591135360669,459410703171527889005483680,301055737187024657055356577,454574999820965605759784610,411053227052551430178739877,2951402603913293970901254084262,3525789856442185959491767670439,2268179400643084937144448980648,3050430545678850488933465331369,3525793483957514632296224036522,127621060600771239709948209184481744555,1109328479248702872074074789549,3783298311641415384663353431726,155537931874327154347719162468929377967,3050424504739029172934121658033,8600633083084024112648552952436402,20528274684314353165447461222389427,33832257685097987925525783196243637,166171268726015197461045574009665590967,33831970449157917228006705197618872,33832327020622881016240913838642873,10385792185693475230774514389128891,33832128924828120053757393903425212,10385831800987052239343518724789949,9087618921352024811390322480584382,1197921552703522932728223795431397799237311,10385792185695836269885367168308929,25070296340730316931745904729921218,10142205168611741242949953351456451,170826001006506327374966314484598216388,85080409565416877166995646704291878597,83086161774936595842370646887915394758,85080896402689045958097187395152942791,85080409565427757499354152972433266376,80427868112026271033429461185101338313,277154422972770233947747054236986676938,57163132643667681455728475384666265291,70456386216586847059251190246918002380,11107110617132178985172922802944878480742946509,59819560017913150879960194246011721424,128617809089700860333219428829049656055407378110165,124232813523199499542396869181042300533244967458518,1137445807864647083870656279453923267145172274601891543,1248192555934793988723529972610682611881254232887858904,9244375313765968602896380110397918853172734368122965006041,1198451699891823006217954694876,696981374102595161235098419262841076455138,696982703573979861394791368157268372231907,9317956058758073430759218042018397655946250032988809205482,76337109623497718657709129788471994581515032386769010393487084,2416744297419774144188359546605,10884048715314325628384766451984207245547149041,305886274782577213576648435,2416735833167915199338140571380,276876482852902735050086133,2505892899010933409718121436918,2505862675570295097027421443834,27452034198047490152188,1743228743095197694121862141694,3109858921414614328486222698239,10385792179645156549684050672260864,1274163412410282578828060271914595150468867,24340129601038615233457584094713606,84415795537755828520043395090938599176,1257898212318209692665838442252,3351078393316218638,3070244840157428127491186431759,249914336579042632531460572692985714449,168166490329629850858889187626340849429,305895277099960736231200535,430393531643407235837728537,19797890041790804217986280237176606,290170534041230236980909857,1154365406816391455905611411100814678300451,15701113137996055366560172190160832770876643109,17201266186720526109506817352963878,2505892903733876423708277282600,232136190786685404796589865,155537363669712743397447774189347936043,1851340786573205404646491160354512563902253,372367009952535204732901167,5709649635919088655512741982900857830319363889,374785747035486605189781299,10385851610443466391306522017339191,461828554846755158048347961,691528875508913310793031386910261880493885,31288920899224704030527,2525695107773648283055474546496,3783299521305050719057461843778,37340209683300512241476,2505855422014891020492617422661,159525534553745060491891372874128168777,2505855422014873001692840204106,2505873560772702162530139641676,3783298310312817347042902775630,308308849382854663074551631,3763492480381246611295070230352,232139437521728770345244497,232140323776226382017632083,10385792183276066169276841876658006,379621450331966117467985751,84415389364677179124871669957140977498,2525681805457057358504417728349,85080409585238430070431362307766982498,305892916078840100493891428,165508034357877941549763662685065451365,85080409416844729344488270072202434408,468285033373239776586210792628156408993642,37272306354354142867972021413906551431710042625900,631635859755516942799583328910709858899821,1197934844983480790348695737090046016690033,2505877187107439153046144161651,20528116209851747381180357303867253,155536227854774942888634960038787553143,232137667138887787992848248,232137667138881190923081593,51629088935190088274084867824820564425980372002123260523485110,51629088935190088274084867824820564425980372002074882011862989,4660944711380483149445793028060452109776155045382851806068067114938984584188066787817609281253359640285681663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 29633644961107220478864689105034297550234043791746166881056171173929749613678966086675810487771010202361321433333219209116614560740928492790857410029465739551397621088764380426468323175696695346180268542813483099443414320943028337021016434568768347527160784323508847444431680234453746897364291287404682914319483306817773764752166954188897755271025158596129982563984892168984678123139604377385113706645048529223743749182323060308556826753427344774229634296732285526243139903438876846376620820348471576917667012670810163561567164367332984892459821554785173677558052565524804192361867671428389635956355668658193504582297443295229874740069225916340154691226597971655807361014236976154352115443163436656238106363554875381700220309493135877491805238271268114713956738444919134523493400032886490665868096207235868477143209422526635136252731958285359768749252602341020670037151924849538832171935048118768321888195606549246947041898124879435331642015649114893868950541071376977233296843960691453176903807569529337194059233158581739951529437969246008968113229851780181777918833984000803260536186452625501588556720411549313545687432672852474246533231497055766057701920024756434141069900622041158412183132125527593679672543604111433493230811256164916249358704547989891602996671892543428438702705991548568376688577480362672203970575571093787472864936311027112310662457987570755050502403174075376402256722481592251804132184871611566640028457984246350423989187438495905084317066454619262826301755933956697650527962026781669128016194002611761330510191871093218781264343494795834662022431070367990566979371861733859515843254152388600480707707699704754343265301375318606430008062786957610932366471065929810117129068236482486922541547626591535313770761213777445668770489532764662842370689998166198794513418792222159898881262385534976373396864070246466202893967583403147877449973580646692596418182613348351248619474254073976525259687050416740914422493724482253164843770565611979807165831432891209863722331907571616989370458949815914920706686152946661772426701068449878998444371920096114650235928416036951173723579084055840640720517753925904519492632680797134197951382075979621962358220346095707506252271246024075287656197377827643756132407296172005811201865774575873176925588783260013126177274105435858316711501410547068102552866125433899857329812006952231380666364453864778085785830606785918832346260702647372474301239121230930311967768649076633598821840674218373219055071221933764034328238617026527815851864880058530105750931091570077847177969676873810085031653576710455113177321145249632968961402927273718071880742033848540778274571749388876934099327935718770754748922635700417525756871325595933959740687698230364440489416296224297633692350259741189932032601209239850785146179428793139201309868047593061979997214798105560114979509637906433884328536267152725137034605454471702054014498958795115960551030667982372695584834585622946082935752434769277369630553621131236002227236632843157289330468523697382700982523393988851114013597524173390062915681859752836635049815401834879945484554470090770495221370280646835927562605444294298005855921086715616202425523937995283486011314845626773160155716339383981450382878804604211281658560617006096035337908251230387710523314588707948090141914258206508107112450739980189897295280365553417140758299007077805031050539522378319776652676058234)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1377619885778204263245254140534185621723252,2387033729982662174168150743229,232139437827973541247883455,93912765687837396897675476475015901831359030925540,249913038346299138246847882733287086309,20528145885351332362015128474884376,1350399956503163016494680300845952681515299,46773717442733086911751481922792715024105621559604,769333374329263700017170452174300738574317482023360917,168162920209538557653628740853588564379,11463971552268267805688280330303997482721352102,3464769509202431889544699678059314793428664486719857754117667747568092,92816639438083080893710814393182090426698552056296,5665059026582238625493736795651305895199185386,20527700220890494203421387286092271,1377625202690187406535966098606868316297718,2258198499187486286597552511479,422944893783769891627997534704039049929943344493424862792857426431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 397938393758474637946405270054669895422094022383332440641900490572816424319599823410426117089922718874953864431104776722336632398985723347789790171566099656886987250066964713532029020443472540914880167101696211423324659711058634909719878783317267659740798516598174692930246703945654510099584353073478705814246099237867508634563768435731413139929181065079443101082455946252878816148700283545633950491274908644747110378294382112253551884135124526613817673117135732767149312633157454230463702759664809159781753709953359256529915271382987472464205658442597544305244031969043597253177264323570698743686406806409803876419209436181784542499879200503097774006164661646753600788393461434987493865757204083004776447758038935332335890434988274270427041462167316157606025058242156461324564950775498687233715832855284489443600769712948194089973923308429704203532980528564287205902366883696474829748055086422547040950044379794049347022636270602872422617075674585884100629701072544645025909446775181112515622126118046856154393403415791568588254530378728754834153041618317662463364748361864069149082615516807732305838842863804375094207722595602651488998600187191668453573685882148300699310742121148672118642837093288213556792672029435473919059330995184442025834057996279656144601398611369263490249837471191413406700777695402576756706859233562905849126281448880846006203013454361734605768626545725563444442858789967623555183370042085661935283009702127289323143650604299669425075584978015751254950698125295506903983413003181931678929665851248792504218039941202906576184109712932340329587014816609493142708093723818596181896896478073474288657023168423918615004333868720003609627968853016332785634835175144369969534644062905837150996108004747752073011033157990428349647906338533886140137374437027495327184210777037067867838259498644579691819429649250480362601416381276555064552011734944740689605292305322517713424043817114275202968093738912610794011533267420326977951984807498967143229022049798405939226255698617631432620368249454573442365427768051153232188680127028814500532450473808656399323711219747367627015348333056534363304505160172897675043511968176643951424635191619979642419036801364657203438681315982524239225086123517244196332351652240016348738191415484539537987778560204432708808323104654873828959004053043906951935483704975850773934863730592899663949463539449870979573474724982092049956615484317553052448920395188085437817327890041774587510652607360915183875973754852932407666802917473128952214174151287071782578726503095329129060079196259476358644339402429501727371181240467203381706590627756622991164541014194242491399434989872485892522603853220480194773631428673132000984807880534714295109005953706751445118562011995583411462141108812649780308491499581365042590846104860635843815646088017859568399162330857579297753385967554041729027895713727368)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1901701993380420958878332623494,290175847027696876595223360,11463960622687096894043243708823632256909482959,33832128924828120053757395245603792,46407717541748093664013650054602413068797908392914,696978713942881184696612296037158119316435,2505873560772702131727439502292,291385954105731089848114135,1274166735480272054416074121158949246868440,24502240263407307255064124298730458,225993748123297664182642430146966756315,696982703330798950301011905231397888138205,3050356800613450073411470662623,3050424501049698372592063323105,25151445730569651220407800007072738,3080149578991026780494838078435,30587141486457203185341765692726246,85080734143383198392956350007671036903,2525699947904541684425098730472,3842681952546502449131768650729,305895130102515090966092779,302264220266753909519621100,20527908196028086056361049107078125,81344895982,2179031998088632935745080138735,1862070986719092325310701673456,3179433681493070932423364575768434630611261149876116056125688407882019518766324735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 75872418965628486830092939569788302148017236922735854658932446062694915927229190361320448169954647969243901365874006322922491394767288295632154047675760269893274674989972737340496022271486174889681388839627518215709273442129136772182606718719169482012411975368284952634769802589316420228658067008160633487390870325462297305333318462621879083410386157569307688228482787577351208511787113721669570804890851340750622102789200039942031548714545240928436391613045129006879226860521344824320906736347353839571537195524598437220041834901480875552754149805076523299828371189326050830811059981960623492041565501803843910841771128276982767497582873973987053857799503218526561382342760321519307890748065539609374639443774842333545705221588414325115619324545004173133318180460949574148497395463631594432676317537575230178314882091411401553069488890519227797182218703657512843009852672452208369841143121591798521046942481298551600375576569654691151090742431154079443686794960133010763419988523823011610916867519223724030421202330578731478619374075118864995647032926387423306033891727779117245060178766662558182504875514409825473536429205703312830854804290864980891448822184677942548998774704910456397649724593949465523240775874406081134179927767237744381045325318539241657930384206930468186674964283127232083766147858291757532409066962470841541429626053125077822024986881040784309098582156583451975226344331968353980243137189726544945652259495970915185944030288992121027988490598219058177724419482860857425625056052931275244202367896421847625152453802288296053967765102233880828823077812380860536435595113307511463644482548317999671202916101520229966982081805532317452455316328743981650278045775606052531555209416033505000952480627377865017698057094672182252350933227381778810569610259459703606203543999337347396622084163310386960608158109206913897670370759056438338198923019628568666282166320009162580393455877772895760011043900695719090853790481838316516949693100583035037497594757230575124103775608133642606520926618994911878077109571359817019318945373193384056748625075125112079930374019753506976346366070148677891716827503255716492978568715714560213960152102313925568178454566836689285654878974158943712147843420238496354415754523538654412343091288834179449485650426330841066215859679162339062060511840219740572847204741861817796245520035164926193043779643645787290900623481731850989836247972281410524875737924320466734632768436058702493157838011044898460608775375020519048128950296900605882268410111601703111853437214717723227488153844883084026444375930886047636857407918813097013869903996014379663859123242252145289532774130398553647464783353375748083108165897943546415339905647775571785653442894103987978771280733446135938269980651762574747243495503521273063727020002966543093997117774823654783403385962726445145893845274560238178093358741911244106130528)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24015403004544226639022612706073606,2228539928253725423486414691339,615302305899477270910535196570884424834061,3050406366572054293003138374671,291384329783294536016403477,461828554846766162560097305,2179001772729515266772325407779,85080896392761338715544414417597963304,17039707665120274088873382851348301961787218985,2693850619857224027070871641131,2505855422015125207673240853548,4090275999424091667344141687854,3070244840157428127488770415663,3050406367162404153156858846256,4233027589130396953784078759299296020976923550046038136068740934769718,3050406367162458202950262365241,29856974723799454220641849069542459,3070237586159788581946303749180,1328619227943643260345179929275338797882434,3109815400085126236027799542851,3109815400085126236027799641156,2525695107773648283055474646085,165508034338052766886329406259382459463,24015403004543193405155307061156936,3783299521305122741461758975050,85080896402679366139698865363563617369,2466271568626570575566047321178,5163145749147265687152754696900655860967540292978331792106758263217249,80427462354844692869505417152080157831,1045404594881594865761790211022731503410330,257529536695491077269888156,11463960651930518449503465946115866528102784362,1236219568611255471001806895837006494341994658791726443,75109576409988840141768722878856568172,1257893376614985299336512183668,299841940742086534714662262,1045415228786829455761797949068030960082295,1045415228137732917650324074786775141326200,75731663524217719672497119274487340461822808748589907410361721,3892315606715947087957032312186,3852701525458814919160260337019,3971543769230211425550576262524,4011157850487343594347348237693,4040868417629307667988055334270,3922026173857911161597739408767,3971543775429326372593704377728,4011157856686458541390476352897,3852701531657929866203388452226,3892315612915062035000160427395,4050771931744475763144120212868,3931929687973079256753804287365,32129238419872409224308235301199238,10225384981258663176892236027413526785121436222618910006663,33102794100192273748222809993125256,18243686611517535381830027159321738590411758985,8564041564191484836883591034997231456145350026,1045417887567339584087673761923824240172427,574730042799074216134132137336792433240805111194852748,1045404594313766638323340970448673308810637,4708200484693109036622666012829540175550220240329478643088,7601752614929860207776204852919563186848280259261680983442,127614975214273275823576868114226683283,15577999904083731588509743625510292,1053660842088895054864968653201357962073222691227377045,1045417888541014099398050326985730058034582,1017742977359196276095158683247372732075721683496017304,8564041548903658935135530177177711047948410265,574723100131062676027248107208826841140151016480710042,1045404594313687399278428258183578378345884,9023908477219271235611990726329083103990123674870132907422,305890702469599627145551263,8564177683784798918624673400602329491743907233,24015492194255641885658020816919970,290170533230531735378206115,3525799527258447132141183704484,70156806839923882990356292790821387282036249730469,8564041554221706822344680990775962739557997991,24015492194255642137883793501068712,1388479678179248478311899987806571508800937,8564063334952213800136677870702441862288055723,28558900489821458171881489800273325,8564145010695967387958122796378375657061817775,3723877189608089100496201883056,253898125888145605391393394132514774450,8564177685115730676440048972730814321442102708,2179001770811053883106263670197,372361697218184384223157686,85079760340128170626998182576533315001,232140618005263095088979386,4040782583748739252703300099516,302264220284781517737893309,2588365530142931756833227652394618132246810598135183369352952510815684,3070215825937757376390993780166,29856974723800339790458168908750279,274490611761449387114373338842778410443,1017742977359174497359061725482584700300035361186454990,927948315378710700159850709225766586875646028695150035,10385831793732464285973217432346077,1399405936523391206785760599590886637346271,34535980265517109747168,93181167174071695326108260176759104406796283944421,3437781577708357732066541533334064353746559330362332601034290819800575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 656513645105541833177852084826011902053498459311027665066181576610216848785798360627646773227648398833765373787657773787907090222325915886552900033938814506171885739706771002538115972519180731869008845272707353718059122693141891200005014435002972509460038479529600325450791388724729506339205618676497996526925216102916813744689179607636203459458057904997785864900400572654997943252609084615383407403431822732211835765991949633829846656764739260616397442681573426382803433278087025573484196187478197418820732775292997836499006127844810853553091248376134523807138867750719354046834984691576840353017188198432348754162666419764558605076159889012648731213307238658855802051872729314583493513443518686214373378882499517668121179873759553909618492326464062769962243429232090475928970852660737215788945635673094845631289501299970801372509192767800639643062387018016119939302338922715629636306287576334541685991020951387959120293696794711021823710591204481836167932038624784720544708423960508376403658961867776211740660466317628290798645179614358363933498739731167861180713351966224293087128318433796178387426447765269865664157635275267150673407105552868969446815882733289999583044749717370586958965261091871939851228057574410919740940322634269071479934861732195031780638244860535437418702926405689466036538377056619918743248358988733405554309427826080513130527410114357449175929916888298548131598535381889480683193085520662046509238514512602781715285958744191527017266486294065255025626925715503232811157707170066509522691354701975767335345838826916424493742732706375510931198073746614494405990199811854522228151294967526141716426172063934724539424649725009264503272038645754921338114852520454930078043082543920596589884002239459729075784378867535547335794125030802223810754252536481696476406553447076500054920821906153262687144843466976022351712017689803488517462759053085555430764259209239658044692441174422554056601127252209864785232926140404743584425541936309522118477666394919323971711465767566340476471201529781930478143436389040667124576456420830564912980144622131557305264918472172417589496349771421889889741268604907002893751985726088667535876623908832702664111688405070875584787979124867606157406963790277825603278884716765152358309915516887402415102156739346968938887670365056786001804650543208158635798717373934604540613493933894335816228703040463341233988207295813595664634358203894866815526778003443171058937009180040194005918906590593974269399279356547953963341868460152371476383863632672196841065417275332099352317025146384549457880954266352246640263627281474527316430522744522053907360758391665496692029428876712278156529738994031925576871774609861032053777989490876436267238383790769662277146628696729504119354012560634770448542144605875994586050449057658239876492144212155762264231204286317660195195836811988328763563721064819017931713598050382893906435885489290164208062590827410605915737247961764585884898762185408706325623709171524075557540636867944279983250440971069291021348227205362981829788684426248604002192912989049204566773364854211209365997675823929833000789837707240792065202262312100373357719474890968159661433435956736183178002832970821407955390391929007840744761927684592439747784710948534447190214182293532377489301775766661305279207040)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [156867484299498984165461861715700358660,302264663042668083249225226,315961986183655411831991147991732509683763528179264126610726657578,28558900509164714169720502517014061,28558900509164714169729298610036271,10142324030199653918863712181591681,10385831793732464285971018409090728,696973397598874853084086703286658026479275,29856974723800044570495393638948528,1045403263949579538305127108305914465230514,20689959498928633422456391489887924,29856945013239101721368796059967216,475120244689819433395429109,299841940706057737695698679,15578604076861231037670026576207610,10304662541230549940045854631141116,4708347173788515021219235689148760529034318177525319835403,38569651993259866783167254042120211331818345565163680698670926,70156628368618773996630263210554365191454279802715,307104350277216626987245405,93912185841239645342130713101906125974131149414239,1045407251633566895471187862853103418220385,3525793483219698919139366248291,1274144802893535830630783282942188835577705,226094661426368320423239531,30506011848044368562140501685608300,30992789678531565876379096182628205,252571494337902819915676777259990654831,4107678717906165617,2337507670653596726175056699250,1248215940095051657335478030690127781386894068532060019,3783299521305122723869572931445,8564145012689565923378682229689880355033718646,3763492480381156550302202994551,276872350007501119050227577,2337507665930563710560560652155,85080896402656396549126187409244200833,373576821215871976015077250,25475944474770040463735069931806595,37635303532075701673862,11463933400097662089327752032173271557703245716,18256070345281507152023085996056508,422944492098199896176143643403460335072898966752950325217070456801,1285033838554064409278150461741879756070883,25701143436303292052142476277225198874533696924195373410869143565567707779336655246039729929800641666151928614427944083300351]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4764766345896966952240202420260365785037270173410225247275115537239150045395960645248894516039365066070938810678433463558749496146340553431004342271675732575420678036368428796545504512871126446156660115543241807725490441719580870441559133990246516311571079166777302817802081546342101176501520518294416313428939185940633013541214928904831300965597449699191765077062007241480089116934573774070080948801692840350420236821653159759626555357406998589985408045068499556121003798604359796810588391729727368130109012887082587527456772334072365404207311149696802896023002054684399189088871122951538332650508651814235421600074902045894101741982498804172861294938449799123436506999473409558234956700266466281668486231535564247284439206558683693413447134484086762352533874237123161195615412419279230807130740503176748474349358525120929095066817733325159347747879373993791913108812435488964810928173725220781587582590688558871764862032565566085736645609085286763528720450596522063660168813492437032136090548810113733276106030894193283594019582494371468878088007182759083030918953403336242524863133950339140912800515516216643945099978288357951407166273311402485936355545522223242795868766349477325903632340828661299864555320141308687203314570406415533483148702925045758456510740570472956501292840097954872124935919219508139526340515918679862070155209282674383035926983209806793645938108548795796152265459709549003928821068115587153312725636779816856509086784983799999126853766302190388343207659076973702913212303958496386386670229819045995016822350872068084945708335052019414117313404368957767859116330534350209606094028718444057431558407935574864844076180154375853950237224845396693798678642389608288376486607356728825742511248444502658250528264774888771239425251624702877477034356184938575963657107840244894756512713650919426115593636248113103228763002703962403158155620166850212418906863110006480402087141127996129344538673206198115077563458576499445899331487454632689639291783595233019915283176888061208961966875008826568207760547069568892689568087491263289002835910401530678747061723846827426278956793975184616826955005029207387348852501541494621240875365467129879394495292004405159348472224453505032798215680065803949722761817114296312890351379756398064000306257743572279407893086860795035822590951348424424983466161887873040982154409756650199705080234209092020746821623078854350865536774233593652846053393509487714458881080035833891857170119272287506126948025042455149553891623487109781347053808706147022857489157352623443172362931623925356910501921597056825618308592122215110276845523816651458972630605991832478934990480514119242290684422469909559547775305734360884923133875459440460179888155097447449169933932064072614200510032807740652654363595579349108069897950129539436056585586888934793959605501688283563441041175234083622125008823477662625842610107926597092457725094719931502196975293408953423230087779078038806376141273025328387416358947411936128740108275539805711387322354386236)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [152370109874884235514584720543080860936445150568498,11463960631327484514837269916106857093757444338,11463960655253588438965755628375384178803646707,11463960647278220464256260390952541817121579252,11463960651265904451611008009663962997962612981,36749967916137334841590,11463960639967466487439223089981602985579684087,305890997725591199973974264,305891439870876066513068281,372358007833314454061359354,308310767249662008489844987,301054999191141112865399036,153551437575069246501986557,305890554174958949322236158,19148862829528684590510480895779071,454574852247034997724979456,4129914264658536945875050864897,17769252900713348069691474622521602,146230658279083817792557353573640315139,155537525928989572463237199982736974084,1267796893239991584389442707717,3070237586602492414321707229446,2931567749430542673512624136455,3723877190198438989235613901064,10142205125085246017967721440157962,10385851615280202633383372511420683,7302192384999163925776390898786572,10304662541229516724192953669787917,10385792185695245847936828789334286,9817805463237877547547047186702607,1045415228786829446086997191256831389114641,71786750255154611560057517348058439954,112909565666949860211867675157979405747067608572181,927948317252180201144556256458698394506410882702123287,150905709058991146362525255839478331828855159169304,2466261898843615327814699458842,10304583244158525925768669290602780,10304702135972683325216325318254878,1045415228137653678605411398568069415870752,9318494850471150056878080698680406680781507210191132827939,232140618563709448882921769,232140619068306123074085162,232140616978426985811583277,232140619068112607148024110,93912007195712624482507278796488749425149303103791,297428516934256595875504432,20690375466127450329217009193066802,29856974723800339790458168640315699,29856974740725743986920746115440948,232140322929415510848020794,1045407253337586435593536018645648157122904,30507200387757775583611032619196764,29856974723800044444341829394276786,308312391463996776758845910,93910044675688645365537133650056343051378495889881,1267801731894731082500184089052,270827720116710870238634463,290170533230544937033933280,170821376131722082388564154183654187490,160191203375586194486613862455500087784,149555918778703749344625641970375336430,93910044697468046563260731160796794055887028527600,18986355939303434069415758684758513,160191203118088619472241123323476451833,855675460014930318595250187880686982113151228786279588758978399605871429295788171258759923500824972698111]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 119315014955529654836445120158957357858107295607361719953207183106735955485705707486231710290708765434077611243477090136268939577045581195761612900564803300511385329003134561567597402589910388415748356511558849271531209653210560116526224559463651389831522285458784344984173240664873188424871337789342480678306649665341490110265805233242442206100468827052043101154508153584658940350735276824293915573569940725801036589741877221299307713272456007612261087251246236675093556585430311901220080849033111951954877757643755027016214282487034613280339029752064478684329063869884362724699639116191473305344678794538621561654065450039737842017431108271595985308369825602762961109543144382290964403928133558923914669487330170927029827583577981266921117580840691348466122276302628129668546823442482931581334284589347910963810198236553736509966823712175768541283002403041378482019374950002189046527086110552809788483881559456556256552180584122343583979297440358030936444295576148911221491720630531242201405870463134053974509826844370281461449119770167065436783814176666716890587377857336128692601941949690192872950366102423245619368662164345912048118555630959366133943908346046392716022614898147358202128752330798627605171811590547773483079412257229106554192867421409692449192653456081656790728792593029316364145081909342364380609703735703097984265986013704345958048175927955679940227909204814892278940260351255245944338495959357468806138040024480258633586554766077375769780322579580657008825592521911640336334032092907932768690669380691117386367823051652671344932637443826097716844937251617323347700878154134013052869523879475293511029523496211322055896826398183296852695033926323368833156387209760403598840061647218843648421600171570262351493349547620526608130638588488330482535686344947816040630627820948570158202572921615840168380300001933253953441754430274424954598791254873783547034052069637419989875920572547893589715581235411628053824784652818278827494562441203707874087530134240049036431975429246674606690098056454764451815695013229116185865944525233817203411727053711568451868296581727291393774971633999293746434929739436035191324724994531964423727217598017566398264836004258822313430448919433139267429594034433942974912325566590764920596858720999271144607980439239874168166842095632966833849477990859304731842614842206595920588033933397635628586154080612626098402010217435561899167571242021425911229487265635391329428085566124717547344644465883194101193460372957533426701482321166927798644171105433489228245120550351320108077826520511081788010241172630207109022957435225374031589452615899185302896345113672378933291563020572784313650341347527060303480769647207213831670441528169940803712542194168985714703043836444199432409618836501492093266656518606876821886871706392645213682986017376129684415693859056821994627118992650728732019926506265793204118804892310840854981889288809439558732285804470910477689600584435759917778940724418588288414710436538377077655571102297216581265965501505272689012615573335074032419175004506892428784416432854615189232992213871538771393804522753)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [25070296340731054747410672606913195,2268179400643084937144444822236,249914985616125770868377612486201549634,22717259503954093552173531802116936,307102579389785553017774922,1399368713433871349178807938844788731978572,706470171562447216413640861789610167044150202883646294,3723878398533872721526152504152,286547594045691218167341913,3525793483662492838916586087261,379621155166037741365797728,8563976214690183759764965606263517004880290658,1238062155109366094078000538467,290170532059437488628081508,305886274782577209818129253,73923858245385385619517095773011655944573661146160788500849513,85080896402679372190807408674972672878,2545510602617765359977329206128,232140321830530604162524018,3783299521305122776650426033012,24339961177118580614634365438305141,5709682303027043301730011855023843929941484408,299849024472097771527086969,2525627403647438611418224436090,696981373615767782922593831537802363085691,85080409535713575534448358878604600189,307100218206544119268909950,2505848168460459721477325628288,302263925118853128750179201,307100218206544118195168131,25475964284228668315058909844972420,628645820816498926459479030371256463540010294772997507065041396623,76738991254134389039796247067680256345210323833075318873891732,277149067753019218712570960580185465786,301058836564314606005330875,93912185601674212727492394156978235910313995445241,7602063935608667790780011359487680024253411235122759476220,296214868225642584234435582,206699983976418677448669186385327203327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 70284335559509447767308502941995472814925099879744705002227463597206258339144495642672476241524313841957589513948057291253186811384997508728018668611685082407846717563744600892913759927725259741677632035306690951558484356096434192296096382727261345003271974997382005708864071940183456993950773461121953614258276231884080854804035378577255516915396457478201555364147437451461464198683676604762473340679607753323039104170504044299329525046174588998777598855171267700915510733097325706971289095464995514488330550486685189260795029123630783218269356639944609010486808850883985731003547702801251410323720936621924577800189652675988563047458600362444383412406250563695133251599487336006001974798577915888356902287057753766396587879340073715321846528622956079479034987250216711572202559741714018803150766980722955441216543286480127491569383649419280600128565707533942689432673272026551518915321245830463074899636332713286463059483559514209221186011561774225505765048711645699631002257548955167364275039938566968671688854756184589584187611760735348124666472091379639335288690429367186805546332337346322020697865462493963701070713855885386799112305622703763410229076119550233871198888090505773700119928510582077279337182402566476381627129540163634775396677372682298609815624466309471476374372995416793311142724730715164795674185451226633212166390247555785348184065107265061665446510296649004145357574285834781918017326221245268101137110087845607856603718836784292590324141231916619928119828438261472622895501046244043524837748268888949699174999161068300082659898146105465219639152864790852430151890044808971554627113209572658089137700528971571991904075603679690956717355730075576469156993540138766286752653517594660887692414669284101486421625862078427742708036234384341519610641424446416067999961022218847060410883426332262687359155699189581781912969173912677324591969249038374853861681481582827856836352141632232531090721306787725154804196391092561759759227767784889415306141216557145247898756743953573071060904001390449619969002299794351604472730161273427249966022041905463828388882698249688886863665403075429537133148773958364875436591247551381396336958266788283733230141515752599814473698800492248494203652812587722088177857620104809438615116469524453110685902687311357924035837597778641442287893940883845334412865126477485557595374652067806995222504926022112269546445488076282492626310513446194324811305831505137747033075004182825031592165020591987153499433543362294047306831261651541461620656880068100875246426182147683414504634806231216935144087651960270166921272592864698756703210223609731170074754257933697724774091076700691350976697044317030693663086346492722750597309181723742017920465779367853253558114373021242358401662537239876809722972187364676659095459895530159440867764977033030454205471027777024593536542781172177180062967762835586082140696189701890560409698151169263230218435868976206240579142508860451144851175108359604163112029536631685093313497606376891070084054801469)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10385831787681637027841510403777636,3723878398533872699523302990949,3763492480676610742041685402726,10385851610442729025953329240056936,30586903716127367748288533996119149,276877220794718876200477807,304677644092602646525289584,3525789855851890149130914538610,29856974723799454148540266781779060,34535710009978527065205,20284846164661863190820631143326840,2317687330807709024126859486329,3723877190198438969443599295611,295009337021345648611599484,3109856503562993133414639051902,85080896402675740247755807804422825088,23204007592447390921342438517286018,3783299521305122770040470873219,302264220266753917572785284,2416734624242149623488997401736,305890997725597805096969358,3070159005391055660314035692690,33832327020622881016240913838122131,22717259500327316129411219466265754,233954512971077338478296418980930954395,379621450331966111025308833,18422353867429172723648597384252500375158006946,1257893376615039338133457249444,3050435389646198234879079261349,11463960647278220464256260390664106926438392998,11463960622687096894043243708535197366226298023,1399368713433871349176741867275221711758504,232141652212086035491202217,3050435389646270299072333751466,3723878398533530386368936191147,11463960651930518449503465945827431637419599023,3050406370851734953498916988080,3050406367162404157555710796977,3109852876785516261938224768179,372367009952535209028396213,85080896432366957934715197171088925880,516750302821754167742017884749988295184423467848393727618113643709,286549217377184074394117310,19148496369050663838468216095909055,19148496369051549390322921769411776,19067366733056565541563028217406657,19148496369051549282183754154386626,30107680711777067640003,19148496354543554003092665999434948,291379459914890260707157189,276872349863315540217832646,291386101679608872731813063,286550103253245176680162504,11463960631327484514837269915818422203074258121,305886569966464981196481738,247858130048466844135072971,232136929016888057851684044,232141356775963674126197965,11463960655253588438965755628086949288120460494,232136929088963244075656399,11463960651265904451611008009375528107279426768,276872349863381510915499217,232141651671449569433363666,232141651671581512439309524,475136182460442759760323802,470300479181984243061499099,484807589017359793157973212,489643292295818309856797917,494478995574276826555622622,479971885738901276459148511,37192960029468032148704,2347411190672353426660811744483,2357321966164867800048237683942,156202870093627765991588760343109051623,146230658279074145205246684014941971689,152213238994951065304191844542431241451,127613189896698616600727254276609058028,127620167996461131911213189365128111341,232140322929415510847562990,160191121988451413348621129185427334383,19554471382127853062145411762234608,19148862829528684230178511718327537,276872349863344127520154866,156867484368849016611632218903063962868,156867484091520222305033430161469875445,127613190104685844188664064776080106742,706470171562447216413640861789610166972085984663348471,34978161645170424456440,18986355939303433889258554485253370,127612703118845158484512586463124268284,232135009168210983774364925,167502525477800362327216087286110659839,15577900838654786720336648629003530,127614488228432588200567603598845355276,127614163531601055678312773031934698765,9318147621066057212337441963426182932530959131411150120206,493270070439323704448001295,473927257325489637652702480,479971886423562783526233361,470300479866645750128583954,489643292980479816923882771,493270070511390095652693270,478762960676014545556219159,484807589774087691429750040,475136183217170658032100635,3922026174300831204135430169884,2270491568369928514640777886967934911653150,4040868420433627166531104285983,1045415230003843352996321075293932646802720,15577940457572337426774320805455137,8564145010695967259195429321555256017969882403,127612865457386421971531758788262634788,127615705291866770207005682755231720742,127614488228418078286394785477276640551,70157654355363682295764274439755401808807349855529,113274941070822777973171770368961469276706253710634,15700770051611886245980391699095934060528149804,15577940472081513693895267054527789,1682483638330546918688232574334658287543599,138856393850909919394226067703757242647039327741233,8564041556880811969901554489672825284503676217,127614163670250338012240014369685284156,127614163452362010765636554326209242429,127616192158830149749253019072460203327,127615705321573701272928588130626446657,4040868419843187223391062992194,127614975214273275823504801724095735107,127613190015554162245758587489891788102,114736442708156339671885584737364972617303595296072,127612865378147377058819493693332170060,85080896402656396549126194006313968973,1045430516774881512909764895010849514726734,4090275999424091673941211456847,127614163769315770942289491918337090896,127614488287874265662590552745855296849,424361298721289841489749332,208713946784002256839533280177427555670,5709649632595774930515625438992475011876169049,3922026174891271129682211677531,2226935420860184514475855400867840923936094,3109834742898240070094595466592,435601310799021040066259318857072300434787,10304048454061554695528710082241898,1257893368645937798705734526316,127614975194466234899862878536487806322,5675491706677417454792554583639972781012722504027760941910323396126068,1399368713433871349176741867470940150211957,2387025271191850134064002114935,3050356800613450082207563687289,927948314442068510791981043862500839232142038811321723,295012731564574978445976956,2179012655275465051884344223101,51628377794402864127928607242756977203250613553078050319803777,127614488089768795952467535344506643843,93912587281875808247022337819542107401181897860517,1110809266771762682453641791405649229653415,4576211425201857962,1399368713433871349176741867470940150212011,232140616978440181561402796,127615543131651743604025664341034870195,62072690168975332872656571565715647538231651068193116152866235,30992789678531565426005931521189308,3783299521305050683868794791357,3070215825937757376390993585599,304677643065920479614215616,278084522940520854758368705,278084522940520851000272322,278084522940520859053336003,33945864616762796942788,232141209364057108151969221,299841939787431176589813190,36750202129710532732359,1399368713433871349176741867470940150212040,6302277235223362233822976114974113658020684450890794706377,1399368713433871349176741867470940150212042,276876482852898336198141387,276876482906941517497279948,280504588657459513487664589,3644649025913052998198540936654,3070233959382329738054484141519,422944893783671105808568784526745435718446620055729749569349920208,10304672444756324963756817030620625,33831673308485212695278006945752530,1045471727873531292594505487251829685626324,10304058361208646437395001294562773,33507134947786305012396238086383062,85080734083956028188793192325585905111,16771837428415488374704705790241118760609818072,75110144763119784046696184388976092633,134466714812128183962165196836142137677095854679514,70157788241512612778945712318881369633724371543515,9391707406661709114173644324053204933301360998495459780060,127614488258160074104350876657548142045,11463628500450274092453445032636246341964834273,769322778442365827051944858353740455601669213078726116,301056917940763960295826918,1383067062104277129093367626186890690045420,3050430545678850488929169843694,605584246746197078994593355944921733836165854824985728014264444409,686227027995985861230861883968009381759738848908599012569773811196,3464669120166117500091660880613578333966949824230536134847268517619199]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 486477697578277380302703215797122513695639583804394490598766492272805461510379290798774899500538722222376513493076691001939651798522671531845577780523573776007498526580615790601554057654997347599172527510973683495354795963175962071454244800925978521940081428324212973518316214594750815825822686143661437488852772535601445233357295289494861594003915719281976195433317709239639227398007187167714291160975267837902833240734872209102194450289110172740749973129238796511947638245635582620787848014731886353691609106861283784068546924490924281740215088814491485210525624932406846551141667367019651348079918610796143036572090759763795839056698976494853670147386092128236050669340747330007256804984212583734191358423138234017162862338854269783393738554072506621277736689160127572306071605350715555784823456088880225935657417000484753026842646435611628986938079805605287379745279145209642332736720631521563435687462895763679405322514990584839238203215656984997980989048977610611931954667823321403923865081206289147424288427186881653013528167967800002134909535018993406518648092440227652450498250808954425373891814206741945181647494021680151880154798082193346299929168060875473287351975942296068057163489409672836172207931668839079334065554105370835502307459582228792168732418128249073649734080260530773968181159795638783887079231197931892041841026071209718346666529603165114436073733781688725143919894973421118184249461914108344925238589098355671837837876744191080902980266263958020683483002297536853437614586346191809910925477591404294426027009514958304416276641936572254058968441358066110136500891434696515037668877851110910255393150012333128117417885658993485795438154346467733993707928535502645636104493033321822569306787456520390900664879148345450267611536834326697243549007812132675828025949700279185359539419016882439271668240276641431699767153733286318579497159016231271230880324113642672757940596602012442734883570491237320954059065907415156537399599657735412290543881630812357048678811766070103950265860950309055736750024370141069969461342037280328406058541746488203801041844448467780650019798082555674945098792947478639804819833316349398526985565781624368187971609980336301693068911212604610730782176028686085823392377864061540478318379936496458803592666033790758418556068138433808746683872970179481870563401922584063936699695923387574279723148292522983686921617516005866014386572010110584665115079583825250229167898632708909904146659405484303538672685676946834380932567441874323945507706539961385757425151867475010289421741226936110355140650959006606763699075039655848185171156352730685771504160764471030899737779791897090356771546061557097615962148002479572602894288536698182842800679504042627730753457100703328022297183563425086490203749586769756550183596275984612043733594435925739751370651009306240224762262781352208203827356763929939418318988132308800822678700555159760970283054270682834509047429276545712441963223556001526088659301708465958953859463806485007647284502587613108054635875325276830637487335033003085855847190208228517845369747411615287364086683736703654277974544276197756690927903512825413412641203447925920575031455063058325216739918253146479305725785150052417513684377123027677466686612250810596058164206838802602167090585851916136311864530652997112669099476060570305743960711335485490727561338556168111137017031146903496521585752074203645736643280859992739103486200922476266748877413111597801855970233189556819884000374711993599499826681898722470601397485572945141605214738642521184910157447471554579998019802265966450369119755944541542740260491531952548182264395341634698417124940402346165530825305230386358826132651229588532966331813394541735016930450026021719302264242037668635953540028892520479609319787330015004797135956752981164586)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [9024180877741112590006032126649421681012641480494059660804,2080014540567569833150925644613477519566343,3070159005391055660314035791368,70157788274191019820771417652012975373599321859594,34977621147236389266955,277154422952948685914143639314405402147,13203641920893782702312004390577990345501222442,3783299521305122719464814519852,305895129976396709213677102,14050111999966381715236237859570050078838498868,33945864616762796942904,249914985616125778837641376060657116729,850126277130914881896612023194734628237969880559199804,36750364191117461694014,1143455502731183454441371067261949032744701708780643904,127613189896675646419822737164685420098,443704111150462401217963587,24339961197672090489566136931362377,1045409245475748744566967040763368302585418,253907698650631608804507435111357589068,23192937139232302581421870221242221744089964220646856882362451426627294819852095366840,8564477174141454544058284523454543496356472507,252573928583581989430317104130395317951,34536232493511633544896,305892768649011490688345797,305893211515041631793325766,93912765736867304158078461340185397340742701197003,1355847134777426868172242540457853871728347,11463960639967466487439223089693168094896498404,3109815400085126236027799709413,301056475002731210129549031,1125496570611650429681560773026423375539460013047949033,692809046225270685399481760698238864909337228428681528796933039852,769311085983241382833344364080148666461344845473818353,85080896402675740247773828800002205428,301056917940763960295827190,301056475002685020172199671,3783299521304600310704133351160,156864482284994152617834145322641008378,6302304173621273869966238204061458930673512638948895074045,304677643984516255468398334,307103760558005563345086207,10142403194282605805147282453014272,9817716280778836266646740151543573,302259497341767511475595030,939920938665287537254323738102280720929023018298418967,10385831804611468424867379661809435,372367600176287973696120605,19148892559436278196900187464541984,257529536695482281176868642,83680068486708915656349403709605192228790890538795,152212184289844637297502894512967919413,1246922213702407268742176729623919334926141,574732601542172836365763706363120537214392460075378510,168164623981479793140875802640239306579,276876482798848541182437208,232137667174925385668241241,156867484091519011460752458254780868459,310722272109935036528076656,6302196416374713408170757030554476558491454117933334439797,162184477570773288781391506868415768439,310731275904626793197348728,46493628061101403789660607149178657024715083907473945650028151581086361481,51627593042941652239734841594302311605424864873718419844540304,2270491568369928554535625028106082283464606,510158040362616814720280170525398553941622574089512426595219711904,93912810349254044712539206375544389007596850554785,25475914766627096899858909533480866,680643163324260101222610276660983555008421,1045389971183051855557457433984719930304422,3763492480381408793662777599912,78433376566199279135784717488564512682,2085377960764937990516702100525053004621739,15577900838656557824017485021882284,282921259470834682499704749,83085512698250257613679501540418430895,83085512698250257613679505939270248368,10142353740759858429859604718561203,139581970548240167778537205173176538089241284913076,3070196483124643542324197959605,310731571484877536777742262,301056327482821818400778171,763345603816204320858603417261919162590302796335032256,168166328001016290187348286196001286081,39881627076877574323529694068979247043,20203597646520142669617151785052108,19797969284462789176591503024596941,153836785633552338595481368313203176173589721556943,1257898203758920446863727699922,127616029919383333116463863649584293844,1693372674072016880606894552763656025024469,8564183137609780959860970608509609967591663574,257529536695491077269891031,310731423892980938812467160,310731423965038532850395097,310731128745075759459641306,232139881090491989483890651,2218641246004246319614237091804,232139880567951265929504733,286549217142820971910408158,11463960622686691226036873982075104290340644831,310731571556935130815670240,310731571052531972550174689,305893211514984435713845218,310731276336972357424916451,310730685608816434491697124,288968249680091657078319077,19960248367123705286459460201490406,2347397888649973640971475396583,307100218206544116047685608,275663423106890615898810345,156864482255263037131804135680908863466,18256070309009600186567950853351404,310731275904626793197348845,232130434375680703805564910,1383035154872094735512829270078831052597231,93912587015087786278708939375413073179369641519088,152213888160808981061033581854731544561,310731275309975716229031922,86238945395231562683280108851854812062137321957364,167502525398566148541980957292096825333,20447016261444573349332259477825526,4129911850349087022102288148471,285340734711847585269065720,232135010050949497161689081,8564183137609780751847148275908805905852704762,162184396351992309980552058704588974079]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5683040611824113126914027161841720168783840476410664754970362772854765014351600062737381234240666341126255613001005376639995211568009699373815138940668714077123451091689468248648368761269173276468540135984124890674475493345665791525916405052896496596822277175522682415409035480804356352736766159842909356440421374536911013458374017501944113545605664502250850813366905680486755274808497120707866123266135207504411173939623001432870223008484304871972349608175083655135789187619646960521200627836665978557722689509874941385372134108613077806971099874982733357405536357986916961137659892246329152487789899448496346533936999439661830171198659950323428801561243617301573921906812580449365874292835795489945926172693510610371370673534934790153053429302649479327800042390906985382061154909743645867330968877204710317886418700757649061631090441136519999471932431608233097744039727389339898941017841497124890867970596403572754530436926301081936671486739627974838618545708128148303860414035578764252261437688992995471223017582973234562000466910800944360214463087890799963192509048070136843229573243713320101722640560364009899752017625345809313684221067697624456601317171746749437948984186800630411775208729755574814198251678976325007573881442236877172410283245327149184643939991300950230423168903391929342236310473910951072404812890272985382968475889334624728653705295293348864530908219381301508833660964353268485433877277552810993152560354389337080206157072370248106765378579792947421826752721335384471438315181169908398129348275441045265461899789604493042690518640827817234489310654155656195736704315485533442220952215239723753666296323189645934852348273310950468018901845809605858298617902043181277436666823074910596692162090544111922735457485057215504318464549606930291684365143921274665512567995587426276484525259124068984629962273807092263197661297733220082405800943412566720574288972049051560596281886216139240125480789775988884552168797785159094432841249215696996018875902566691733178544575754581621437903891099100099967330996580356841792608363511775760172761832013695500944890010225312275224427602323726503258390598558284196265267935968572145338864246084075057490062033642938136033695996328900114792965994858423827368890905518613911375843750122371812481483868860255349284913319990289329309929958922603151410623682925447924955125219596415646553657471311600109470235118893780252627718711466957529275869834635234497637961429999929041199523924668334999018712924939054038323762304587291727965644003648203672546811267960785862496536641150833219081124507112287585723832513857842159908280218395569836668607332924698961287411900668857029519172456627341021790446045519989831843184512367614666599860661581447459272228688178320822633375253301876978863465007026435743659845089647189883259115728704790645389486606504544103287681062951985417487096634829662101866051482047102197710310681226295054459611205995257669961949262671143931873807392915152942797622738750370497570395834326118137045204011229191231861301825413234745701346499528915651308742312893148512723955861833651680793590785100250130081037700594563903622141283935292861091790319344638017607006360658989113421071304615602651771501670486581866779530941766364846592277985549340628430964070999537672685487941761356835769758015330425310454459179583516299355738556848545368982169119559722192098973945866387609640235533754366203881756352132059602)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769333010381129282586754457371530637140778473517000712,24340129601038615233457583826249750,1399410584927054772469202283449840724912507,1355841817297387687454696068271048083515781,422945496238416916826626945950995508827848805364998357519703517577,42188434617733270715272351538830554621914702694516087369427898972716018059,137389718092242484091987399051076982108824742406540,10884048715314893733949466558861650835054930319,3109858921414632362676747086224,1176419675015573898698140611532091278483875709607029138,1137469192024665187052910277078966180509888436153198995,10526997206099185090432429297826153319904979350,10385851600773387999962795708033435,51628500415008086186303717089001695251712105098810868955916700,372367600248352166950611357,158216116293498875050946462283755180792653120317860,70157788263299321241804253392653026806514727037350,388385079156481668111488808155228144575661452335167923828527868330,127614975214222492674164950560854387117,706454823832560965464904490793746548788965053176359343,301056327464807408079776177,18662085013551253730998051965774258,1260188561508044662557806244402517742809950662587361726,5709682301697815305945095982120036869661141444,33507808469375222360948313726888391,168166490329621388378151885226412878288,168167301705253041100512566093658728920,1682441102953463015569633340165081523169755,8564041564191890564323170133815829575280175580,7699832327718712389158024310951550996776004160373027482079,188998251593291516706820331982107011004333375618595339053790956780787885954992409199028735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1044745086563642281077499354348891104875561787929738445510189707334826117951776016179534529573154864291226912144165982988178359251314116936267967227372908997830974018197007231939740484690661619806482567830418398796890987020923665929510932257656739025906780002673327041225028888299079240565473108781592686274354901080357982005429665782833230366908245270646126489607897290136408095965175420005426529694139692299719377722273122352853782119564018813565432984384511557865762921660837133106653084220194774920753228834521186846595824405500290267004519381522380759026622662721351783754924885150512595271850267378261260820746057727657101056314373442066170385429969482022136827717175842935393810012761455860772919415707001201024145449255814075096943252553583479460586363187870841227120066984547307661822173733091341480592278448573234284039339004903898321062819056555982185374467625174100997091673099098036561343317760746719744245362683709258635824427750339181495258199181184574464049303224438602578879826440271236411864051702383907631350242727724145057613996037793576832358472876913687914441629992636329731583079486575980242449841908106052865748407573522730019359494888450552928323426204846940418724720820119026109863445509241288577784010526883144804589975225404185506920451928556227408256025705620803847392905486841798329552250036627959313213680194057244065509691466265070831973897238085938765105706500993332392212855305449883302029801418122052133251233855677465870996116557429332276398663894889314827543600386266389293079281943076739486394399161919925736724992624847710554634333691068685056755785030696669777806443160340348082207652079772486247596485036217683471148934364608099023383332061173274967431530981534242055193147832409201817143766560601093197532865558248200711227246574108870200918607304111044825829860477475997966899836600744118883478861737755689954625774776989336002504625796233873641824450416468757972874599385811343075843456671087791194596179751335044810478389559842945061838236385532424796203895222588622548502185219191607267282152805548615060102539923099483936903747890187776353252533680189239924792982411443234112403208934418245330515317132240182836214809406823688121448407413627581314018922568469806631305843539868366879349471591696364308697659335689642090457001640658739891523953374655949334602605123220159667070669314395986184339120864661159981392866888562765128095327751222677185510116522422958574941339431254224252329070082434135046337214105202306125496277153534767981319524796009196363246236919684419899390691828585005715789625909524699477705488518349187657621080537085712226571160164395042203568860884091778437752392271985495086558542080635557884032676054622256045180721550248533078009164870781138649256745603845947024076801708661036989442495803535612937308854376856142209458753469588915000128380323805642357803532715104892532630743216823537659008953090302)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11463960622687096894043243708571430677776739178,165508845783007851997804452697260174187,93910044702912564433995729650954003001074342833122,93912542413600712449770837103434433628731897424887,15603904977130758806407461454429606635129469574020816562040381035367485101067538672639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 197545631532030089091817339135261469473135211989635370198108542843650149475335676848888474700248053613871268676841230448355907007927539768880420260601491195431484142010281825894095768358836312011492997873731740530808457058167573348160385309320493422236178869484455712616540091578629128240589388267743881158401010556169316391115062881380616925071981198119558066990985270101425029528567191628326076130639860583672845879471277824378557571000281208021397071557501734670235017870653584837731339474792828667895466276231195587305678632220934414624443823760117378415263887080114844555562985507133734145655789860102636769373374325269033394027713385810551266865231784710390018627222286371241870044812166157897116617442961095689418773824141172738720549864631756649264521580602374376968463417959940196920816413438281028489864932971748708444299900021441666545597337099255236931058901065251172995974231551183302439789806035460753994954562556906229518340283916080970182734081867118695110512128657002507162641661623592399173120857440972666079507550809890010406833603846117905548431322465470348023006044832472871040510124940990029949823056242125099621416262359780135119012012687687884037253587601806463910396119607276526592565263142259992878197325905562346444432849561680426375987386982709100379026409259450639557412547116761072611375587860265375429014365170550394120393108123741078405678940299125541868402421872542877203704736014141454770351952312445416909496098626791867922031025771364752068613999571065497732366836333642689613772425240310674992112290849094936738658391465211801873519139623125336521380210151029917442156413626939439025404307180225203811029754079522520743182416759594087000056516755655065642242662323354965677102667934983473309135223264188588068858803904086631730478904080646828285364614315601322732989956494498915915221046712052623921289708054148082922587283078544058922650301556316793914867972705259134716420129154761382743753597592952387310122009498387974464447544301764915340843625690192614068871685125063994531308967890233341794488446482492834091451064621044645581477840008882142681420663477987556821582967160704555034286219702396922094499104234367411975125632292165739157779939700789039124867327457065618943355019089982817730897276986088251409548885032877704677478793991930863300477967010452602017010916665226956448680856595639773025593015024622281985709567357325984667276985766502278814069494197632085022328056772388276544578839105569973226543026217627522259130777561925335995417204739166484086797949284997929026696953348088660712147143904959437939536579307754288113409408258102996920943546084980290521315311924243954323327326428054469200083783184195801205808617825619983815767772093818672648670703640456739747398201745361655653152115535431722209134329045100012)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399368713839539355546172405048496868338703,11463628500450274092455869377241077803648331188,11463955178168820491021458864039938497281568219,93910044675688645365398481942343982567955568569822,697745559897234303525946668245910916146917950484783468121120910831,1254961384703503284529631539001670683232095252704368720442110662716954069232172402652327161339,855683114524485984360500121747432417964798025164597353564333069303794339990323330710304274837738657230335]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16663079742620064820169285418661189826767180956537351485884510322655572219003919972494305184841230569397610224544242918767113310070045679958414605013172761434965783372308072941622988372241181570872242173018159811501032812247839229206972798565472277871696777803943502013666169702464431598979113587939972428149947406503327213649890342478715371855789299834520855297901615618439419924712060724859077729346527258069552090473161964237867178637626823540248879941878494209566956218257136240502798542750073530341919521172839400620896155366606307391823678100191358293850165241256646646684423263187453751335328699190478850155742398252652418904973847258425539959068482921186635543811464565239958215500385392126097827919531878340930618686632746309277137568572796628962118107198869973689075553877433362615678458511742916617920961441711219746388891519339280280268326204497085461212295571163302696877068632999387749266826418929723153640221887163051156873669359583871564850137875590724467843256884166676840217365936126638010272573302649501611773922942557096190147000091929482557338518701015539057321429022195690276644398205067545360693643369665290455950549374090021404877500627650898134241291621578479010129523346669097790896294050812939374030618246031947212785501427804255712460187125870390512570719550627903797775817632304894888245661858419654564327744554615524202160022071975694486065093990827820532761443664934325983240345326803595645063290306191547672235228741134961826639944139052734841845870112653425355458904480855336593892402178301330660125724798892857476962162518747646179934201873290499620366778159117452695115056729674015349983943165543017941956845404734215989683594775912467209942100629832426735292606145197929792812879270498148442639348372507456244032267175008378840654166142465281443093829912820942742254830459810218118446287331944237242109746670084787096849674128930844110649641372548088880837668783924139244082877718309801827632983673171250920203625497411590863338446080600350693835016744434191670253218638883435941095733236941611603763020995828488982508528823915120510969883160311891699823642538685638315303570250973177179046800395313401900117907769789744942924777851528965339400743763427707585657474604722400904143226265808569226490982205697510482611732643381792279274732534334538241254783364413520589550656421078150374488129934754718793396870726227651141361696200471860055848642721151617229936702123777965277312422031627760465360698543792692287651082944548633770930294968847457401350548966448900607566972061363940129695531169188504848387012391595384929885940788000573252381171975295802405896978400106363813161215585950085630836835716642630464410100032425484141301151036005698096157266309535743590304611380227506248745705477799492738806517624714816445491514836342496717583267898891885872253)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [898054769051056743229172295232649317137962992457887398,1399368713433871349176445044028785980386985,170821376151595623678765264157763645102,170821376151595623678765437886775209647,3050435381234500951667375222448,29856974723800044444341828588973748,33798380764743577284282,93910044675688645365378641052825502956463582391995,18580588902568777445043960794197692,374785746963422411935231677,152212184289843425862817900512190803646,2270491568369948395426176651499685711359681,10385851611652392138856957937495746,85080734143377150074437397927974022855,70157743661808928074830139078053885679784177217224,10214852110193959420770552565813597101838708425,139581970542792326107527120149002621581996400258762,37044521275773773950668,37045007675528646241998,36750364173507558911695,310730980162244267766460113,310729209274813191649504978,310726848091571756826898131,310730685014196148143926996,310727143239333995910016725,310731275310006506849578712,20284846157406093997267266570301145,1399368714164057909204599095736885172285146,310731128312659809039593179,6302379015660537991941904945270431745070849365487318773469,11463628500450274092453437800683805956751273694,11463628500450274092453447097860851099208298207,11463628500450274092453437800539659975906668258,11463628500450274092453447098419359028069314275,11463628500450274092453447097860851100282040036,11463628500450274092453447098455396621181300453,11463628500450274092453442670642225024498183910,11463628500450274092453442375494319843534679783,11463628500450274092453437800287440805661748969,11463628500450274092453441194902699125586505450,60668213367193257615117238406135667519054863284167055789043435,9367382056858295943669050211760290960173613156130788519660,51627593042941652239723933284673743315321011364370772629696237,51627593042941652239723932619654087327269727347046887837183726,927972069553319333354520805226285884549555807606583023,51627593042941652239723916002600061048533338468991097660747506,1143479254987584954061163355926558900293934592510177011,9367382056858295943669050211750370511207912208235310132981,9367382056858295943669050211760290958402725725056550612726,6302196416374713408169424881624244752732049096325817741047,422933242207778015147818461464058485476456643012342016849195708154,939944690966334090060445391383151230054350167122489083,3464669120166117500090928836313570436092914301874673575897784480739070,6302196416374713408169423664432080526364827211295812103935,3464669120166117500090928836346245520064958524890237407768486094352128,927972069553319333354520805157375932239888031486357249,9367382056858295943669050211760290960173433012147572748034,927972069553319333354520805157375932239888031486258947,769324239944003157954863062019221060873231523309203204,6302196416374713408169425206340868817444436721266138066693,6302196416374713408169420256808992865123837252638756876038,3464669120166117500090928702492733122046978163724318097266748659707655,7601947193780791978840234436077014276577409470058334564105,51627593042941652239723926637153986083947817980201215009009418,3464669120166117500090928836335353821485991360630877459201404183555851,7700026908396208865775168645854248145586213009064988028684,56249133745481034357376842654875045554754395552112332042448653,82964478731286747688261962442562308560392617711967641766506254,284080851479723692733008317486271816987784620360230401852120023492372062318351,7601947193780791978840234436413733967263032904828479713040,6302196416374713408169424881257803620475943998526943964945,3486193907448908450642180615955,86237161106921334563249358769065991520555785137944,2638487423531703254092267344162151870350341685552364393611595216036989693590581029,10884048717309465933990282962537072549306969902,9318147621066146431655780627772111247175246681976392265524,2179031998088578883751311191867,286549217611371255017385789,59461415802149469466523704399975955842308010176325267053391678,71516001443134824033343398254051414268628571619610722800119618,1361281682139901381664117701566247815098181,20203716508110269891645457758695239,93910044675688645365378562462611406558551686295383,11463628500450274092453446951169606232835403616,51627593042941652239723931289695360250024118311494957967650681,11463808176186310645605242390503284194822893439,310730685014196151365152640,1399368714164057909204599095598345365008259,2592644657277483645685049483824524920745802632434442797492997743814299430166521868919278067178093800653722395775282851839]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1319821874557200990369211161823951346513037301284434233366957936003803957915640179489130437781459150005441872579297787580970483736337854237560799390742968216807057983253931153172226073001651057415046848408102697089794439322801254221824738182414751145774805753812997979516300008470286628467892939749331223328608293325986286018658786540146310206936128325874807891033856797718778638535504884840129576053223519059530215721688198353274410739935892838335330110589115955846298898304250273378108836085955941832169814610528412258743575869192486670569056572807835684360580615920447959515362356716446109351446207500961965245278099226157136973136145110497249434441770543326736132816242874393673177397981081299054956067456655974867754173672938276724077763261889252565388496070973825817952963851536171901063190450318392381228234712804326390768409469638964025090415656444562282379055649579921167788437325993308133263645016368635432978977978791357455042089308730707856436263156752935153750247171773324852924923266863092445028238246459903666682459914025562458450637897500086603811779168000751054945112610582045666187026508435122024970949736458025260062094975084852202220389011581446050951775844377232531709340711590933904326779504892892677865559438216791349945442491964657658272401766186243373155195675212684069545210733517543628543893984267621988631262736322542679502399358586909714001316456247874942383644404005448425230173096713567368566862318028886224861795242532763897096422046552831989141256314314489144638190321358553110268590996630970714855163775290632788564064786960160496338355660815816010955329584649771325617865688153713581351320716299385065534827407278419154139276903619280948998388434886219288231133624499523798232538211915533645110730455303035116450948988880805021786451028147342913399232427825381169606903788683381371284831741245535333923054688005127668656255914286444512476918556885660497345862296919222543474545422711490070782049684083419074522302214070580646345351063161365021703212601220670936489378664534374715244170751125341266812644868362390523009637942986849138734101026212871407878174045929399120041782817266186474182476847425261585241053892657672968167184024116204658366730067894255164913695622740891702848911153171994676164710574568997974142168551005099188681466567584761039310089587322107691412607428706707064460000662774007575226141999445805375441737984689763481699625767723597575859919200741659768424767788421382163249452439668909696632010124220679148903455710520265965392410203204697154678614069095209211017507770663270789323696478968679750129974430165950743872945751874323685671506954212634979735133728550444255118379365992024835003448725407122869306871824547377201253434769550303178138410900633192932797909348010265183481205430351039562049194967727894431291297093277117864917936949014065894251903400741772964654653858536668539434921443260631796370207850971191921229969774584424831745498451408401479860107851614001775795604819632087607975554479049427428585891689500033605065304085829516265927737521184662814564413734463212181801432050360590819745941820929042463091124297303634149725193708318336857902164453858136282021250119934405820322918821632493808355196394492465838293164497769074387171255135509594813742262393653538053771699313537879504)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170821376151595623678765400503379865879,1399368713433871349176446647312452347539904,422933242207778015147818379785655707692461839265170809040612930043,346500024584214454328527051592516170258847237325841948573279765447760620433919]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1040140354987087175977930552015100535553326722352818565218229824379129452907531587098992703267405113938498415788066415753364349950772657407804505873660626081753997111052980611271380746046312633163249606081094280753066956381757100261934502443219372221071334743600110554132286149223373363284152461658554053052791154706060007432475598506467331650814453538385593685857545518107344732935771949493912154785443071505659470276781109973511557448967741887195491380306283370116077144066464063117868631195276735934330417279531868625279896973865001527429722999939880243589024522337266170136442966359339576321180630945073549750785559421818076299106732947036608796211905173864628641597686516305799815169332628638150095100259880130363421983723504069230389207561542715189390956363954928964278232843028260651200064092925387937870532864324658386165661008939481347233969794597724412059080948166197719346675686333830787553441470905590663577758045706730677206196442020922162000990078205468922278845218978388948468394687788731228762693972984567199707413949263551543166534814279315406220739529603464449554030593835297573523356137638536096766091853895424280064742689359272175043392340905518566214366518647501071675180701925079952074815970679828953031625517317127458578716656789468044364770119625125559355743672586094276303779324204283414508521559393681233144865035554628974709498805361091655750252174091194243315584884841675941658945005952681076754636895185454324781938004980359133757211331982305493463462662443511888617007586372911917025726766880106181573436798574789910701423977467349127201335913141594078957387366562032457485617404302727345733583381231970610169146618183797515083519148297536315203822225962798354325181105905514458979527754147725860281652483646033195151082143112675115434163997941735045279132268363581775633868393969638824035271180391839642338143061776035004912308659886957596708708342177553359385772343948303050967061461575587467018680307627177189888371147182015515103673272968039938344417055854102322734973813947793655494171629374181439906033695303276731692917347057405061746539380067493170141255261625867024831405472054471859046238725814468787794248448879766124349871969344944085103004198883695461580139191978649627706724218005035065513747507018143526137096672097348935373937053164843457292546525238553861727587572744114924131508570149420292793171167899729739940559878027520506882185448632300243765468890537073802802300197657907607438399822984695402036606096682215187062520653309528417620992883888232835099222784233122156506313230983998167943795007667009011924033398053108989689757156123087646663839692094506906419525917135162879977502976371987742415684147043099641076390247897153677868881723066125694834642804474527530322373778269197608083666579066997298075674359061234236433)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20852218768505325156099275409896424]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 489 s17 12800 (Replay.Compact.unpack 489 12800 3385972677888254554463440176263367611932357903981375723994112794551541170783554028380471702620871995421932160237912921749376504612165988348380002046833895810229495800143213123907778137129546427407938766404439051641398971014036952230060243688538388865655163423288415498977508948611766136566444972346561293558609181190770206992655545295608337235975528512426741080703093553098285688796849378940483005180275704722530784662210374552144542312182033402409336888098351233630235811273334489330425737648580418145936725380439295113263430324590843680064240476122568458433041778519579053931505926360996792884183003890256842712413004172522381916259961215854602210898495878329998399482915549494147058783501995260746818591621413299825110816003270231317040218901774829200495395888700295072909254685608316095317479374195095709371618531155735258757697128647992953926918291818167477220274142549899183270195139397739671248740375561229863371767367930642528169236959343058396146255378241698572057959770053609152521275457998426227431157023297022647403971220647697094646845608349896091320122604668307053846014537063224866881728391656371469415478715155914140772970557824103665592511708074556193872030921992519965490371610956041095758763200104019889695600208771999825621368705041331934975044793255465678248865049491149583667506584858523165578187946007777054657274763109438045924758159094054191001114019764768081255440298778289383339752941119309230327555581197712262299001019120690969809806514550827523231399159355081264906675853307254080605305468001173370296484669421524680800105721810789138508169509760836538671197164574224601509179441248536893950070877546598455893411462381736018299299417160322974030384262016497107157511704021353482937978308343287515282389586315857540212507668652635004364403845840792608845486665705998822377092911212929512720452013269928476134953318162223140094730756715155307851374819163869209769388395894873193505789597802846136777985926529842567932753834633997002882859776598957226384012930291502726357973656062870276125126149130972319064251242198468049359151002226429377772575174020002451976748158948546532729656334539687668059595068142969340543540647587589914553817114415736898638461070323973669512915638162433076604246355360760342625121119417572489667893379282385774195988181488991710216939281320346653362517715145081033235722925494190529144006591568533213140620666432428971243632702314207759444871704097387654332014913280406484930448675492579010138672260512107892363358360638033671542013365145432919862696992423281416561633513143390869933683593770592078969424098818554348060892857882213629204226608475509097398702911413120028772768)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426758175892339648847325203572305868624593322429720297472 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13288
  rw [show get s18 13288 = 231584178474632390853426758175892339648847325203572305868624593322429720297472 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 87 = false := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426758175892339648847325203572305868624593322429720297472 : Nat).testBit i → i=41 ∨ i=64 ∨ i=157 ∨ i=174 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426758175892339648847325203572305868624593322429720297472 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426758175892339648847325203572305868624593322429720297472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426758175892339648847325203572305868624593322429720297472 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=157 ∨ i.val=174 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
