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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 1187857) (leaf 44531361882121))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 88520417992845) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 45631141994499))) (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 98416425328771) (leaf 7748434236364146507923)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))) (.fork (.fork (leaf 117108257235091) (leaf 117108525670547)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 6715326495144419672198) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 48929945346069)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 8043618172539877081226) (leaf 1286173)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230797)) (.fork (leaf 121506840682637) (leaf 103914386137229)))) (.fork (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (leaf 122608365592731))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 53328528777241) (leaf 53328528744465)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 8265006124671624741008) (leaf 1335331)))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563))))) (.fork (.fork (.fork (.fork (leaf 98417499201667) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 29139809902627) (leaf 55528088969251)) (.fork (leaf 29140078338083) (leaf 29140078370853)))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 125905424130211) (leaf 125905692565667)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156))) (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 88859811120685952352403462)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 31338833174565) (.fork (leaf 57727112241189) (leaf 57727649128487)))))) (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 96218878664867) (leaf 102816082665643)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 91277957943850287122169894) (leaf 131404458762415)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 62125695688745)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 62125695639569))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (leaf 132503030849681)))) (.fork (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451)))))) (.fork (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 34638307581975))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 7084382990303170461848))) (.fork (.fork (leaf 9150449853405433594024) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 103916399648923) (leaf 105015911276699))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504365))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723570860077) (.fork (leaf 68723570810925) (leaf 95509714830349899919622172)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 139100905906333))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 96114251527134608856825886)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55530236715013))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59928551710789)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8855446076609906933904) (leaf 1728595)) (.fork (leaf 63228026200147) (leaf 102157552558725185994768402)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 1744981) (.fork (leaf 48933972369429) (leaf 51133264076821)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (leaf 121510599237829)))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))))) (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843141784) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 123709890977949) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 122610245099679) (leaf 140202699612319)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 141302345490593))) (.fork (.fork (leaf 141302345474257) (leaf 141302345441441)) (.fork (leaf 141302345375905) (.fork (leaf 8302034753247350751392) (leaf 1859683)))))) (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63228831621155))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 1876069))) (.fork (.fork (leaf 57731139264581) (leaf 59930162520133)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 56631493189671) (leaf 65428391780423))))) (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 132507057873069)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368015970476) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 131407411994799)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 70926084202545) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363505))) (.fork (.fork (leaf 141303419314353) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))))) (.fork (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (.fork (leaf 9187586568371679461560) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)))) (.fork (.fork (.fork (leaf 141304224768189) (leaf 141304224719069)) (.fork (leaf 141304224653533) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 141304358985919) (leaf 141304358953199)) (.fork (leaf 141304358887647) (leaf 141304358887615)))) (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304359002337) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))))) (.fork (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3457285) (.fork (leaf 3482023) (leaf 3514795)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3326217) (leaf 3178765))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3260687) (leaf 3326223)))) (.fork (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3522833))) (.fork (.fork (leaf 3178773) (leaf 3277077)) (.fork (leaf 3211543) (leaf 3277079))))) (.fork (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3490073))) (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235)))) (.fork (.fork (.fork (leaf 3490077) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3457315) (leaf 3211559)) (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3522857) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (leaf 3375405)))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))))) (.fork (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3178813) (.fork (leaf 3244351) (leaf 3326271)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3195205)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3457353)) (.fork (leaf 3490121) (leaf 3539273))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3227987) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3473749)) (.fork (leaf 3490133) (leaf 3424599)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3391835)) (.fork (leaf 3178845) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3408225) (leaf 3440993)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3228003))) (.fork (.fork (leaf 3309923) (leaf 3342691)) (.fork (leaf 3375461) (leaf 3391845)))) (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (.fork (leaf 3285391) (leaf 3309935)))))) (.fork (.fork (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3359091)))) (.fork (.fork (.fork (leaf 3424627) (leaf 3473779)) (.fork (leaf 3539315) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 67)) (.fork (leaf 195) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 14227767303)) (.fork (leaf 15033171975) (leaf 12885426187)))) (.fork (.fork (.fork (leaf 12886040640) (leaf 14227767307)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 105562780467216) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 116558433779736) (leaf 123155503644696)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 105563719991326)) (.fork (leaf 105564659515436) (leaf 100067638165556))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 116560312827956) (leaf 123157382692916)))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 139650057355316) (leaf 102266795671606))) (.fork (.fork (leaf 105565330604086) (leaf 136351656640566)) (.fork (leaf 139650191573046) (.fork (leaf 105565599039546) (leaf 138550948364346)))))) (.fork (.fork (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 123159530176596) (leaf 131956697071716)) (.fork (leaf 136354743648356) (.fork (leaf 136355548954736) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 27] (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 24, 12] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 1 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 3 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 16 3 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.bitC 29 0 (by decide)),⟨(m.bitC 30 2 (by decide)),(m.bitC 30 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 35 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 42 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 1 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩⟩,⟨⟨(m.bitC 48 4 (by decide)),(m.bitC 48 5 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 3 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 25 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,43759341570,39464439811,43759407108,39464570885,43759538182,28589718409224,46181904453641,151735020720138,46182978195467,151736094461964,81369497767949,151738241945614,362875617185807,433244361363472,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,182524567982107,59379802542108,332092513292317,340888606314526,393665701318687,85771840229408,94567933251617,94568470122530,367281180872739,376077273894948,499222576205861,376077810765862,393669996810279,27651248168,27651706921,62015180843,62015639596,62013018157,230917039886383,160547220000816,178140479787057,230921334984754,459649822396467,477242008440884,442056560644150,459649820430391,512430675628088,398961164933269543421546554,58794086459,55033827388,63089512509,63086891070,34536232497912903700544,178141553659969,204529834561602,239714206650435,239718501879876,204529832726597,459650896138310,486039175204935,521223547293768,521227842523209,486039173369930,521223545458763,25503961165,29798928463,21206896721,408630210234900743977504850,208931102888019,195736424386644,208930563919957,490440443531350,477245765029975,490439906529368,490439904563289,208932176760922,204533591281755,208931637792860,490441517404253,486042931925086,490440980271199,552013629591648,427975384820241810414702689,244119770468450,230925091967075,244119233466468,226525971714149,261713567125606,244119231500391,525629111111784,512434432610409,244120844341355,239722258862188,244120305373293,525630184984686,521231599505519,525629647851632,525629646016625,31947657330,33021399155,31410196596,31409672309,31408623734,33021464695,31947067512,31946543225,31945494650,33020809339,33020285052,33019236477,26577834110,26576785535,22281818240,3664450022650534889795930886273,66311590018,67385331843,65774129284,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,60940718223,56645750928,302267762492004626020765841,274910391472274,266113224183955,266113223659668,266113222611093,274909317206166,274909316681879,274909315633304,257312835670169,257312834621594,257308539654299,556419732115612,547622564827293,547622564303006,556418657849503,556418657325216,538822176313505,279308438048930,266113761120419,266113760596132,266113759547557,279307900653734,279307900129447,279307899080872,261711418069161,261707123101866,560817778692267,547623101763756,547623101239469,560817240772783,279309511921840,274910928015537,274910927491250,274910926442675,279308974526644,279308974002357,279308972953782,270508584964279,270504289996984,560818852565177,556420268658874,556420268134587,556420267086012,560818315169981,560818314645694,560818313597119,552017925607616,552013630640321,3723878398533908715133967536323,35421856170492501987525,295012731564574974149791943,2525699939344351588941450088649,2476109802223759500190707257546,3367337155829698736959615799499,311907879299243541086212301,23909610725211147210958,2416152784,4026765522,6174249171,10469216468,36780085462,38390698200,40538181850,44833149148,3490025694,4026896608,7248122082,11543089380,37853958374,38390829288,41612054762,45907022060,120960507810029,129756600832238,116561923903727,116561923379440,129757137703153,120959970414834,120959969890547,129756063437044,129756062912757,411265404080374,411265403556087,391704363136410020340699384,31289353326164871090425,33650536567599693697274,394124871286943072905269499,33945864629959086248188,200133935993085,472847183614206,481643276636415,468448598135040,481643813507329,472846644646146,481642737668355,226526510551300,235322603573509,222127925072134,226525971583239,508035851194632,516831944216841,503637265715466,508035312226572,516831405248781,2337514919485463383937099796752,101210296594,696978715159895089184689961613275071385876,2476167837747515523381427867925,2525699946428766109927489310998,110874169623,3050428136091370625695794991384,37635807919851809476890,379619974628471217820340508,305892768649057683332469022,2079954478262363281442927644959,2079965361398734984301899256096,302263925118842116449866018,116241502499,111947714852,110337102117,102820909350,111947911463,102821105960,110876397865,3733767402735228284338795843886,1399406601705811616492400286812954677154095,20203726429766389912307142815322421,301058541290304230181179703,114094936376,29856974723800339790458176694391097,461828554846805744978694459,473913975381508598435877180,494455678061052546466844990,2525699944067294602927847412032,2416735834053376898483818205505,2367220645020199975997378335042,2416750342639204063090515775811,2060145022143449308805405741380,2476152119350389026210031046982,2476177510334592010144664064327,113021456712,82956423497,2981099858849717077200128315722,102822875467,3050424500902124420003460845902,301056917940763964056211792,20852783344124462227777016631529809,24989077512599129068293972283920722,3793203039553154290014651683155,696978715322273208257674721511243397075286,291385511383846930658562392,36750364204313750999386,295010370147117758516138332,85080409585223917500413821525277938013,278084965896596592349352287,3268312835528038054057002471777,291386101679666085457367395,102823137637,232141651959884472465232230,84567363944,116242747754,30830500685095895032031022117589356,102286266733,113023684974,102284235119,110874038640,101210362225,232141651959884456358908274,113021522291,478750269027835068952154484,484784271504135513069195638,3723878398533872666537954611575,3819501137640591737,3070237586602510439716137668986,232141651671581512439763324,267200943162201960253231486,2198811231504886504404969623936,3783299521305122794240196153730,470287788290532664729211273,105505984906,8600633083084023788327799076557196,470277161668759962972721549,67797605706495997883648211980384342417,664302963572076130396118206641637491347861,3070244840157428127491185906070,102283776407,2416744297419774144189433155992,24015571433298488652639064568369561,24015492190628864552925920927945114,85080896402656397139494066357909393822,302266581756288517379789215,105505788320,1350384004144521827870069290032077545410977,3723877189608053071708579172771,102823268772,461828407236833154376339877,3763492480381354750471275680166,111948763559,28337477658498314113448,301056475002715806500065706,3050424501049752422387882791341,111950074286,102284038575,3773381483992414502928971338160,3783299521305122734857978089906,2416724951802412891149093212597,25475964356764217491936660864537015,25151445801896717317554086385226168,3525797111177821447951515521465,4169529558678970041954773569979,83493556668,9817300338970708342938067867996607,114095002048,2941500292524776632087035253187,24015492156778941603716304036172228,102820975046,3080149578991026791500423827911,99062419913,284125610047548079492993483,295012731672674566863458764,3723878399419406515654096589261,10385831768338971542009828030419407,1881880445346907620353327534544,297430878405763610013012433,3050428136091370625695795515858,3773381483992360453135567819219,10304078169458791172989369094705620,25151356650877568910254172615152085,114094805462,101209903575,3763492480381408740881655828952,302266581756288516842918361,3050406367162458202950262493659,555392668548685884668290331002590109766109,33650104160455031427551,3525793483219698919142050632160,2476152119350389026202514788840,75729922594317519256485578309858745209281148339661022053994996,101212262901,25151356598886822673028004585443830,3070237586602492414317411734008,29856974723800339718400574870819321,3723878398533908730519077163515,30830530399284500837764638853992956,25151356598886822673028006196384253,74901983743]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10263060775777739749907844716706181232647418345198103446290071831968749658607013037724919760327217166612235760692065025880217204367115278625815156403423745673272793091817204035333243441118357198550625012765419987521253870533424997870025061319661790602106810337913923968589783033770684406660842402254600277979468112480648452866105082055467512746336752385997160730381219152263841999668189737163438841182320463281761211741508466309299937277415091913787847554656588403023310187359837864798239491922159680710480919158445968874799415861748973576077879884139874150310101259568355878250457179823033375818827405719713458993302137881152039025825013950432786412312406684374056635125640072468254337250335065564910600184276454134943662496425566285891929732497054996315199529331028952537025756593014257389101548012989941306531463747256534128114374171094327497197333158678364186164269344530562859861624935050683523540859196403698191707830247718424750877794685826073977234447639580886398480913534173762368022027421285973270096263695040968524358189093886748856138560662882424355102051918458120013839427215333225027386189604354253302578360687337116704984041891122633326098526748079489465160765423966161013945722923048879918290906768011829107606407171479103641241542127556131470715720064292992680034231809676740241246116133272295825209281677754422964346720702146877600101431122632996573401941621891451774574225984501125401817342591131827499457905283785679909698119066053739010192796576539306775974669161750222768267585100309945657819719524548274651005230948050422455416478987067156425853420596823236240912389801886836785027190079898165107004432609183603935049290313100593342307884198442644767383215120502244461204080843948760309851199807875514125567892807922975106740752914459208982914608412190776836684922126927182636271015685314268846415276954124688106340338434187438720886254254609477655320351535258093431119544996336244838298299437825505433324104903623326056500680064299305264059124721174531015430771918528988833458429318625070839896959993208137064476855410220938241499291195308824427165817261327192190725055091663106155592455295258985908451561200666286642637442199405765563542340347334975605850623391716220182342198008309906843558085314793512345169553147954900728958002724149078069490107717499719195605117199333328798116966482295708487312308164248443286043668177227914896372721341269538670088800600823932289382001140551336219185502248019937990952779319013293868893489956302709254586602226080750788523623720052980426199156577302042815626525207219187752937676321876239321807969278094517525000287585250934680196210910962791773265519252231342376026705190759813036686864676561288034090886006114869691920027285468306607683194485848325647709755590539504070447867362651822861683271067093147383069292990782777756635690109893423023980043923498632429385712715604262559879128025476312385769965088028506351644957862600377266898740812681580911378687793146149135782598934648983550037209164140313774053876787708614897486335657617908719366485902419182921599633345377787571955343286025778118362636987459612586838223800434369271970590155505638948679681729997469638806985090431680173690741288609184120021936748040275143295474594356681120140471136188791854330423576193571829896928787554569233742009342115198388852660587021923295341839745706851982584650907302709029366173413816528137215760688613612079563841604124340144581041433489663276964516377137699412190848287140531295997594427909662970084609685592338833719886932143578902743362147438149000811012459092733077253548997140344177053641376516792533730640386600287288271163273237318268155807066672942414253479953723897802351172480073655543929415359199257270550043464745563703971815740656473716869822708480183551688693398843428174606881130444878999180381716521048174433850160400502331944517952456802012549992877757913541507964454040736653109997137204986487145021547571870008849160962137600926881158195120526867715449518706931594866788675735264219418475520410317177828691338694454986584544923432003783100496644630282163874963284964761499193876680858834773389093001079323417382491077240810532604952424410548890681334636024278552461969690293751436286703586258445462606892209496712633037416525399683506758554839419976405227787944491732290885632012214665958880753367263785304515347211160819802628864488321654756739523612329509693225024015644558886914)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [57159562523592106204728568221783953921,24989077542822864908519858592584195,70456386216624323759461067773664432647,30506011840789780536712606355067400,372358007887384040822149642,115170382347,3050356800613450062417428124174,59818018515166774244110451217749119506,24177890131257704209623073411109396,30992789678531565930422283925426709,479948568225676996370371098,70452816175774495827795735522111001117,24989077512599129068293976579412510,479958604479581744309408288,70457359891139638563532955323616924196,115168023077,3050424501049680358194627777063,116242682412,3773381483992342438735716323886,85080734143412216007620653001469497904,3773381483992360453135567295025,24015403004544226530929624579445299,25475914766627096899847914417197620,1938453072505124126963317885607733932200502,10304662541229516724192954207572545,30506011848043778176258150432543298,3783299521304960605267365433930,25151445798269497118827035401425484,114097164877,3733780710070000138491606798926,115168154191,3723877189608053071699988222552,3723878398533908723922275439194,3723878398533908688737902826076,116242879071,3763492480676610742045980365414,3060284498263155432327999656553,22068380834827200363113491885986410,3783299521305122734856098255468,28558900509164714133691705498047086,3783299521305122776637540635249,3783299521305122741453168022130,28558900509164714169729300220646003,115169989236,3773381488715303467134850044534,84567298680,696981374102783336583550534367036677165689,3733773447659456241663342318204,24015403004544226548948421135438461,85080734083956028483959120700346536576,2773092081588683954088936247940,3060318349957280364977865233029,28883270503974387380156560709915272,2337507665930509660763399033481,22717170333585490824875045145940619,111947453068,162184964378319173067663356096038965901,113021063822,3763492480381408776077034001039,374776154674522877107835537,4209121870120538982411681272467,3723878398533818651929728488086,114094019223,20528274693986792055417306857509528,302259202175810550217937562,109799772827,24015571418791378817272311907095197,24015403004543193405155310282773150,25151356598887265412911167240442527,29856974723800044570495402229895840,372366714822651027402134177,4209129124560900398920001327778,3723985992931854458917058515619,85080896313544063617944993504364597924,571731539559820266956078559138598772413093,305895129976429694563029671,34831632655246777520809,3050424501049698372594478256812,111949288109,374784861591768861665694383,3070233959382329738058779628208,3624823851101936661010415194808,297428516934256594264887994,2347400303698572666690706477756,198285677884090736703738561,680645824944624516937202231289189549871818,10385851611652834860714722671235793,489630011036498777707057876,5149859945552664878946520334322370382028654624297144653827790552109787,3723878399124258614864468775648,3783299521305122770042350179041,70456386216624325530816945786311742181,9317956058027188911068416241286539404453251273538647954153,32470161148251430589163,454574999821002989960434414,379620269776376397172642544,3783299521304906568672933286641,29938104371886057809117016161915640,696978714916565614411619260651752140182267,3763492480381354750475570647806,277154422952952319776017004200585204483,114096771844,28337117550869238256390,4576057476125528840,29856974733472189105270564448539401,2476109802223759500190170059530,272041074722333990310548236,3793203041324257920268679123725,23909772878986988360462,32321614270791040504592,3783299521305050712447506158353,3763492480676610709047746138899,470287197922664710911759125,459410703171527897864082199,295010370147117757173961496,20852545630620338130295177129366297,680637185043761743939122031412482794525466,30506011840789780536690616122512155,30507259758095331026126583596061470,295010370093067964573192993,374785156793719442012574499,2466254643221995685269370573604,468280382616925646485327670351186534470438,2515784337298990773607721866024,2377115705658083197936841265961,301058983453634264909746986,308312538371322039957984043,278084522940520851268703020,2377115705658155273135950140205,2218658173032152683010557219630,2387030109256474025168583267119,2466258271770738362762127217456,2278072040624667082946726859569,2466254643222374073399976661811,3763492480381408751883483222837,32174472690159508329270,29517817271173190390583,29517817253581004346168,30108185121534821667641,31584104822205691007802,26861305980577678693179,33945288085635041661756,2505894111331043939924721013565,360275537912893099765470014,340930363831955191593767743,340930363327552033328272192,442485446296811935570006849,360275538129070279925764930,442483380261475680100225859,336094069753274360757031748,319167042135229309839872837,324003335781555780356019014,355439244482743809409618759,423138205676134613663028040,20203726411630141056451534640911178,308303831273901293110203211,308308554216915279507526476,272040779628476411782599501,253902021312832249476518734,372364058473490014717514575,454574999821002981101966160,379621450313938522672108369,374785746963422407639733074,1198400920284492276967687263059,3070244848864345375677988148052,1267801729533547841065361478485,1257819624170995367112986006358,3763491271455336935668464653143,3723878398533908715125376586584,3763492480381408787059264885593,3723878398533908730530352501594,3109856503562975099229216084827,30911660032861337989466484223644508,35049271596843900279592537636475741,67796956609947007405797159546214552414,696981374102595161235098419262847787504479,493256788495342665231176544,4278446517043463291804777190241,493257378863210619048629090,493257379079431785848836963,488421675800973269150012260,4199240119621819168552352551781,4278468282136083506145896502118,4090301396164705704361229620072,4209078345839049337029869605738,4209114615680069486109910995820,4209121874843481996410426233710,115167761263,115168220016,4248735956100614165207198208882,4129915473879630650048376542068,113023030133,4169524719433412293938318611319,105504412536,105504936825,475112864947218479671546747,475123491568991181428036477,479956833592163865285170047,479959195063670864927069057,107651502978,107654648707,484794307758040261008233349,484794898125908214825685895,489619974782594029768020873,489630601404366731524510603,109800559500,109799379853,109799248782,109798790031,109798986640,282920816586847326348252049,282920816586847324200768402,282920816586847320442672019,282920816586847328495735700,282920816586847322590155669,282920816586847330643219351,2317694585100622575629924045720,34536232493511633539993,30255578934535570723738,34682797512225863111579,4863988760683451294,4863988756925354913,28337045488880106607524,36602663928806581244837,37339633152164432024487,20284796639806441709977091107197867,454574852247070182097589165,170826001184781784651494566561061016496,1267804147680352996499180032946,2505892906980683546669371757491,2505892906980683557664488035252,19797969280834683930549271726265270,295012731618624756815860663,3723878398533530386369204687800,3070237586602510439716138193849,285340734711818994744169402,302264663006639271734514621,2476148492572930182314990343104,2436534410725430145565474788289,3819512132756706243,2416735833167861145145346495428,2525695107773648276458404778949,2416739461273719756116578145222,4576066273292424136,2476144861072528324441068770250,2317670402747001198388252251083,30831778316589461103425851427263438,85080734133505068915752721102109676497,2525699944067294602927847085010,37192960029468036305876,286545674791597047582168022,249913038346299138246847887147439756249,167502525477800362327216208234809529308,232141208373131048906036189,155537688445777277531608459808732091359,10705403166358850700887272667791065811720246244,1377629194593401295419422526826369738511336,2416735833167915194939288753129,3070244848421623515705372251115,2416739461273719753907621893102,696978715322273227600782983254887592301552,63810651965122397204138449283530167284,2476164203885642158507327034357,2179039251643550627919248626678,2129510768264001333967905723383,2476109802223759500195002422264,308312391481982578569745401,3070273862641348312204681221114,2476167837747515523384649094139,3733781919438559667073521161212,455783778066684812883104765,2179001772729533281170834887678,3367338364755518351593353909247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2854663533469733094094004205052362804303343911373470287870184352360842351671269096225410299731899076257946442559568240000385664720381373616412489296595397107055685977455792228937167619309783131893620837644956794613677342407827498272128594378577624601964508736076136358363429242948073872463264727881367492284156567422091955530771138294884741819572640001627853340075326165698647309986547673237950516164757817842291248288107389882380889403819414695758195423582481919414654226937980843904107224864532774102259157142352382331213164370429656895176947273268154850559688907526299663001641608359175053315921671227803401372243524301924873353082827072729900308246809601533243887895285792234539244761511787415163395240108005288019902879960097125582027648829498207957280304400193355265164837871942695044251285217615297197657005657712545463718979557095659613318376914967292918432870268223911221635096124816779740884917708492288766209454391124146171174863390202690862914496876039442943074137205249847638283179514925869571926692480323991654023720506970766335173755125029079353034334165319380912532435986013651470736292132248908257794946830308859202210403020122598037379131312140843350389233317795802633568288155020320491808885246879496925781438935124736891279421261005561134303521540676952743260624941485307606147214043152493474237056467258011825937808278647899204628491298292290668325941843906180058989577201563359510208896639199752894318506356852956152255737594824379610964861213687716332009928867786082018994718452973265290472996047207903283855753438925752167205330953087459562936845501581722975278634642879412080526959210284560786822414274137154301318167342788090239606027473785797274102426330610375718499543269996194733125926046527521478970994295151854420063585796594285288469158934539997817799683435046776655858853637524275997566343189128172417245955409799578617629204420341316033981584071494571718222983559971493232889569763365168361708799540585075980042528321443317479384647031471553282576002902241803180613513223050134450993032918760815644928100608695108640105452507050099868178071345788779591662864540163624341650284530902803142482256123594802655477327176883356698463769863517531635903484456784092907679506811049435617387170757345960997617236454817506895313440357682513930761906924471925703423609552725223192540291955495999424326041045354429402893208425203094569443978358831807532960665984036982935454652828091350831305559565854762549907897445099580400173580844392589712265982016951716358453204896264263351115794546944870228029327076441573699583435585883118323220530239739396082633705616141933489575721147612921046662767266798343017321197841325567887789500450298618681933946066758105445863127944653483363319402238701604662932804059374363703268730048972683678589021960923585730632235974932591166028790307049113799566461015264040808010802375173980843125004344596704869367253586598468299374014675208130943131325454425233333709321382583133481489715518079359850528541609100060143014701271316816386262351699142202611155998782427693476656640346678132681459228350465771764340725933137169620047972338257773539640177069132241872807925989168786307804942708793171231302787170182643625971970050566327076836221402521986777330587759694040401723553342605143922456348263613954383983480326674053874895249808988798955374202347930945056718737918139630286301147072928870845903412799607222980282065821774556321079519050208674504743559723325632331565681404193097442250492683363325612158684835463400625819166240414303866445151294519801178406101281665564224677585573830023459991344433724797501759091844115495801529891443702845115476936457420496167582835978711057771820707659207421669738537097580389287187057145288987767312142780242085834995057043546062475205987307854401162588532656324820318280662218657190931186024913389949832716245701683278362276653379297166109547739738832901159095132658190335907350811273654800420333352933162220767910853043028306551338088840768376470758772505706854010244290083803864338371111946721)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [411048357058066173695497216,308312391481967185406956545,2476107384224384182159026230274,1399406601462274136352246328366729336624135,277154422952952319775224271699651990539,85080734133502651064185549435918652456,27585226001110549700297291700278314,277153854956322717085961296525457658927,4129908214716200112151453111344,696978715322273223973710376501422668944434,102285612087,277153449228916991009379161167478527033,2228558062140731386156382819393,3842681951956134581177951196226,460609592719251970575701059,29856974723800044570495395517994053,4159633292952730481638818845768,2387020430027524740010880668745,2218658173474874540779586458698,28337567983399742739532,277153449228916991009307096971806905425,282921259308705095377491028,30586903770529177222913835043853398,10304672454427731070294098092790871,1257893376615039338133994116184,658865095573719212305854200108931993080924,3060328028448395935792596391006,3109858921414632362678089487455,19148892559436573398894741836928096,317309547632615659758158690172641915485339541842367589,3763492480381246525530747343977,4040787420632753455921579234420,9612937585880030404177053209725538007038655396531092526204,155537525928988365603506984596575097981,380168002392596665094567311982422365111180523290694789,287759176754973586400646278,287759176754980183470412935,295011108088942715088802952,2218658173031756291474678879369,37045314008291889779851,5397357526731373475494443725714463767805498508,291386101481450518387627150,291386101679666081696846992,295012731672674566862410897,2337507670653596706381431477398,295010370201160965587342487,3763604910925408868345193043096,1328615238961551985241418645183443440243865,85080409585200949090504828480282989730,2387034943336042406934912079014,297428516934256610371114151,2297893588806168727225953850536,286549217611371284277499050,276876482852898336196400299,15578742729772703643040896451089584,143572851136438699122156981934696305841,36455018197933184128179,1285060426603059688528929517060357298853045,2317670402746496790831940244662,277154422952952319775224271699652515001,35126023839134861464763,297428959638095568348845246,2179001774795568621825156584639,29518339723916216669376,295010370201167567220511939,276876335278945732292908229,19797899952564673418709661704131783,2476109802076023400422259463368,516713542176878468666013457419403722997683510306693115406431950037,222465965398038981539828950,3109856503562993133419739550935,10225193418219527299371861103900852836386578946086748230891,3783299521305176813237878625516,28042438110221288936686,680641837260320210849177688211651086849265,696978715159984189434856885181354175927540,227305653569578170133058805,1285060426603059688532029074533869735122169,2476152119645536931389383808250,295009779833293012843762941,33208084954392925541631,85080734143412216745436372754323117312,5665069925587676673362733793092482113867027734,3783299521305176784648696468759,85080734113695610434880810926968804634,19230042004891513066336222298772763,28558900509164714169720504396059932,58490900147502390790198005455315539229,85080734133484510092530887390011888928,3060342538067312797528396535073,85080734113695610434880810926969328931,2436561009897618968197820126501,276876482852898333780481318,24015403004543931401038843736167719,3050424501049752422387882267944,2270449032992933821782380903406934020232497,1238086335986491268133580739890,29856964820279730287453196325000500,62276107467147748232643990811998510291053158996045869745509691,28883300220580402643788181124977980,305895130084535885419648319,268414002169590742817281346,454574999820996384031806788,2228556853214911784722152953157,5149856654543550161683992724341387257647420915510355088554293553468752,3763492480676610735434146157905,3050356800613450082206221505874,3050424501049698372593137063252,2218658173032098639815028774229,168167626293139806569753700024512582998,2080011867345974132072969990744461946951000,3050424501049698372587767829849,1065681701128784267321395332142932783121537472054203748,10142373488557809100456557798528358,24989077562165678022353925388408167,80427868191265314913304215336900892012,29858074032689555152161891942962541,24989127097901136785827552086332782,305892768649011490688341360,305892768649057679571948914,3763488853161210035830299432308,295012731618629172311758197,3119751561396466806824578520439,165508926764074115534252844199817778557,555407955725550533873889756378362844353919,23204334450932379557535878146889089,24340010752750362402902629859857795,74445774203715787254945616538280203652,3783433726238289540885537297798,3723869934872201397276067009928,23909772878988867474825,27599482034482358162826,2416716488878863553430177355148,10385792168764824173152388099904911,303470489268775985860318609,135596834322724938003780128137981990290,1045472393785732161168188804388404248712595,42187652673967430688329894578991903749140362885057409045187778789370959252,152367255374054305724067777887879167391407429326231,2227012519653604516969650643044061765899672,10142413177601617588666006243120540,36602664199287515420062,232136189759849295519192479,295009779797257610433041825,24989127097901136677734560738088354,10527215014066920793887280893230545737602831782,374183153098463745821511475211967241250153042697917866,1328622551581698688971666663038947820574123,577178715886279451109385750502753301632429,85080896432393560500852723380489983406,454574557099165003281634738,3050435381382074904257051628979,3050435381382074908655903446452,3070233959825051595825124316597,305895129976429699126924726,422248705955257,1901671769201714720458137408955,44214974365898902536844484252674918008472383722941,2387032521352242679496432883135,276876482852898334854223296,2416735833167915194939288622530,13203217279740861646243362987357512375764424133,44214974365894249751705042562472903095274088568264,2476167837747515529981718926793,3050406367162404153156858975690,745385576194913172782740968224239723932181096334104017,3050387024349290319090063021522,3050387024349290319090063152596,3070244839271966386558696986069,2436557382677474330519436203478,1938474340153056681988588876679491552417240,9087618902005669670419954672145882,2466271568626570575564973413851,302264220284781517201020380,302263925118848729359554013,261155133526676650779710942,2228552017806835285576793920992,305893211515041631793321442,2476144861367676229619079419363,272040631477986096472167911,2466271569364566459110237279721,307102579966384845933778412,2248773312146818621128288048869790425093622,2387033729982914386746694342138,2179000564689157382078107883004,615300976753017211059428764651775691265534,27452033929766116103679]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3395548954256555598040538800696863344558681664016318580959352449321132733398519834839627110353846839202364161908389791354364533356942359731390321750738828007067111499023347984657875254081668343168888613886428339839814226054084500112805997478038126663203933193188221922374781822484035775747959690110895770191894793207816352396569161329897201554256494816396499776004623400648409339838717697720081297074034858428443745131264178980829334720196101628151772674787723414156168088262089218276534513390605933060667402918969496337871158523175134348057262172375498652096320269744952109225155495475863507772288321803156892345883098455171833641333425051363906153410362242593384234698604428789415768477207936220148486347178391841787761845730078055615712265110482006146610303136044348527890620020072771564634007986188050202021853552507157364594500642622622595599795628448781785297669771703235011786230507432665343962575633152405037979395110726277033469200068701662697404909617597002600614128940732432239927658620198155272284267990309777752884943381965554419359215682857946111815276221114877805868046669470956802555142778287281871921774049042964310878325306808245968821620148166488937879855100623507736429159497726038574123233292797511460086306988780496495210728365573988274591661888782790195817995187776571408922555299419109645065424834949719806049156328041204808723574184500210418434567363938800796737464834312792856725851454794050269844953057436557620592314248441327500964243364801741807946730442358627452269254519317173042436466196816774828724459112067522797518469893708603499991183397775273671510252807003904198612728021901441067139616199712859014636177025273327523552041646421003486737171907505686663190856253464108434998746863491489899217748484926727523551220254772272213390238397213851501364402332707840381829953331102861273656545591110182012126099107322384666119548295944490573421511434954473619036641726067736437988556376940087497122028942664594802463152313258199937578592201006605876883707100684304937059815949752308338277443390387780802971932341355685983416808467639435933686697112226991496710275990974081740131044575463398295553821191113505121508785221251111847187150507481948935917618173492828849470873101501434142373367030953542462738916893098137838911819891085286448837627679125972783355477456600069722248754749027188007665907714890552156957102046034027004302921557282892303143402144730000996768326093430004052065484581438369941881195401987071353989681956723307817734302252849137134202482037520197424744853970527258512756602505293719235954909147423246790343391020931120106562056478935123431998442014418371726953503363904919959435840371664325609006822126003865188146569417130829286325524573599124131201612646476051688327557279233957776759127020219658904839992258713440071642859771782486784477611588439131065234757739332744543287256818427833068745930638399511200882675746863191074337711049980329589972076919035629602496973305637987722072975891001956280132171569623444833278864314338398783628235857345241765055861244165507942415698039889689556497239831732645127857965180534575913490441332119111574402315801349883110311818730113573908687825933899135899276648880297513020280995138510558405485175687920107285812295193347648398509449721914788938479762559552321099126638265096020191211337000727281578002112331029044537524695140127802473960543122051851427548384113202555467108020235037791816508902111523677949258176939504101221061416760279731179564544102009381191391244982312955991997995827429392570911105704682107025474983407912554050515712776778661116888637666378514269211193)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3351078359224915456,3070166259093691409269766526465,374785747035484401603122690,295010370201167567222085123,36601619197035313534472,74445774203715786664649797383481398796,284125314881608709078586893,3723878398533872664338930374159,127621060600771240447890036323971503633,459410703171492704633394707,2327604145616478826740408555029,264782501767774641478080023,2268154009510857614275298367001,3070196483124643542324197758491,373576969906822826396653085,10385792160306032874741118528525860,34388009943404070901285,3723878398533602450560311924262,149555675508627120747522684244203804201,33832128924828120125821589575046698,81853547887129930875219642709465898562784730420790,10705468509878707263358479067132570160922105402,3109856503120181183866148918845,3723878398533818590357076350528,924931777783629687219590047155542843048823326352021084,247857539806734889492551262,307095494705136548119058015,27585225980556892053241351174395488,2386996253282290156061313078885,233964736563418206875528882790616045161,10323243193606833109676427832760061685030465207014581933675,3882326258719940343936451810925,305893211316826068484101743,19148456740462739556785849406527090,3050406367162404153155515979379,304682366567314857698268795,304685908918776304995669630,307104351286161486278301313,3549205980934084226,37635645810052944598659,37340443892473248224900,35126834603619243169413,2387032527107716926675613652616,442483380261466868974720650,305895129976440694243202699,308308554216915279507199628,276876482798848542256010893,302264220284781502705276558,151133585935835589569189519,459410555597586292834473616,272041074776381591135360657,272040041236183747312162450,459410703171527889005483669,301055737187024657055356566,302264662988605082016061079,264782796915679820830971544,454574999820965605759784601,411053227052551430178739868,2951402603913293970901254084253,3525789856442185959491767670430,3367328694677325181649181906591,2268179400643084937144448980640,3050430545678850488933465331361,3525793483957514632296224036514,3050430545678742395942117086883,1109328479248702872074074789540,165508034338067274143738734399155345062,3050424504739029172934121658023,8600633083084024112648552952436392,20528274684314353165447461222389417,33832257685097987925525783196243626,10142403270453049909069244167624363,10385831803404904617226887637538476,7789386226204146541703005213365933,33832327020622881016240913838642862,10385792185693475230774514389128879,33832128924828120053757393903425200,10385831803403870788840456084297393,10385831800987052239343518724789938,9087618921352024811390322480584371,252574171982455164671260796174225282744,10385792185695836269885367168308922,25070296340730316931745904729921211,10142205168611741242949953351456444,85080409535713575534448336886492698301,170826001006506327374966314484598216382,85080409565416877166995646704291878591,83086161774936595842370646887915394752,85080409565427757499354152972433266369,80427868112026271033429461185101338306,277154422972770233947747054236986676931,253907698650631607918955630976775788228,57163132643667681455728475384666265285,236630168396478300087043061359214991046,70456386216586847059251190246918002375,59819560017913150879960194246011721418,90989450175546810246625740673175795457172151736011,128617809089700860333219428829049656055407378110160,1137445807864647083870656279453923267145172274601891537,1248192555934793988723529972610682611881254232887858898,9244375313765968602896380110397918853172734368122965006035,63075383566513484944581720876392056029989186905497731722254036,696981374102595161235098419262841076455130,696982703573979861394791368157268372231899,9317956058758073430759218042018397655946250032988809205474,76337109623497718657709129788471994581515032386769010393487076,2416744297419774144188359546597,10884048715314325628384766451984207245547149033,1677068371670753600593998911891938563757810,2228535088418015971499210839798,2387032521352242677289356564215,2416735833167915199338140571384,276876482852902735050086137,2505892899010933409718121436922,2505862675570295097027421443838,305886274782577214113617663,2060143812922481788996878210819,2060180080992452322434877003524,27452034198047490152204,1743228743095197694121862141710,3109858921414614328486222698266,10385792179645156549684050672260897,1274163412410282578828060271914595150468904,3109858921414632362678088963881,51629088917244676739668132521815474473700132301360924301989678,93181390361200082581073870722054971012044545857332,1274166735480291846949149913810858382726969,1225164082748972653629975452234453134776123,24340129601038615233457584094713710,6302295194155570931714910136957507375777986305329454159819,82219012864281982376934058461903703322389391611855,232141209364160462244976594,232140322929415510847559635,272040189134397693611644884,763336833824989637076031514243828459512078232599926759,232140321830521806995625960,84415795537755828520043395090938599402,1257898212318245739056118142957,84415795537755828520043403888373798894,574755256735600689969637007068776442420027136790534130,1257898212318209692665838442486,10142403264408420504685349713516539,11463808176186147861376548031508509891043399679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 240799452153639114878569026972177755749914210324789925200610307871625402313142746053862169109743621307095720913912353052691718581058078935366097449677771756764808768137659322374169947106745372657797089469856453767449690959170023683121340362155904674834199503214261406216193424633981430375953477058526912493940143160051675416198435763837915037838081805093794461105100732566294330064413170034843454599528612282278769327998085705047518593397102983631201377068244268018059252330129773019722772327745839305222155762578735274471214680575948988828412932041605878549183181993236390796659787377031342540196602137292594481970611348583203322712738850937049474827294493996095539526910969514182898258074521934945651823031368852083239788069403675180639045214547826716400241619972344402219204417554885911248837553311479872390626745310114235726009357669786276908244397279212560699375163143348800558621508703399817636513368250996801641936028091062289372093809660511690026664812197926323161005090055581619948672614586494532774238407691770167430043924492071152899573515084944301118402884656734736464693417375919431857685338769208900818576664994577931565997225260972711180156151100756047646374203177006108771697781733886756370932404681116743306041621995671572947642175077494214999208683216190092622653862842598928829146338975224375886549750492544987295815463587424396980683502968777018787309328051966244321626329197227219160080153089360231463938570532966000537292053195354476905796316594642870962776977140367123879502474179679573466017905754152639074058315135533544059457406172461955737650504355464952560605410959953673296619661567709707147023226817198309656177415782015806743339585392488074503525917918065778185814221123563084976754000112513926357606274888877321461097127380310037538751841310748115253858219509593484350424011285257386194878925322948355567775536052724083104357764487107119445498264601640161622920367672474571863451944833423001083394051235354833658903563157132523126809170674168473224664938028446050937772306867713193802179037622986963525564413553576639343562621786815531619028413391813137330967360458928498332800314608427275587131857757484518627591423754022108603515379717875886430947744605982058315324248832078830527229566321961537724344300536247734667908028721792999533080496048714313830242787889061150660935708649968874507963251157275070928369401007721957963608558382724703875942373842130967118453087557743464718156646890362904869015126330909441207695373590283542291844246356089519455730716956142261766264209468313510772483139793722646690423011217082148481551426270702314263791035445346693465136427105332152629507090212125591291821673407116977334023176271827209897380941540001780981465313674587030668742913464730137511104393891108159613376899594775810695374657683629365347506449039742446634430904493610694667254375900400913330718484157884023853618936551765883894058619943628018255077484250844321233008562044262074576097625216553723590842698219912405621171523594866275385712832980043022726306756953527074230457111010801449232929960532622844580685145392661942918259421032404316965991298690194042285366381510969573744218241803825999476837025976369907445929801640363626573548127632029717358734354029690777985438758754470486981754347295020529403175151325029375625283909226865090599035753566427919578425719098154984961070038694515340100801512153290698659072891736669886869756173801260254981855860009760790073953510479910455231416)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [769323143817818717250355241313313319382624466360867015,2545505776507424242351017203996,769323144576054943036137898156358568640106574146968007,769323144888352494081401612187169088093859237584247245,3783455472735853074806663485902,9278155466340352298014646960429580409846274513,422939871464764652559651138693894552681077997705418131982993627647]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 208093213438308291962374753684135078936495216365229668492127913134569250801126763459082818420241511608020995121016686589403522245659236076773566708378340499774277553740441054791124866163919663584292826918882916107589074843352752086413837892241992683095618818686317367561545619388426854445157292876875052015382792619188474386086863516985434798774550049677114165667497133644831846950097729440915676575236397278239762310198930011107045748653768826425795940531421144638598697091315037202148478426432542641911266859583301776774618157311368922437054883007196858141965567761512294885798503315967701442528097324648763065390297547178861882913402257460379648763738722145701913224890932728061697137590490302734631203920193151950144664306661667250881486379787917703115776109023644114962847777809672933065751599314221554783678313322858706820887982250251886555716546293293183600010748800668465467669146845618556701912660321060738941492991366059790659039578276995860214777060556076166217839020887924420203904410317651672507897715621721683536598904803191070230007675817320703522530193315151357446429872087125630420795600912264269252794427760071562022098102079759811173377416604022780599584005692351825597188922651743442656872234579332234013801976508162239088085413476790840317326119967949510844597429419308719564894019438079493061766150911665852816338425575855933099232165075344826453878337931878055353559393626990555180757519372696571792629592397328624817184895835362693307867473421332124901360171954742708922438127746298185138756791416733356561554893995355950745811185083007687962878086242829491759802427566963448418167505068063985922372511980131580281426851357398871447389204782203986931912333900233596781404476872614112028828691466122360731004105991732413015976654144765374242491318062653758478227276708711008792803596711418214080582527643217703467365102133286634818730728053293217447611702428587838576175962995643337811280307748009662552485435548347372360367584540316971593693102688514113085435193491156081439761440945064150580722738676905234508094705619196879515290744906945494563219748021366729888680083609352386417523345655582917259152481618658907422360209236662387635966954909545329132655315063691252646352975004043392183433967226384763725000867200058637648861174884312307479220144492466856402672082577729822464873413774417788535936213803824675277885586115770347626983460321001475577283501155638803709521584245529955181855083516389465831440982172292511667750871413229012105424445634342338899218480059495905737902817458597744648549581873532982157445104461554161292003820690972671623658813502392509675749089136960124647265397195506810331790040074705572794851928129196640410605189714153782318915019171274439932063234165607789529749543574952027476298971650749598882558267877080758200044158)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93911516579318256808808051605744195386478858869316,3351078393316219462,3070244840157428127491186432583,168166490329629850858889187626340850252,305895277099960736231201358,2505874764828293120124231490128,430393531643407235837729362,305894244640800547561445972,19797890041790804217986280237177431,17201266186720526109506817352964696,2505892903733876423708277283417,155537363669712743397447774189347936860,372367009952535204732901984,374785747035486605189782114,10385851610443466391306522017340006,461828554846755158048348776,10884075942557275600637191778385415789967579755,691528875508913310793031386910261880494703,2079954478262417324638456093296,2525695107773648283055474547313,3783299521305050719057461844595,37340209683300512242293,2505855422014891020492617423478,2505855422014873001692840204919,2505873560772702162530139642489,3783298310312817347042902776443,730416145005474574574114663943723623212258854901979775,1306833179064279535551787825961109169379970,308308849382854663074552451,3763492480381246611295070231172,232140323776226382017632902,10385792183276066169276841876658825,379621450331966117467986570,206048595416975807374064143963965332110,305892916078840100493892241,696978715322243524299593896481140519770772,165508034357877941549763662685065452181,468285033373239776586210792628156408994458,37272306354354142867972021413906551431710042626716,631635859755516942799583328910709858900637,1197934844983480790348695737090046016690849,155536227854774942888634960038787553959,232137667138887787992849064,2047307549526969251736977843374402010094249,91354602577423562093234733380797353001454745426636,34481364113432920647118142201961308,290175847027696876595223440,33832128924828120053757395245603800,11463960622687096894043243856397584846585895917,46407717541748093664013650054602413068797908392943,696978713942881184696612296037158119316464,2505873560772702131727439502321,116070898748993955215154163,291385954105731089848114166,227305653569578170133158903,225993748123297664182642430146966756344,696982703330798950301011905231397888138234,3050356800613450073411470662652,3050424501049698372592063323134,25151445730569651220407800007072767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 170800731148537974692498469080372122037969786964521390028961094666289650735503693729216689235701541651204799218963786035469123297789820110523186048671475076758421897138114425035011186027662035686280420968818930831456353576979065149215583380980503100805009578606583501196576281394154720397036180426159201756246065892268984724014530717503130754629239139467146260379416048703729980497309064877945128772402618065546816413981762851418940682235980303887212082317413263938861462467605405684236003332009938911808980135548113490975007812922243655512111481151500902471774937600594464346900561569800581968772105930909280975027312641045753829724224043039896416798730200991629034563201525481256834418505690584583743415280462559046860434081280705267978446785528277065023596420105474954663431414438211982178121121452860630145854446760719430568364624126850653584522872796964499069116762088024774526157725429041135829740192743316454234913151728110657227107473352011243750843251626452070686041801988149585210983500590636624908972571301585206425716548636035519873003093079041357777478989886803797320013783961817588120090751574635758305375343400389887552033469791100801859695707535595904887275114972102110475960972717352903375463749158969159592293179465491912232511996927809077382970454937912130332172844856553697593175881801463367183261746732977213029030976955959242518076294278595508745880587733599320895591313113306268997488778950629841860554084747220898745927297030239700471875753520357125214174716106851825954647126264005524201984342539216297794672004246612916293526855848928219365877327963406852631927903872602471095106056622607244957770019475275114371569650830302250574988872157840312712488952646308485012678928286341738790514389872059335630676398390474235639252278975842738049539276198398977689970606229624570434009515757949958435066402668506348578458866450419616636239038369826695891108805071136318794681167407933211199977052449786433301725738841857066448074973888730952435711994845796851520738894895238956580160769256393884854922408063737158764925766443913474084029201943348324913051676491869638666805951529568590601700068413829212051514955123640902271752546037414501876003370768708365150723804338204522796196152503346310894568710723383476741485904040885537815760960651373461616350653628640735242314307330066062923596202142027433508433649936791005177609167612688896607712707518802584356188708623705819671037755091077018772057491466170901752852600801636612951410885634330574798321436708909058916116273782884768311720612207664172291371258859085762454090297477524857406290991677796773269164134811776503934868593454150906790326713247578265552170270341691271085437367129253255210321861717319980225129144455845506088945067837097308079177214093092201582206181417303102257780096039492514175254735962498406483622967942598310116469701820007133704721590366069142121858490418794086361861419407535180973022033434686829317725952491609731568576306250967899406158283256276472366392522379743745460309009893947217080677858680835245708776746302942494377169902416128865855082237)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080734143383198392956350007671036929,279811905220486822755186775288039218179,2525699947904541684425098730500,3842681952546502449131768650757,10385792160302638583755159471168520,11107083394542581851855959712589582421404425226,3723878398533368230394339826699,305895130102515090966092813,3050387024349290323488914840590,696982703574227486886433140666165929942031,7553024066607875774782172340155905827703748712237121018898,2179031998088632935745080138771,757356004463202537159353589427784190304605898740341792,1045472393785682639938364190805426582854714,24015403004544226639022612706073660,11463960622687096894043243856109149955902708797,304684285605361614125145150,3050406366572054293003138374722,2525699946428766116524559080516,91354602577429544268510369184872008674293646892101,2347411190672353560825658612807,11463628500450274102356966969422024531302980682,2387020430027470696815352224843,461828554846766162560097357,170826163384637491978709303207789993040,17039707665120274088873382851348301961787219025,2337458099824367543776212196434,2505855422015125207673240853587,23285474029140240649479316111662167,3070244840157428127488770415704,3050406367162404153156858846304,4233027589130396953784078759299296020976923550046038136068740934769766,2505894108231648681763192970344,17850679645947489401656219202362475,29856974723800339592247008747101293,3050406367162458202950262365295,29856974723799454220641849069542513,3723878398533872686337485446259,3644650234838854613822638234741,3644650234838854561046080101495,1045417885457652033969117699810419135356024,3109815400085126236027799542905,3109815400085126236027799641210,5149856667399079125492017698274770443680796297177940739135484981353597,61873417071020011230595574631140935968441540543685499438144641,2525695107773648283055474646146,921985761389434504964881816795362681686267783190060164,165508034338052766886329406259382459526,24015403004543193405155307061157002,3783299521305122741461758975116,57163700362944308665308934644844141711,574732235899089189156163456149957581737006199138884868,769333376470402027098078587142035655060031077893840154,11463960622686691226038085269888608291022740764,2545510615163046608733356465439,85080896402679366139698865363563617638,8578353805669553531107049352507981803452116888994315796857113318125650845775209835784912799407568,24989077507762983013914697401540049,48213928701479208725818573625398753175107357191500585377406428,86239034549197737209051734329979252795753684278754,3639987768569258889957928942502789407527024976513090147836187624021475,4129948118122738600091160026596,265991427100954323351084517,13738456961186595902223666496351076026942332391,2466271568626570575566047321576,5163145749147265687152754696900655860967540292978331792106758263217647,162480618401584434315522764958762646361789358111938521181459267222741911651866333178369573445176145609744304662807102108144442879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 225124383787266673448565293351546637126616549098031211940355154510480994141813213552082360445731565781919222061162903882745461823255542936216636788648893301984113421524509022220593688862884649057014594010498177485527278619252912643060810572755185177115182533523222561472727185385651751324259737540104831268202128448320462505003441049605217167226552139374800841794727692825012275500397764810601402840414128716355398199918365026367759662736711545381802340024676952980667546629932122625325566724402851723602941029716668973003397326369062468976042675212553205788380550318678166041539669254477361142278790792758511323343586317230354082197266443865654779030197485128514139402886775402908888089376573782050938309215756999689708563499433129625928214135634410377126538747487206651713335964575827090793983626400337445951804957839888135437766016839552861765128129045892887924655781897420461686430844622481146442169965298028192280455409171445017582064308518485836978351589405835357514910761540161174406605940300556932508778107246212688470126974184456420038916169271473523073908600697626488404529262862863284794621180150703810194808457299899914462673064650498237462634139253446738051706020636054365811005707088889617367888626744581386560816035232057026048246963691309625370635326085418640729732418872113284514782265477956692602939120217277563374482706374110431164052711880518954446867022248486285125617550045772022004360144434246719939302984033547492324751407310590136389155419741393322190975574998370457514645898672332534739806359818397151603952507649298549633724198878129358747686536587254415136329251402855262272338830410561048200703791760996504020297927379340459048050171255250217613250169009891112828298020604056795586458555680289641753519724734651784485709439167235701097503659674122873056956279878669550942440551669541580939451051642952766436314342622839621873955850163974518771540582122193625955144106889022742108046188332056855394991522716612949205347973504573953737477636338785619247170035149107131220309959393822903223030011400187550138049064866770842140554116208164081337372286939969846491634845973908058827588228836492391972291175318980935237009706824756994386030300474409004518008985560848450397725039167042728800721901782862762676269698164004847588352081177363568753687940739728061184137233711777213260443006870073134197172885542950335453591981914206368722148972133602325056537568588257766371727205461617687899397327130581053616346351783780964550210686976922699812729946426756036318494737998718201461397014365489903891711892263845492480425147342229078353859964779456877804843344612248420315430130621156392143729920923373241061446202315019309465329128949145632938171002731077494414146803290737022022468927775534621538279820027571573727617268303030575285202676451789324235473260580900204823895756100152815688352796289966416375484138245868629908400965841562741857624924899133562136565900426083903454492656596919589990642858951892827610089409687207887154495568607022190207641134728230304950899337487673706671431201360958696650554599466153539560819142)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3050356800613450073412544405283,10127110706063404818446802252965941178102389560263658741631,757360023414413585053361130730090726242374123203338164,769333376470402027098078587142035655060099247614762940,1388518229685764849553414995622186750844893,419653884718068546281462411290593420176144965540217349847026802657,3410828213059436383082719220029573067374042913292762595307414021775354,332934944953626404925449190279946700512849941441452440149075220417872669057023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 329988229419901740942933493063811658254274210738704003786176037904848844391324058110095708150309512624458667382942626183128189289595719550244248713466818416350659753827818348634696231525584171417648546178655182350479009015362613120074950173967099407687396085358968391144814192228422126408582066101921663502968909325711962287355145952385257171064819095552225982074812214882807859784200444288413212307745678648285147460334453475851037454924885263927922217522556994153861872224370865970766340372602116917834523122816745478543926093537592665264766029187332633676089380194938122792986559676347302168460921111536638554874512245996400415042728756189210686606772013728185269555943437977009939955292748977565630382406704385630331870538255264443553736288429520015835275657556163117380498318790619945312922838705623359199368658879709871200213880004907453862780424484908114894096863012317320469982958940358375309799314183163554747235068272101885290275681677376034308175807880608843189794205148004144528430035180737081009170376304299987944084647634994435329572584678486003950248813312099341470702804172457658556970354985730956169096208679820893648455126393589908606512422843844983663193123590669850447184154053910629349135830521302937881611089801443483574873260174365843102426312322392268012812675186196657336056019365682907943799478683558722304831020111595887128281947860629273496352284991451340993489146036494231697416528357948450744112119510963213007456689376896325294037362114679333439548592484245364400336559678337750574672699568144728586324106050822720727617780895058634327505386860342805585174495210486340997245483348313952678833760723299422291260119091142906843638103056835749242352228272575460284951005685485315418940939026602966916413833271754008392010796023096715911699734154973870692682470673147014142465066993047257835739552755619630412951247042686538957684365650181457993297480849989315792347792011516646211601236022923788290763772715683821922393710121621927033165815465110055116027543438948549240559784195624245553252949361601696243199274525800215857334232503022716065909628011686153309953069383754812628542736600936848980949709077207557609802476836404805419106534785445669753508648419400010425058684616903108273786274953564781965042439123616511867555572852611417405271506622375918117406118751531056978333364777979135420604596249288982415621651991809822923072723093789304500579015803288130035394094870084942962724108137033206733794675574197485277349989639963446015368581016660548504792048428623316165059392900632174075178339398757205090018744157970851013679029938388676454218642446362613937634235726120495878354192341213915337069089309118725318825083434894689510145634951042476115918110509974896225961742550570431376726918414824389707744287655077508590112825140726596)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723878398533530359980925165643,257529536695491077269889105,3525783811222792113366019252403,1109328481019049873395005071554,10705577402894577955255964119807912333621076165,1236219568611255471001806895837006494341994658791727302,3783299521305104727055732285641,299841940742086534714663115,1045415228786829455761797949068030960083148,1045415228137732917650324074786775141327053,75731663524217719672497119274487340461822808748589907410362574,3892315606715947087957032313039,3852701525458814919160260337872,3971543769230211425550576263377,4011157850487343594347348238546,4040868417629307667988055335123,3922026173857911161597739409620,3971543775429326372593704378581,4011157856686458541390476353750,3852701531657929866203388453079,3892315612915062035000160428248,4050771931744475763144120213721,3931929687973079256753804288218,10225384981258663176892236027413526785121436222618910007515,574732235051562886906487829796541768795130954147635421,516727000577250261119902890124634785101265354055631177897444778206,33102794100192273748222809993126111,18243686611517535381830027159321738590411759840,70157743661808927750450237122321554636438467977441,8564041564191484836883591034997231456145350882,1045417887567339584087673761923824240173283,574730042799074216134132137336792433240805111194853604,1045404594313766638323340970448673308811493,4708200484693109036622666012829540175550220240329478643944,127614975214273275823576868114226684137,15577999904083731588509743625511146,1053660842088895054864968653201357962073222691227377899,1045417888541014099398050326985730058035436,75530796289643645501106762098318963578841927314400257327177968,8564166793420803048093654938728425091928105201,84569822758661237466739299577285599830580693495628966721528050,574723100131062676027248107208826841140151016480710899,1045404594313687399278428258183578378346741,9023908477219271235611990726329083103990123674870132908279,24015492194255641885658020816920824,290170533230531735378206969,3525799527258447132141183705338,70156806839923882990356292790821387282036249731323,8564041554221706822344680990775962739557998845,24015492194255642137883793501069566,3109849250008075445639590813951,70156806839928535450719665116794403735863690404096,8564145010695967387958122796378375657061818625,3723877189608089100496201883906,8564177685115730676440048972730814321442103556,11463960651930518449503466093689819117779198213,372361697218184384223158534,232140618005263095088980231,1045404593177575325638851687371030113952009,302264220284781517737894154,696982703330749432706229756585634296471820,2588365530142931756833227652394618132246810598135183369352952510816529,2218658173474928583975114907922,29856974723800044624553992800018707,85080734143412214383964900943617302805,308310915688428876219195757,31436620943808122167663,302264663042668083249226096,769331549593355363469430832535994759742419445415715188,28558900509164714169720502517014904,28558900509164714169729298610037114,6302385006356239913365812748160630893181175880555143930343,10385831793732464285971018409091560,696973397598874853084086703286658026480107,29856974723800044570495393638949356,1045403263949579538305127108305914465231342,85080734054256347578266549797810119155,11463868065882888730776023231995518793075171828,1901687487893935094991488360949,93181256529500319138306687326332702586907068998143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19450843397161114683032264151640900255492588284288124547175027098746219033278827055555641927571469728310550966760078868987228939923899268166530888953884263551690797145612067728186760097505626432452842254808879152036994182726458664662077199825355160223218063600015319532175860100046517958531137176354324253906543658958454648446183138634893979031156464953022643370193663095720187386623951320758832690947136293621715853472426125844387630951408110302147205996723472837780062991103071776942673805144683191639836379222566917280073330604759200166621464817975018630484410688239857396292355159090395899616368767487656666827592956674140083216726725654318168433085082461484067861739788697636776564110174348833943104486230962711938772792409642372230689173950933546819911119485660624339635495272729841723128379655078514058260403245928890330967512141093228659357823906867794512036266407190091645724029496181523340400940704975375831593620389427716122668324699798648882963374712579619106750655952266863067229678978000540515285190289349546199561180558135675436685161373724810969846771307468192673668920920670342117221080605381840613734206962615503666318539466150031053386496149544025008623479420629808371237689649771018140827650966168550643801872424493624897236360128722410199962909212905071289301793121301006371887840158109447215120486549800647974845476201571880175263062154378188023864678280732755906935725663640007645747312058867800388996800920617588136488986526419576758670209271403826689676371852097829565556519183356101701564682052668254876227463423962478755605036797148176348732926289631957743042097690951964130358393664655037058960926836732261297008786434754705700871039830794500555957184911488212682223808768344396324533990837495423961359737869492016714958960803571991057986937046953901462822477383065491959341539979729646163870381203565992723348711670260869753099352556060270318581312727592799167632476622851432038634874898492380174319160149903906566721105248096194611590601792940101977079002799118897701260908046972173967550621712927781268456708435022918260807968555381851709585370880148052844881310023729820127617990436238665177530407933107362859384094275341248134790159595983424069677182246391599486428753974357403671673343669425042087884048556769367145091217528171573713407352554402551470682104689575345065191723661441876632767121180434863904752945958796521734354957006823923727083600780151550840006719330279700818231749347941317548194356702850013913631942290642149658497412430528272475916344486240175179382667104607075686562443859519259501489925502841936858396761701812184837679265784794362614873941966450164028025796268949484686398765321414939946114015165771997136088812480288575785858174660719655477436417438643083095714767360547716590192976801397187389366400387435897568497870930315504866073575965785189120341490288850725287950376046901939035853089460701807183204964878601453540345472541393651606560655263058562074642351140372283044922055274304782189898104467975378386164349802859384607532684619196555656287911016034754024706303382231050846798166053158686855785161760199441254891728104087297029257501796290076677816309537520987293112015652081)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856945013239101721368796059968017,475120244689819433395429919,299841940706057737695699489,10304662541230549940045854631141923,10385831793732464303987615941829243,3525793483219698919139366249085,259945322245334287285592703,30992789678531565876379096182628992,4107678717906166404,2337507670653596726175056700039,3783299521305122723869572932234,8564145012689565923378682229689880355033719435,3763492480381156550302202995340,276872350007501119050228384,373576821215871976015078052,37635303532075701674663,2248670961509706490331322045985120718824154,232140619068237953353163501,152370109874884235514584720543080860936445150569198,11463960631327484514837270063680809683433857832,11463960655253588438965755775949336768480060201,11463960647278220464256260538526494406797992746,11463960651265904451611008157237915587639026475,36749967916137334842156,11463960639967466487439223237555555575256097581,305890997725591199973974830,305891439870876066513068847,372358007833314454061359920,301054999191141112865399601,461828407164722774384026418,285334092911086967051559731,305890554174958949322236724,454574852247034997724980021,4129914264658536945875050865462,264782501767774642820326199,1267801733813949064304158614328,1267796893239991584389442708281,2931567749430542673512624137018,127621060551250010623204389155197952827,3723877190198438989235613901628,10142205125085246017967721440158525,10385851615280202633383372511421246,7302192384999163925776390898787135,1312285674331507567761261333015375049139008,10304662541229516724192953669788481,10142413177598518121249085675250498,1045415228786829446086997191256831389115203,71786750255154611560057517348058440516,112909565666949860211867675157979405747067608572743,150905709058991146362525255839478331828855159169864,2466261898843615327814699459402,10304583244158525925768669290603340,10304702135972683325216325318255438,1045415228137653678605411398568069415871312,9318494850471150056878080698680406680781507210191132828499,232140619068306123074085718,232140616978426985811583833,232140619068112607148024666,297428516934256595875504988,232140322929415510848021344,1045407253337586435593536018645648157123454,3525783811222792113367361430399,29856974723800044444341829394277292,308312391463996776758846428,1267801731894731082500184089567,270827720116710870238634976,170821376131722082388564154183654188002,149555918778703749344625641970375336936,18986355939303434069415758684759018,11463628500450274102376314949299685638081389548,25070296340731054747410672606913518,2228558066716532808518548136944,304684728327155587584369649,6302379014564144040659823801416925749440690199113980224510,29937955798521929649450618192438271]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4430949539007466605664665955413471672316592928489901699542771878029429518034249712093730994181508976487607395670916396650752358102309200199353278223883180184876866285503202177725354649651463292017963015135923076458796560703427848736919550160673310529446478963901643356022739902182451723014056591444436988650441545036029942365800130550459735996697618733373344266001041956694417051131078913838078442094604216307308914911181487786149427623422174033308778797255295112064618168803832876175188371437807031114488767680029860546573713164272446514576940532474204596706941102270971637460466191608013400338588641464674346829106671957481645538575381012950707230977033042558073659418079852935765816445041279871446509489262836527102688366024037299705285147723675364426292003738359133205391246974492129771388452865437119662613195631426056748000511739342357825823984160328426698333446415881402275880741933596078351844025170585403092331697501436153088505282999540434958014876277876924939434435957953486494846386112867980344854647862546861286450841098906484921469253582552430515838267634693712432759167323971183914544182882914007051395716360539717823823227609459208692892546496644409071242085029010811454833779422016111993098137583883340645654114225844898252160090709855666950633804963198955752195207371177822168353486882084114165429674652610746172048955330988477782809265104527459373699601434974680888559335481914707638438246925235809448251395349962529179909431264356258356359263688234093308238133142413350229775524470956629766253979666352503064927366903059780331637844279891705497759137613066127650692798369623521277316760162310465215494594857202148306286488052421558821556633234481922942048359655554670433219596107949806680125612310867216166634136222395606035054163097111081048997129929110586569868580911013293072707839138975826833272228225660869923433875936250916275872604936222927240219957856675257633171896015970668757503920538456076439977794718396246888638481255145298166665681971447908734121879495254523286795725916736302443744169057262579907228123648750459960577963715888577548498748037507407033486110765177886982701356211933812512801207011224118743796255360124323880493296475171196849066111115702366307596060232016083704361234050628957650156076354480474337100465727623730593003087847813867784055313258385699539154901737470571357457788623824803361368189100272013699723370880183665237002283899538867980034349027451050284340362626450932484857860703750513391406428119298747958017044918477611684019336949513113954309880744664027447850154629044857403307087572767164215447232704539143593388626568878467459288176083844471045171408675253550980544181297693740503001192738040816107087962984664732042680536789463917535478158160913388818911950954327038595170677034380267080705393289975448118954574540646876723317630700678180698726157499993709453227678019642634387147184171026513089250376048810980595877066936150944485548524149119302769168940103964531391837465582464144330121224972604181195707069632472051571102422532927969354764099802654084729998642946537403990557102908732416991048528781704212243056536267958485912561192095945156209997809051985398964315354097581437328875855864)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2268179400643084937144444822551,249914985616125770868377612486201549949,299841940742341623291880577,22717259503954093552173531802117252,1399368713433871350387733758459417906685061,706470171562447216413640861789610167044150202883646607,3723878398533872721526152504465,286547594045691218167342226,3525793483662492838916586087574,379621155166037741365798041,8563976214690183759764965606263517004880290973,1238062155109366094078000538782,290170532059437488628081823,305886274782577209818129568,73923858245385385619517095773011655944573661146160788500849831,85080896402679372190807408674972673196,2545510602617765359977329206446,19797711749407827282334395014325425,232140321830530604162524338,3783299521305122776650426033332,24339961177118580614634365438305461,299849024472097771527087286,290175256731939309749281975,10385831793726266125914656277144760,2525627403647438611418224436409,17850372625933577273983861078009018,85080409535713575534448358878604600511,307100218206544119268910272,20527700220890789387410363130062036,302263925118853128750179541,307100218206544118195168471,25475964284228668315058909844972760,628645820816498926459479030371256463540010294772997507065041396963,76738991254134389039796247067680256345210323833075318873892072,200059199197423565285722829818145580278,301058836564314606005331228,605584246746155173723923055053374672892400703881727164803394512166,20284846164661272895010272437675310,93912185601674212727502297677292518952513188439456,76334265302792212542174341679204998537951169661065917767034274,296214868225642584234436007,206699983976418677448669186385327203752,618748283204760743944977408462853621325039173721366730402313741739,508588663562772320519408429665958912058140432314992868956761470413161522447877467048713909622217484280560192084714934,463020022301749702118947120727170626930573740835687333181229125701473510652117080554073266226611839537109185737303551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 190155737012860278633294645287671489201753627105223359677725825184413696444188716680121294396206785507104432236454133236085788062720391559890326337528875592787653714139423630778728492639983321364456184938233491272980421601454623988111612589249491108182032223962637707638801826802008703910133615042877858995321571698191343868534651738550162690879403981056684108669630544924639583921094051003542681471319922635729583472921023268395694979866944137837681472553902399620370196564525475477006722306812739403576107711756283589030416209984072012552573387200371546860624037372472034249711003808884434294466025987358047976096206649541815077627246661618681972392176505214039191841970189786305854689395788916236796326554752346931965504792729034944870657541477545702026373626939114055437322325169889576246381353819358876795866037202161900159195811588353747462380014450187407815136586286173179888825376730557701271933482347908205078457380400129296689284437349296425988870326812280724725150495529123348612754594434082469945014724895643891839123212216598152712245886185540402039090565807487244252229196262441962636438427004899649945867568243065961648308988118555056470198624628926426797115535729334020085696571494658000641557607256814461923792536296109054081214114435052312348657862749428645892366039031204319924515797430070086780198987913294627599795096282643958568780040130076159196509300705570401074136533798912598997339016282991394125608014863236116513734399746530647084142516672524054057335098796474299730724212448180980579154302228170332718447806060017798259069520454168870596299522659330882435963846343162711199117772328672581042666394770046592836456888698685349289038057780783631770485323140939539599336134451041545523947497573318700350473056922010590360883893040578010100090469409060781617217103961126784229696710662704299205789711999452043900553726316067180938482780002184886703282440514228862444143592764565267871956970485983314091373921686933220824967769831592324370613607599912777133574174146689814702210770081178399972107329931739277138728497278778649320736536097702372675766791150026989035256640281179038793791136428081486074077537856464205224063786792415332874994387283167801952831650137221139079215896318909207555758480987446107982083891550041523000345207628606317306591700079668296853741106774968139028741619529804219535560914406849413156186783375176736057669947595736551786878191603792516670978553812567760448312392226934846625509544502045617827511666861067709372300524852793255424435580961634398010938389248556917423615211460201796287828233363678646019222352871087493050534674980990375037885662147096311475397632204120015116645117872727701363852843264942779022473302635447423632779653241454428007979173764655926316595755776070671121266918975292312706696242960668967029798394802117540778914889622520068387508520191763351035184851057804435688341188703702912040090505561797542232484454086849734003354280453869775729304152277041919526834974280191053421372006032955329943477812240330299441415253)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11463628500450274102359389692604983910725887616,10385831787681637027841510403778177,3723878398533872699523302991498,3763492480676610742041685403281,10385851610442729025953329240057491,302259497341767516307957396,30586903716127367748288533996119705,276877220794718876200478363,304677644092602646525290140,1350402616338675437877422097699664854394528,3525789855851890149130914539170,29856974723799454148540266781779620,2317687330807709024126859486887,3723877190198438969443599296169,295009337021345648611600042,3109856503562993133414639052461,85080896402675740247755807804422825647,30830530399284500837753650449655472,483583610546481434209101489,287759176754980183470483123,155536227854774942888725032031334966964,2416734624242149623488997402296,1312278360575436988709627402434013044942524,2505855422015377411451396957892,1852169884256448512369053181638,33832327020622881016240913838122695,25070019017977687357384608017163988,2416735833167969238120587765462,379621450331966111025309402,18422353867429172723648597384252500375158007515,1257893376615039338133457250014,3050435389646198234879079261919,11463960647278220464256260538238059516114806496,11463960622687096894043243856109149955902711521,1399368713433871350385667686889850886465250,232141652212086035491202787,3050435389646270299072333752036,3723878398533530386368936191717,11463960651930518449503466093401384227096012518,3050406370851734953498916988647,3050406367162404157555710797544,3109852876785516261938224768746,372367009952535209028396780,23204334450932379989894637319300845,85080896432366957934715197171088926448,516750302821754167742017884749988295184423467848393727618113644277,286549217377184074394117878,19148496369050663838468216095909623,19148496369051549390322921769412344,19148496369051549390270145211279097,19067366733056565541563028217407226,15578752650219602876309153001121531,33650104151658129172220,290170534095326230542198525,30107680711777067640574,291386101679608872731813631,232139881108455788981397248,291379459914956231404824321,291386101247263308504246018,291386101787695263788705539,286550103253245176680163076,11463960631327484514837270063392374792750671621,305886569966464981196482310,247858130048466844135073543,232136929016888057851684616,232141356848038860350170889,284125904961230863244601098,11463960655253588438965755775660901877796873995,232136929088963244075656972,11463960651265904451611008156949480696955840269,276872349863381510915499790,232141651671449569433364239,232141651671581512439310097,475136182460442759760324375,470300479181984243061499672,484807589017359793157973785,489643292295818309856798490,494478995574276826555623195,479971885738901276459149084,37192960029468032149277,291386101481450489127511838,70157743536567735218077127660710665136124384061215,166172810664572085596799311810810750752,2227012525820011643289798237221891917784865,2357321966164867800048237684516,156202870093627765991588760343109052197,152213238994951065304191844542431242024,127613189896698616600727254276609058601,160191121988451415857702555994817963818,160188606969660561279592498860156921643,232140322929415510847563564,19148496367842475762526740853172013,1361289658724949391381285926485934153803568,127614487970904789302870812965138999089,127621060521527359979365187686384412466,2347411190672353521218811733811,276872349863344127520155444,156867484368849016611632218903063963445,127613190104685844188664064776080107318,706470171562447216413640861789610166972085984663349047,18986355939303433889258554485253945,127612703118845158484512586463124268860,232135009168210983774365501,167502525477800362327216087286110660415,3723878398533818651929459992393,15577900838654786720336648629004106,127614488228432588200027145251523274571,127614163531601055678312773031934699340,9318147621066057212337441963426182932530959131411150120781,493270070439323704448001870,473927257325489637652703055,479971886423562783526233936,470300479866645750128584529,489643292980479816923883346,493270070511390095652693845,478762960676014545556219734,484807589774087691429750615,489643293052546208128575320,475136183217170658032101210,2270491568369928514640777886967934911653724,7699832328815017061232072322051615381251346641842757314398,4040868420433627166531104286559,1045415230003843352996321075293932646803297,15577940457572337426774320805455714,8564145010695967259195429321555256017969882980,127612865457386421971531758788262635365,127615705291866770207005682755231721319,127614488228418078286394785477276641128,70157654355363682295764274439755401808807349856106,15700770051611886245980391699095934060528150380,15577940472081513693895267054528365,1682483638330546918688232574334658287544175,10323464692219389262976994750356630288521371132657310148464,138856393850909919394226067703757242647039327741810,16949611782730574608389738698751146636236433271,8564041556880811969901554489672825284503676793,76936867075372721063310494302725033974457368742972437358487419,127614163670250338012240014369685284732,127614163452362010765636554326209243005,127615705321573701272928588130626447231,127614975214273275823504801724095735680,1101551327785631799988703366711909412511790706126759810,127613190015554162245758587489891788675,13782905963209673726835232351359956897903191941,9023908477219271268307016120156268371528145321592916060038,114736442708156339671885584737364972617303595296648,137394892213579680765580949833655298956503653590922,574732601274471323885123275316276327865635216873727883,6866154746179625358544895139732939620081627204342476482445,127612865378147377058819493693332170638,1045430516774881512909764895010849514727311,24015492190628864552934718363150224,1045431847301258560274713978189008977504145,127614163769315770942289491918337091474,127614488287874265662590552745855297427,424361298721289841489749910,208713946784002256839533280177427556248,5709649632595774930515625438992475011876169627,3922026174891271129682211678109,2226935420860184514475855400867840923936672,3109834742898240070094595467170,75109576449606548619027552336482543527,10385851581423638838244436716857260,245252951073917751644234977377365829554,435601310799021040066259318857072300435381,84410846095022440836413639379034679224,10304048454061554695528710082242492,1257893368645937798705734526910,127614975194466234899862878536487806912,5675491706677417454792919959049305506742273425235940012665237379262402,127616030018410073040741263484437669830,1399368713433871350385667687085569324918727,1399368713433871350385667687085569324918728,3050356800613450082207563687882,295012731564574978445977547,2179012655275465051884344223692,33832178442429691468968392284317646,127614488089768795952467535344506644432,93912587281875808247022339028467927015811072567288,1110809266771762682453641791405649229654010,4576211425201858557,1399368713433871350385667687085569324918782,232140616978440181561403391]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 458573653365233968850449030403564531501086471458064039984962739912594062874606919193563762319191025356570253605074546985640329373338163675805602124660378591339247926953655755824712553212440100950612750600502204115918345602266910259182279421149784117048051945444609861205934059402901948196735146944460354024210640896597844015970670228960499567249268763374508944734010773810168852884667137167705597123242943115848751539085442140645123430921163917876309786657435523074251764278830365651162107414410840397033035351726376793188208670543063754138596900324570361387959849501712439841410446946344131642303454787443332660359408397821102764002233579418620774849423508516946298060118387947461306720282258953252239575594471210985533582037951785036449609585550765892053363473093376303221833297897613123323543452881826529367297458740832169690453500538922225113765867410476959758691181643198290481088851325525573307701555710332508232712979024926743396682260326411119224206430863299259057193372966560904674264884264573391730440338278304492958486671261241180203957276577288383607540369401020339566612753298950272149977577210774551345419953614230488757098985201673917490513280882834527272117386557269792790559353952673520143617251755206471486602890962034682441088741551728983778962757589005687451162268285333853121906689888925697737868769655646362219189654818352183131911497461076250134753028869963104523797558876076200422981905287276520382430764238763794563349877444905446140287983854613794281399102065555285730522577441305134562035319465311848276950380888054504786053482434790415984832432357770109948656166892134263873124467377484359984291482395526967558137578215963587326851142249828287692225963950786968491569257653653258583402712908437820263191859943736143882828011283588672836588486795162965944635780162352752887650188333287394805237684908259029526501892935570485879437114020395489302217817939842671205661969413523755997204456836525637211131462680430088740491142298271276855080135571914488232664528820595244645424430703838355434073834610566118277814224760534859166116281416365969584865608350004310604527733057737755465410135087480360698225259523044352805304107167202513104186126174396477329121508757302817716688162529073196680490179480512135559153020990987448177601167285446939384866417156344789240956601186017392418201936969885431392622064667911453727381343144612586461980278173972413977424854333499326339503991208624715808566198731432068859241893602621334980564963134990312102283567048033803452729025920731516417381188161823061179323096867796085584303781738608897644901781388614648396157904995601322711911533553637380621048145631475027010771594775769293315571091471866090595384327136007743280838307491809467655488631484775541572000765770298466537191602798556725602136512856479727554910479320229663247749447458985947260012639763047756361235703213636199899643857389161340783921090082647625714787556025749042915267900606918057604435832231797363962808989862815252219118736663629724620859925889913307835727883588528212250517766903868850232622494218972159502006885406552757733374651937817214819085576997852851495350987934490495666959606955750852894906646608434741469688988023179443063485552546075904925865691380223811089304915559090088274766825336264129903321287472327018638931925307913224591568518970713139834661201633963562235463168356356475189120924589621224322602361056478259724680975638915179592516445397486696614569730897419259781786432223584638287329567816086790891448385881656525978971027356826099390346590072645877336307637130981399754656760598263844021577625278894152995596589750736772203204590080381043810743764946144)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [62072690168975332872656571565715647538231651068193116152866832,160188606969660561279592536243552266329,11463938877182105498904094119686221963069794394,3783299521305050683868794792027,297431321127621364546644061,3070215825937757376390993586271,85080896155029703065822422508480440417,304677643065920479614216290,33945864616762796943462,232141209364057108151969895,299841939787431176589813864,270827720116697672877877353,36750202129710532733034,1399368713433871350385667687085569324918891,1399368713433871350385667687085569324918892,1399368713433871350385667687085569324918893,276876482852898336198142062,276876482906941517497280623,280504588657459513487665264,24421288964529243737228144368986226,10304672444756324963756817030621299,10304058361208646437395001294563444,164842852383184686497463024529152026741,16771837428415488374704705790241118760609818742,134466714812128183962165196836142137677095854680183,70157788241512612778945712318881369633724371544184,9391707406661709114173644324053204933301360998495459780729,1260188560972755987760609849129765218289832217084209278,127614488258160074104350876657548142719,11463628500450274102356965346919288541157828739,769322778442365827052025987992155062283365002083870854,301056917940763960295827592,3050430545678850488929169844362,605584246746197078994593355944921733836165854824985728014264445077,686227027995985861230906485458406443006021920345144309292785772696,70157788263299323919131843512538566310413762603163,9024180877741112590006032126649421681012641480494059661475,3070244839714706269717056497829,70157119110237053103071213590364512819698251835579,2080014540567569833150925644613477519567036,10214786773320811051745482392539025448063346878,14929656102436279525083733486217409,70157654437044741663171917041063718784137902205124,139216595133461594868590993460864857041003139279068,70157788274191019820771417652012975373599321860318,85080409535702688561225941883231545569,1137469192024665181070248807956646538832481241003370724,127615056284466384419475021818585295078,277154422952948685914143639314405402855,127614163670274521694351237299176614121,13203641920893782702312004390577990345501223150,3783299521305122719464814520560,288965445684920476516755697,305895129976396709213677810,14050111999966381715236237859570050078838499576,1045415230003853275860186504062730112215289,2109681964609462905016877590778,33945864616762796943613,249914985616125778837641376060657117438,850126277130914881896612023194734628237969880559200513,2931578636551375060898769283330,430394269459054414750066947,1143455502731183454441371067261949032744701708780644615,127613189896675646419822737164685420809,443704111150462401217964298,24339961197672090489566136931363088,1045409245475748744566967040763368302586129,3464669120166117503084816233867266180895552297991131444010254389258531,301056327482821820817910052,127614975214273274052437209065865849145,93912810321994900777663846878431439215452463868303,23192937139232302581421870221266741672743818442380590434796856373565194645807033002393,252573928583581989430317104130395318685,34536232493511633545630,127614488347291760180390021113544223136,155537931874313857934626922993794689441,291386101481450489127512483,1143455502731183454441776784789545631528675838464567717,305892768649011490688346535,305893211515041631793326504,2317690958323325861345359833513,93912765736867304158078461340185397340742701197741,748378000485050638811734455170164453345864716438743479,1355847134777426868172242540457853871729085,137389718092239824256752341533741352964351465269694,2971186667128732985179490134464,2268163682245922360590442965441,11463960639967466487439223237267120684572912067,3109815400085126236027799710148,301056475002731210129549766,1125496570611650429681560773026423375539460013047949768,19798018800855435240626029580003786,2466271571725911845522662107596,3070233958939589835101693487566,692809046225270685399526362188635926155620299865226825519945001425,769311085983241383497958361972606602913248375613991382,85080896402675740247773828800002206169,301056917940763960295827931,3783299521304600310704133351900,1045430516531611470137142120123205565819358,304677643984516255468399071,270832296386564773354940896,307103760558005563345086945,88066000864200967174638622512568631867370104072688,291386101679666081696852466,302259497341767511475595763,282921849910760229281212917,939920938665287537254323738102280720929023018298419702,20203558040904465940321656234846711,10385831804611468424867379661810171,372367600176287973696121340,19148892559436278196900187464542719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 296913850508455942590714519200475909932462627463641628285177775902197826447892735117413480003534869923788480105887571048124818871796015700704136394601083572336616160889448416378708609946911157679951189688913568391166954213532792373963016046215677809628174779192829278712817404197680110079691669970078794649272573441141843817797700055526086204090020488595525137766014622250192783098807291693776438948417083096814159304725677867786534642275455418491719101259747785773212712723053885036026923921001467283865779995423301916018025307903687238797404385471689756609569695092639825949122589246325524835563973187565493792159593569411574567860802694019431142920109776953731692119304518254592773664589592526279955332049527240611251812826865029847687176288774444295823730698784412634860878447229691433918939900839499574124672220616114797086687326514962810498289270362615741036952959574377183578979430495206716233824556440576784533229110202392357331595116975548717864759575438578241038854439775621230423134415791327693645319423915535817214468460318384739499301231083550890967737097572489027955471813218893270139441119119155943700937554964652441447163670775068082151064946566710266217843146227893476525699304889117244463208427240366925713748967717084857626863576551058470203184546917936565560489942235337850841953091460748132784175469072879985422592549523273900114449798423402707119058332282895800182956074725012889142437986005668340480037936620283995166448361567124421832695225259272123645661206057449777876483887200366265911483394137364979234409304344021004951313328127388163508727615639488181918302020836212246709804142899928957185301247764451427253804458942900827083024622346060164836503410577909756177849182601792568679531932763338274750224204439826869452517625322358397058820136258900357289230091901877430361385021736739511723023321749819578813535911678777699296543830857386438217589081555009265421413580254879412612038262030678784097780573412716584728920453050102359160147330119678430201093272677453347123219209816578560553488508500114569065160795109323725656210236519876144711344454866941180216077097938583985727496207953306763742003766832003183385714107477647124997424730165862482423958748160860597548170876060703177453129714146797074048709687076371892271777053656512011513871389319775040826688270701568200012099768069801921008798195616463964528749047156177201239589859335465578134989208681738497755225714019162032092105429856515212810666845194824398945989718322192601834930476374208895716139020232359612125266668261718568970751214839024240824990801179622933599601223558238196708011822527649168800343676219336006780676993161020593309744402990768576507769516950373343196007644688302910234723522371939610902220608668651516493031162459396045332879321094338082055227241937803073693168998461949651876874019182082823076486824125705085115867553110314140472681089543213021952024552304834341846057738752797035107299833319179236543702356245188311394913659825821007247756102787515774045144889188515783209945900365215490319121010200095487768816521242430748377701704637580647151842062501855660783996002827244738053316295995037375641522892272818410974924434325476502979167935927384094662055126663478968160233812700939988662350055426330974335920774359966394487010397953888923190182)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [257529536695482281176869377,83680068486708915656349403709605192228790890539530,574732601542172836365763706363120537214392460075379234,168164623981479793140875802640239307303,83565486510939327674204061300671538841248270016579182316169775,232137667174925385668241969,310722272109935036528077380,166169078245586253963263124205972367941,162184477570773288781391506868415769164,310731275904626793197349453,11463938844615208285976421252658539183723555406,30830530399284500495442688662481487,46493628061101403789663600304531910713891565054011348597652406930934377056,51627593042941652284336331991363557888496301419015142856501863,2270491568369928554535625028106082283465333,510158040362616814720324772015795615187905645526057723318231673463,3070162632316232565382242413176,93912810349254044712539206375691962960186526968441,25475914766627096899858909533481594,680643163324260101222610276660983555009149,153831611512215141921362854785442467765823147158154,3763492480381408793662777600652,1140462346842608420701363987633647313319618223163615885,2085377960764937990516702100525053004622478,15577900838656557824017485021883023,282921259470834682499705488,83085512698250257613679501540418431634,10304702158945668765415752420272788,10142353740759858429859604718561943,64474698045615839901303112747602193049,10304702155311216668300309454006940,139581970548240167778537205173176538089241284913821,3070196483124643542324197960350,310731571484877536777743007,20203597646520142669617151785052851,1065633462654432490707355714678438637768708313875819188,152212184260121985325588204946034404029,19797969284462789176591503024597694,153836785633552338595481368313203176173589721557696,1693372674072016880606894552763656025025217,8564183137609780959860970608509609967591664322,257529536695491077269891779,1045432511915256464826778638727484030102212,310731423892980938812467909,310731423965038532850395846,310731423965091309408529095,310731128745075759459642056,232139880982352813545138889,286549217142820971910408906,232139881108383221213965003,301056917940715560309369548,308311357635548745169906381,281713809678976314161244878,11463960622686691226038082907894718919515351759,310731571556935130815670992,310731571052531972550175441,305893211514984435713845970,310731276336972357424917203,310730685608816434491697876,2347397888649973640971475397333,2327604146206774641489642269398,156864482255283591526852558208940518103,307100218206544116047686360,9099793072194809211570554973033578931043707609,275663423106890615898811098,19148862845247819802993957906950875,1361285670310458566373899392167567995316956,310731275904626793197349597,1225144142219457289051473322924631092374239,93912587015087786278718842895727356221568834513632,19960188945996359045709075285289697,136261448320602887649570755840344206050,286547593829342485469866723,19797919763232816989060345003780836,286549217611371267902941925,86238945395231562683280108851854812062137321958118,167502525398566148541980957292096826087,165508683375174589669098846564892289768,20447016261444573349332259477826281,285340734711847585269066474,232135010050949497161689835,162184396351992309980552058704588974833,769333010381129282586754467275050951423820672709995258,93912854798261386812004775395346128948697471691517,24340129601038615233457583826250504,2003710194002016743724296324674700803746571,305894244352561382026783501,1045467072086535781833795054222218638961423,93912854798261387136543142141391739258585639856918,93912854820060726754193592944654265221917321767795,93912854956173673522568978330004108194624606350238,763345603771553828471071743493602606262606756019448737,93912854879950423332278762514208196129908526984172,1904773560864841413923424382775713304559412536775565659890583526049517137521060859,2282721654344032522391915868871797406277332337033853258383658845682963462028176383]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 177144758465663471820820767085703370935304665315249829871184587337173588109629827723192281945419373579640856468266340296930796234098598524813123460223166275118985628434335712466150888031457173952484088339493714207653988124238077292741118641713560460896027088704071510199401000584461613655833538311022200938851631041852835212272312914167681483505100880801075204548702672679783493315182390964879240759818117356241368750366761224875683859172462231389316050150079332488955245352823173782366040593399217178027657940197882325181923484378018156150267176107392300648174199738653773455236128011338219929668861416436231361713528723450549654272997797710876502268905206414620851731219566210688841917245993950691002423254698866710591648391715957559961687569415981634966040196295381618795298913681824097002916030026681405941369585879313785108294478768426097135828928774377588114765875728042491604654058662578901518115478479026288176282348517772873731302959079164995980858772305350888483532775495989182554241836041376440750031100954680293559755622487659318186514780681245181257838350426770971814127586369453219607795421828880732376665132776304975761054644246590931287109420620366277980953278000806595561731837917381728538505009152636082659285313980186164089485179602195931540006212768259269898289094260304209461728068652142476416779846923979650119552790408094336889520321221949455280154598578048634920680064566853757871575439983324293484063329417766318932368731373300193019577771993371375801171652407654234297062911639718431778839112688639379834048697974002217143126488722487482822291322164447116435509336030256862613199635634377575926964422375377228889632964687318882805709135117375990393681837035998348287567638304597269182747878175216768336364498282993206711128434822133121221716048647693297622178375649095899683342906569871636865094680629840867869448269480817652482612232955858201097193704662039377798157650044051000699434845323616108119481341124593340838148951076892431395119784644079270282838967720926146547560715529921856596851488815178688060860951399172482031624375438718612296565412068410268681965514283782402491001269239173872004837157050717316946123128544082887699109758718582802644867322213358328383558699196413213978660005012509789557000442442931624902316743517334605024699162721821544729015749245699278630127584291432857583123670975932472723998425322448906263646030980151482557598270591055575941671148540249166725589788567159912576126372253123402174039913368307729120331705853583121560382507911322416475977978455761948823455078900039811147911296852536889030749497508053950445509440846117841776444375814214240607845025413244253253292109526400126014108208313347107075084390162225956855739289683141536848097546612790742025238011594753392520013632653143590613190704756319545459292686005480015768618432154394697861600608736706211327031388502440549611236421479843482697254751527824111110116683116123639916575636121024637903542634227333384811154229152960820220254093901966359812025855693447262442131994256869642173863107240156565829613667355297365216718995160208747628250940874005072516918067887512474292739110663360760059630803309523713193600458854579953019783958514714)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399410584927054772469349857402430401326193,1355841817297387687454696068271048083516539,422945496238416916826626945950995508827850014290817972148878224511,42188434617733270715272351538830554621914702694516087369427898972716018817,137389718092242484091987399051076982108824742407298,10884048715314893733949466558861650835054931077,3109858921414632362676747086982,1176419675015573898698140611532091278483875709607029896,1137469192024665187052910277078966180509888436153199753,277154422952952320513886767148967275659,10385851600773387999962795708034191,143573906059424995436522984949904583824,372367600248352166950612113,8564101453886359011463850513378158002138229906,70157654437044741663142202853195800812474088795283,70157788263299321241804253392653026806514727038101,1274152778586316332144435354305531637410966,155538256373070148910610283222343363739,1372170050994901727916611996568653210627228,127614975214222492674164950560854387871,10437794225303926654165788308146149083298147492,2265004514635331778913618497157194069486758,301056327464807408079776940,14006555826428095419675884380261888324557974701,18662085013551253730998051965775022,1260188561508044662557806244402517742809950662587362492,3763492480380958378719895530686,3763492480381246622294750407872,33507808469375222360948313726889155,168166490329621388378151885226412879047,1682441102953463015569633340165081523170506,8564041564191890564323170133815829575280176331,11062215086876722271726987502029446807169412306,310731275904626796955446492,422933242207778015513193865354925855088048513148851395864917486816,1372183345871641912649900960957566456999143,93910044675688645446508308472354011810074725756184,7699832327718712389158024310951550996776004160373027482907,3464767852448400991231421515365248317219038715439273576916609109994850,93912765725949021992820584383061179614727614279067,284125314881602108250828188,93912765421052697756002253669542979806147143577030,3464769497952958312437463670334430872378468985474579009550176194702844,85373291765825322239605232639539587571468578776340753696304639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 86450648522713159874761234789890136333748779934999689677021889946348951913033263298670650044939445553372537021413544273164031323975052421082864122070525481422775058062709845543687739930339353970711821485261531303953545788728287960219298329693646410931550050508089193370385600504835330798770264460053211155915313712623579817991401064926917363264220575256478647066858684262692920109503737802939590148043104761978634087003858947245206372437709991539440966893327268559596458651854148680971471059315373695276351093033943174125109654875443872635666805738274688739184360471910086316450434858578636830469336000540301709854550733890273749604870066812751557390192361727125054906443836226318500243414340769680249949324837778097125313025001079287553226053201827913231745842707584956136503799760742445217214355018908607049073840798740434671236652046326394398811719735341103634921801548803319731646416995048454321491281291217910758354734163646351234620753428889594179078107353013134574898702609901783339420683709694702180722531672595426443658532385760229025299541997549058932352158885377742894227939695217270812256367018119167147700867297385181910287132264509393427880723971463838001437287723833798022231879349674910111207200569845180191462079150963034439923760047730740783717610357381044485213258971931037178104229081422694156902694791128107192205441123556912136530095491282915431752148940581008828203971918857879589653349669563696288188470030597041458219297651006757010557252414575063912771024186985454546395307439930255921212972800549732212873353268314819136534445251673800733222628988399873200908837299530575073162263646783275932944121818485354075739152931280710474016033970607547674180592794471438133996552254460822389468916046553405581861628517604843942752454045758532757966962069991509106855918887570096018280456884318299015358779900725734303775943823746618668376843419354188483806492287499845417673937823351053803353885739931020183641003911153888824396434979508282345969193061866538148694504880693342967933677472592727371917048269387870780615940349121723118280903156954961048366984281735353030498887185950628676676368997237711041405665669211679011002212295829680317130450505293361509673601476395326441029635671410029058598817807441021761214400846841049501376401477086929546269805595785258717358231868470635840123564930243246942513693307843487300184898146703025848816971996969387097835508929024843983656669456401205251160685156477588314371713385977974985861627631937918696864597977637136855735992711694245970988174679946965784562076659970283153997157957198924524940192694069961055437697276324186339648321876818438288788935280752885413957539769164982629373133587460758860667380914686129785060848394510044959314132433890115295934327212633763833528138761387831425444959896495305093013787037726122247791828273096979623056692444850340252392192736194446032619436520950024647814222943134951231688906088680524415900390237231148101637801698293361022194278327528759175942096)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [165508845783007851997804452697260174906,1399368713839539355546319979001086544752566,76536726554250786586099559922649128726527419869321139003371469,93910044675688645446528120357688984386655692828631,46051916294906807707267775929346142952037326592935254298878167360566243301,3083188751499846264787833541410533614052252768885554336844130235580551747542495231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 956326053542361874016920664119257918721314957175381778978465576226512486780402847241968987111313061107203149956553141314616053475224604460396733222646065073618291275861404031008116144836089982214591472720239959412020155845968194893355917836055059140555193772317410626638218613101721905169572977790415441666844663414316996324763617167412413877141037591287246383694644765328484341913788385286568832069531108899847846688993171739121743494842241987066008722281243884017150016480591931146228606317928600759846606945393381305843938171703987292735247011720402001078373499182708915009970272434956437623318953774747075457639370797931454966008605260096952809671360511215801709693856499446939183532141038734577961659487122876477290598660541752119792431159735243050976665724996234043526915039449926801449519602052773486516716123111739170130830395554071451094590839028217235789951963278937814375140265315926523121422693262717358902094729182011713450298782493330180522933789251485523662391399733907126879107526830609107453413044872959854316029638527894209845826289386859666397075441983215598953920135930993597060479190074654714024080529062422245505214557417375257627527623323278289196120422737532530965137055619043919127377249997559394480388725917733162711823824227855235146104239147814253557082105118295053551349419202812619718230477714232374347889098447834439546221249056573473635068856934243545986795374560946196895433436017970444526641308040854067253239589646967694764784689298437728351524012885373168845186330312746158131020580494233182542143080680086109749884303725734559724714184935258767342070809892528490317996564821541767156305056815312186383072143913496995030410048732471814099409224697438259311795062734136904484762512316560662680586479375762744485801689176515062562499747802721447230454908248486161109948281227890343378133993217276923752421696842423471827503537503271524685493574725415932393329910416590910033508710597731172478006308579595335965048321999667596926202254832737888117595044397715811887028488846939173570868208006780485414399975312080653389954623469386263450184903304166180722091127107175525445822465562673431104852136702861307190090568270668037969585907760626064866940138787927309104312044527602205666502649127141678755048871448755105911142914176791857677339538257360980981991620157956840546155223568516250171718169714520116898265274939918083513525453578486057782038378295868731271029966880952781858579088221440566933562755385190384892974082087399486347071412594799445098952345041575042997621045275287585726851094559201820891924320210908953780515226606452960036125061090338392157747528250500931656839684201649322695366922108258048357953672929311042748218496456355416814283599336963936863600857845063465150905874195515308918916110320012983886726130517787282888)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11463955178168820491022667789859553126456275330,51627593042941652284336331990714401870023067766011660443365887]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1307629394406124237797173130438823303523428624567522083384543974480430608868458158498158662166779181819152067684852546846233370149665194336187220248627217479822745329353997958597426337701963066176282003549959220130708672159972610100741084643397622703922751625578280635260532014460234198454805552024585226757541597094484665342893359475752443995709704468889145117037335606127009002282751754357866641289238733773958930081029671743473069706276589464031686015462140893494054716388448762801125251211202925791159102201525162831051218874796308322241110384281037706882070260715086060991932544367266865405309038558844133941043893135269048537782557548590335037819100764533548223356198579149881790965894538746046410377958495728269322914927758128054162683163061950300794332005783698074113980800794662242951990209968845431124315184972979914332870790272587630295904876554611303335889942748163491067738342091502687002217261540945666630659355940668044931996145705161594560384586825404345485830581303185851617591959844262708176236134304654965852485455821361337324111802970268882332406833922029790013700696875350925030746952963719466595094684254401686624818281297619315334662544183312929671306140673397484187553436769363663340715942183457456492571325150266456558697640228759439046109469855287026772030800208239604470726850629680483840594396624740898215868958741468064288038013980759249000630999690186001019774969226422051042184118569588826864323343478546509142471379174798997125238586345033550350126955222467760543586893689253623293790948322052588807199821165576134286427163325901359851353386210587466618705278717628863329297831561033224504182434406125162510875233900995571542359277294693767210346250786335379144401095208205392283915630137822372837907813344155049484286051519605075486622550094108802014164676149869149996454964291440168652591595876928138790246264985301312839239148759197242634204697830864609893249417280189252521630822873887957873377766928327304601915935068374778128467517274812570778996441530732844205343473149798277349171563926629301032045801497023785495688427277770770104090021183641504545318655110790406860341191915572647521875144458231473369956439981559679802795291328795601355041269375220109020074859169194157020968636382441039757574309591411336655261554104389052520143347760151354233180606614339334082244798395742079715358277308685542736253988032216318381456813493580996549442522122346817504252179406097255976191197786767200102090385085599398483664582036554405532817417607548176904283925662322695374932324848396625233600663761902627482952874887548939269893151036101579192460560750452819650769200776661272186249842397232362203120399833305277040059309279159264981213570237107875553795985486510804487636182644687861985042214263920605897189076270383979513194967316104393156)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [898054769051056743229172295232649317137962992457888333,1399368713433871350385370863643415155094106,170821376151595623826339216747440058973,11463628500450274102356971103060143231982678623,93911472146631840817896385905432644965790494536288,3050435381234500951667375223396,29856974723800044444341828588974693,82964478731286747688267406955240102983616924772956601498317418,11463628500450274102361807544064238513871434351,11463797306427214770652121526517536637744099952,33798380764743577285233,93910044675688645446508279467432184652252587537010,1257818414654825876939076645493,127616029998622375224766523021055537783,2270491568369948395426176651499685711360633,15578742739443815034053726894961276,33832327020623619678736363153404544,85080734143377150074437397927974023809,70157743661808928074830139078053885679784177218178,10214852110193959420770552565813597101838709379,164842446418027965574543792677028409988,139581970542792326107527120149002621581996400259717,2265004514959899850173616639151346055033479,73923858242387114296810888795609381691148763280420860361585288,7223874961667502729,37044521275773773951626,37045295905904797954699,37045007675528646242956,36750364173507558912654,310730980162244267766461071,310729209274813191649505936,232141947360030813906285201,310726848091571756826899090,310730685014196148143927955,310727143239333995910017684,288967954225904323427054230,310731275310006506849579674,20284846157406093997267266570302107,310731128312659809039594140,310731128745005373267161757,6302379015660537991941904945270432953996668980116493480607,11463628500450274102356967412143893298401292960,11463628500450274102356958114822702175636664994,11463628500450274102356958114822702175099663012,11463628500450274102356962099481591270198850213,11463628500450274102356967412702401227262309030,11463628500450274102356967412143893299475034791,11463628500450274102356967412738438820374295208,7013468906088290657231293791718512650203976579501628273321,11463628500450274102356962984925267223691178666,7013468906088290657231293791421404619824630937103559504555,11463628500450274102356967412702392431169286828,11463628500450274102356961509185741324779500205,6302196416374713413613941210608928201504666167891531543214,9367382056858295943669714825758183418110065059660928692911,838177408955708658060167538702717510456281944220545712,9367382056858295943669714825758183416781845443156165046961,9367382056858295943669714825758183418110011016465400246962,927972069553319333354601934871954046148939370048828083,51627593042941652284325423681734989598392447909667495641658036,51627593042941652284325423016715333610341163892343610849145525,51627593042941652284325406399661307331604775014287820672709302,7601947193780791978840899049847123348548250413022571180727,46493628061101403789663599572041503213979579107424617403586680059209495224,51627593042941652284325423681247964140002103548249839667819193,9367382056858295943669714825748262969144364111765450306234,9367382056858295943669714825758183416339177628586690785979,1143479254987584954061244485564974687567251102147850940,422933242207778015513193870796784215027377851191412771763178844862,30923288302741891885210790346030871849893472393482078710360256308528591551,939944690966334090060526521021565836736045956127634112,3464669120166117503084084189567259612574060839277621200153134328754882,51627593042941652284325423016958722538883167917167503035642563,422933242207778015513193870800771006222251980033584089126205338308,6302196416374713413613941535167095941778820930204103488197,3464669120166117503084084189599934696546105062293185032023835942367943,626988863932422443713327583977367501120908054943028084581583860424,9367382056858295943669714825758183418109884915677712921289,51627593042941652284325423681734741970488858194682643334607562,9367382056858295943669714825758183418552786917429957931723,3464669120166117503084084055746422298528124701127265721522098507723468,7601947193780791978840899050074906734513861373588474737357,51627593042941652284325423016958673021286467018872510441894606,7601947193780791978840899049847119721770791569135047062223,3464669120166117503084084189589042997967137898033825083456754031571664,422933242207778015513193854463231008104061993102339826350428566225,7700026908396208865775833259852140603522664912595128201938,82964478731286747688267406960433043575808031705686550057890515,284080851479723692733032837414925671209518353912664806799057923318326999954132,15603482558542191015272718776341504035961183865262517848846221229396842155170899505877,7601947193780791978840899050411626425199484808358619886294,3486193907448908450642180616920,149555999947957450739860026826723570393,15578742745488444150077499603563239,127621141819543753815666354573721088746,628645016048112160351088892381929433478501241224389230916724372206,2638487423531703254092267368682080524204563419285916828016542153936815648528216827,168166652588904262220613347756105282301,15578752663518967681818388612920063,93910892158456021183658364668912371018635773522693,10884048717309465933990282962537072549306970886,62275151411452247890664645020728654759990359505006244101993225,9318147621066146431655780627772111247175246681976392266509,2179031998088578883751311192846,15603482558542191015272718776341504032672448320342153410309116589742734170665910416162,9367382068185379658780543326379759468235576870210792370979,286549217611371255017386789,59461415802149469466523704399975955842308010176325267053392678,71516001443134824033343398254051414268628571619610722800120619,20528116219524925203907815290188589,51627593042941652284325403075293035665037422047159079995749167,20203716508110269891645457758696246,11463628500450274102356967265452648432028398524,51627593042941652284325421686756606533095554856791680979612629,166172648395384477496414449682760479703,11463808176186310645606451316322898823997600765,310730685014196151365153790,244588336937369965564346346409133716479]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 66812597987242062808635647491886384938045229786322492244376610727509362062533792693020983643039378237455726078432020252946970328542973164365299084790251761081895657444739034771032485507643888398285363087168665267247141365606393429436511975547564566752496726597839931714410199484471650084317757019543211409309442475486125330955770499984552228397413689652276995197426952774331664581089101986126462194557439461318484604587037789442657327832684148691663543724089825809178963037447532230756797804050516929300875218596094635346015539993967488259883748743504825280187219694899334353468068269970376304430736950556665346262863032450721921084535277544334997977927329227006439678101915949408876553068514322230869405778827324229014211434888726890633253195283941020788058334850779403403276264948473821355394145653835900010469383512563348994656251267383994372559309680195999261405383131421280948135960589702278737535271947651550608717212913955780200061478126567233879360896367155307272975528877491305698791306488344753186520950036595925641748658175125397163870963544963339680168253485381231867141861473367549589113542741199694756291324335677719988493525627449406563206933604998184219282621022920114615742216233956196158700119657430446690610502799050481670742520517369626510346832601280928745044592189130319522310762395196555207771391326967814570160248228601769936040651058035014022471055748513424574862789128812197147390017779460851196114563454494766934079651558683568977563484523632233267242098036865266781653872038635409248818529769298179782405555053984512756660392891934003691149568341666009460635914927817832657012079293228151133298106111969251291373061039139804074700248445148424527677983888872537668428355566993913239318001247560161419495727483245347963283310007504361592846758677244385483042659743844184620699195089951166133710922137259415173036065179310850040839262656233325643226803393214679741136601001211672527557465504841228435829119679081586067899594504611971486391625970946508613653911474578159227311832407994076637250042713545062481794363876383116318433982573454061370024617381092856980147747166877986937978469905444082575177899836528849561590324537490054087305511490423081029216989819499840191264393566879229786002532715984167034068688592595527549316793267427438877317841754303226625832280404630062023967380041873256470971594183327899375378613520819118950037120797175248937290704561961655389899337812093695186174736066249138106967149407506998717928808515623321433199242201460260821375123942494592606065002485575070781052127034800730701427960321424504238144672393698303748144012652447545106967144262287599494467120788796676447328213531699783336053517754731780577389709176214947306311919863682593172271400291689752818368246575366381525322797953852738966354681733808760872536142471672921755112456070463638210656859888968813584726741051167898670455228019432585509387116445002505894657631781146597873258630596254141208845019061249201543369470650375744651057012572223228727020704299542340277866064678862875294762493764812161288892718221911416307323934730164675807334162957205958450090071807309205669051578662488865495796532783617241827627428052692931262924423617807602464175525375932832992971260761807009427682996527781048171287569146683423255174898254998653521269288089815026527326681805377617039864445553174344709135224933091635097054645883463267388029)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [170821376151595623826339353093056279961,93911516579318256808808049187301683886114332784099,127823729119577628797114110569280609372038870272500874579370993851529642748348071391540727,769323143817775159777755538942377460430384870599210495]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 586549469487111156169655733718091128258880273451862393403253013861916813479367444847566946175949604759265452740634517781416115568936819578992837715632045097243963783803115598820133491232800246450780687378474878089914880252063388416649286586642506595394424284596828638291659155135316010121591934140023373045258710806097252275517451356834851526704668146469340892765146131134278891166526520466759096953873468324654934706791051384022858222308604579764620620738244137481725748883531731466115383017314286335548917776343117141783483521893176437734052352567149807268946322635572388583130804259622847729822055443361239765589250810501970549207338386984746963425214255687866164776967414379847318664981107032911126918518124283822419537896880152230005414374864270075429858528794147230692293614324113729464365433510244323030492143177177718990619257404165355312109040364878350030294664320569461526249298395020549131496678456313369597646530853778651516725767397877738218896913500333131037890886251095011802362939194969932175211561089121306490165761486862400658344179549991263022124647240752386411314035392851847863934398666036631637729672859110886239088824791033487524218390921464047470663347486554371197488319541791297331683206957187359989093498981067662805450505164602815930020203234254166009472566369494357511683401203184145028736319201709914525110565783263652514175533816847578148501906025279803362951841483430870154635501492100917030802071111920793464771483392871679267063300559321213749905831378507910046210798095676835119352461770812422624947009162167281559488848270518578288541003913952640970447633885190943356833560511177756503504124463069020136091818287268785949629580057092001202257539388434237090561825018715918492865801639228728799969475720431482329403421640972462623195999576686366674212076707200618521632038716700566943382280088004600937563277113520993460563070672234074879026017627118218101206071058185859579592638148600495164433257910818306797086839777728474652008703927107635356123245349675518656219228226207317362289937748684700915772461671383412251875033727857777080255574779151765231162352679946585447693709960171994077978905981187052141362875040398618443001428205680325793884702264356201453941666371778055744626493006610215614827150671836619776225659217550237732409730558419020489048706853613856488381626975899710224661796701027381283222286963030685605212248347982979602203292550156540896140917241706732221906655392217730405108828678840904696857393289189596599661380888716832928792558384593937504596368705341735551695582277150569298480182368212371738015140173438435818129515887453345747451968556125626191497208108017680124735639903294352248382153152866644804914279007370501945479965091462244630732663262221369958202268511787254294683959675284369399913669)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1399368713433871350385372466927081522247280,1399368713433871350385371746351141142968224,1399368713433871350385370863634615303976913,3464669120166117503084084144971213065767735250782586371807804608788479]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14220057042757674971097677979407439079913629512444679481975265427921787552268249804933467456033707666919605038661114941306256101497209071803793564923660540923666098895309975803660459011435697976262336775554981497086686577842680753668056801520255646913149949024394576848961962477475467726554684777629476360525593722110544835287885893098636938879528077739603035707120503854650715703828591847417325973397986766927301295451783846815793733436593844259851732819629241091852662567933122420544257037014323608749253331023828662503521303449196938399643808922982996722280155958933607385210877136291704609351322425503680577370266789929970677384134776396778478641808680417041363935074536119516366580046305828244052725038723878741652436975661310371388851442295558111293090624578105220734758498250122757590999022659206968662941237624188889957070891483718632736039876371421438533890580166634839915746844543008092923892458608145147676923976277882241111682779815082365362272126563790467708311691318878605398027927489132100742873319867855961774337890699801574231129766790803374445540718972231192152326723975550103257656706380414600006129719465719423235778789337365260892700114846606990829283155750546855594249200583168480733043375069855120814499365673430470241621482415621823210537539383760144583323565925300075348251498937679088544135584445714066597503193986632505449788126719104109561063856299497371171839959122349895844566001199763825695454987768321522133136020144902132275487980281283080654646766823484773043152648833210762581085496860178249184178043460551497337784511165248775374430165298572728753482672760263029352436155519264750413956583869840805404107176616546680683330657451005391272018550923279086085145932016633003679764353643911698622971035567750268613340928562066861170601572090044309948422405148768853515351157506912860907873870636489463703562499954512192536172696451994841593804145213890760511757845137805444226570426244636057016936950524782788429244262788606786791624616262492644983444817550635317013307340332827492397663612929008215233568445726105877456323165806333031046966692905090666546014640609807937017297495705895011378937685421609716578613744172907454422898831544701133656604882552193801134414878086954216876030246216130360267856147951364904266593232986936636572936243634337395986191211902708581173414199110511156933571941499156456207376320710702003910483650061286061376668722660494111195394243745844237329572361510263164960031693890160891681414098937542265621701379528876302832520610895061757887888158117585379659182140386306526784635635366574149640144480734625844323681803070571375020496111856888309924422091749993921687123173909547261131680675989600034220321371265217321124999848799499691208512820761126039446898401232584338340668755771073110922853)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170821376151595623826339216752272259080,170821376151595623826339348695009769741,170821376151595623826339324505753958871,51627593057908160024518007596385254430633166088474040798067177,769311085983241383497795656999877543348921659515255295]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7576555201164878455624978229021496637989356061010512999892751314698491282658877856334360593848870752606233273921206165723411679494611561566944243629584306551192598351370690131039772086981713823263655726433260994995370756837835575947703650761652532477993313426382963455351708097084147395451089174363449854322099831952876624799653967500383591567378080458169480644784502787868599791362116375222861994254308544181885597695094376478464474551498209218444136569546092516940136147592814929497768115341412085706797726804014912147926334196318197422675624720649410738447920295772690995410567574643520280258601507062981059264625243846052294098941886173180508433591786945282947887921071375531583090043188912058740620305750963944834626350650102150776431262029426423388525756148950710284808774159345549619112982811953029804638582467627453916641576574465145482988826604792933118537058564201950027750333363860613896807247834774537834305517902410225507594465617014834426920708957433409233838027915458152057760223110645871304533954146755735191108946062170809063009016162576202787144477058466375126610356943425311623891691114562819425058900785051991107968489107158014937829925704348827812824112634005956045913732485254852607867193034396686627184251785601408287701012388851469314165210166780795778833861278147194332761098856109389643014354657094858241247250363184119330908765660096453831673601868619342098173804851905421358739780598538209354300513863276196192069206602306614770423039681353357812067712659106552453919331615863664112965911848031051160542025545624696651346471074543000333098016271880321221906510031544905289038039414437840996634326610353033279559360267715054380324250779691452412304121774930405364826443742589745439365050536922499001350732476249492600375515997029264654678299888547174928882492008010968285128397790642498538272359579348116318882630093174294728558489914326433014839533357734194565930600588350932254935345192488992619873931757346278979075860450972987874235157899179874675698584372808627527798665082083271707414084861301200152787628057493742383416548458585393085992386767547220370226382287314720771196750439277977930187554797277659043153617730175299819737879210733608401119655963670120502843727181392955929662741047121830526156921380012233874304834254853659670803212401912751359510139250058147295494063836987074315612051562124755552879939462814557601571288989413620745844782532385150889768781658722815595107600546751745963909945005860122679945275431227271718891549945941880788686230999331356309827721331145114610698710390327853737797251275219892958840932843838142267277364970076941262551952737424118559842485056147848655123399125848661969868603163706978672376500084113180044067448483914647788016266789090315603267913393996693535950574123540292)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [20852218768505325174113673919379987]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 20 s21 14848 (Replay.Compact.unpack 20 14848 500268122604785076460540288957536327562730800218329755884650436122837493773994321654986026486331594172252)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426782121135165678360737052744605092205587365228504416256 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14867
  rw [show get s22 14867 = 231584178474632390853426782121135165678360737052744605092205587365228504416256 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have bit7 : assign z 87 = true := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426782121135165678360737052744605092205587365228504416256 : Nat).testBit i → i=41 ∨ i=64 ∨ i=157 ∨ i=175 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426782121135165678360737052744605092205587365228504416256 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426782121135165678360737052744605092205587365228504416256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426782121135165678360737052744605092205587365228504416256 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=157 ∨ i.val=175 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
