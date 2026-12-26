import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 13745036271621) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 7527046280383705464964)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 1187857) (leaf 44531361882121)) (.fork (leaf 44532435656717) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992845)))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (leaf 85222285795459)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 99516339626131))) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 118208171548823)))) (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 48929945346057) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437539397651) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (.fork (leaf 102815008792731) (leaf 120407194837147)))) (.fork (.fork (leaf 102814874558611) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18143888220177) (leaf 53328528777241))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 88521357631641)) (.fork (leaf 88521357631633) (.fork (leaf 106113677910173) (leaf 123705863954589)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893785)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 54428443107331) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (.fork (leaf 98417767637123) (leaf 124806046703747)))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (.fork (leaf 29139809902627) (leaf 55528088969251)))))) (.fork (.fork (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 99517413499043))))) (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (.fork (leaf 56627600613411) (leaf 30239724216359)))) (.fork (.fork (leaf 56628540153895) (leaf 30239724199971)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643))))) (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 127005338427555) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)))) (.fork (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57728185999399)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402121)) (.fork (leaf 97318121808009) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))) (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 33538393350187) (.fork (leaf 59926672416811) (leaf 33538124898341)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538393350181)) (.fork (leaf 59926672416805) (.fork (leaf 33538393350157) (leaf 59927477755949)))) (.fork (.fork (leaf 59927477723173) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304007577771) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 130303739125901) (leaf 130304007577765))) (.fork (leaf 130304812916909) (.fork (leaf 130304812884133) (leaf 130303739076749)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (.fork (leaf 61026049810471) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 131403384971407)))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))) (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62125695639569) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766697)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 1466419) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 101716973740197) (leaf 101716973740181)))) (.fork (.fork (leaf 103915996995749) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 102816351084699)))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 1548349)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899516968988))) (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 106115557187741)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053)))) (.fork (.fork (leaf 103915996946589) (leaf 1564735)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591))))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 96114251527134608588390430) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691405471) (leaf 106115691307167)) (.fork (leaf 105015911243935) (.fork (leaf 1581121) (leaf 96718788228420168508112928)))))) (.fork (.fork (.fork (.fork (leaf 106115691421873) (leaf 141300197744829)) (.fork (leaf 106115691389105) (.fork (leaf 141300197744825) (leaf 141300197744817)))) (.fork (.fork (leaf 141300197728441) (leaf 141300197728433)) (.fork (leaf 141300197728417) (.fork (leaf 106115288670369) (leaf 141300197695665))))) (.fork (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (.fork (leaf 1613893) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 55531042021381)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))) (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)) (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 7181279307)))) (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750395977)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 48934106488855)))) (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398278219) (leaf 51133398212635)))) (.fork (.fork (leaf 52232909905995) (leaf 52232909840411)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 51133398294557)))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)) (.fork (leaf 105181121531399715324264476) (.fork (leaf 123709890978005) (leaf 123709890977949))))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 121510330736797)))) (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 105784551419033653416149022)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 9371954918371161194702) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332690018337) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345474257) (leaf 141302345441441)) (.fork (leaf 8302034753247350751392) (.fork (leaf 1859683) (leaf 63229100073059)))))) (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 63229100056611) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (.fork (leaf 1876069) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132933) (.fork (leaf 130307766132901) (leaf 130307497435301))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143297191)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498665) (.fork (leaf 66528037642343) (leaf 66527500754985)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136904835915945) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 1925227)))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076801099) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 62129722712109)))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419347121)))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))))) (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571733) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956185305))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115)))))) (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 2105473))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))))) (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3490053) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3326221))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3260687) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3178773) (leaf 3326229))) (.fork (leaf 3211543) (.fork (leaf 3277079) (leaf 3326231)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235))))) (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359011) (.fork (leaf 3309861) (leaf 3211559)))) (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169)))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3522857) (.fork (leaf 3195179) (leaf 3244331)))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3522861) (leaf 3408175)) (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3522869))) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3178809) (leaf 3309881)))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3522875))))) (.fork (.fork (.fork (leaf 3178813) (leaf 3195197)) (.fork (leaf 3244349) (.fork (leaf 3277117) (leaf 3326269)))) (.fork (.fork (leaf 3244351) (leaf 3326271)) (.fork (leaf 3350935) (.fork (leaf 3522881) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3490121) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3457357)))) (.fork (.fork (leaf 3211601) (.fork (leaf 3244369) (leaf 3260753))) (.fork (leaf 3342673) (.fork (leaf 3195219) (leaf 3227987)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539285) (.fork (leaf 3490135) (leaf 3178841)))) (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3162463) (.fork (leaf 3211615) (leaf 3244383))))) (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3342691) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3359079) (.fork (leaf 3424615) (leaf 3391851)))) (.fork (.fork (leaf 3457387) (leaf 3539307)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3260783))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313))) (.fork (leaf 3391859) (.fork (leaf 3252619) (leaf 3375481)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695)))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11543085063) (leaf 11543830572)))) (.fork (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (leaf 12214919222) (.fork (leaf 12482723847) (leaf 12483354682)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392))))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12482723851) (leaf 12483387450))))) (.fork (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659)))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 123154966773776)))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 102265856147496))) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 102266124582956) (leaf 11543371820))))) (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 102266258800686)))))) (.fork (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (leaf 139650191573046) (.fork (leaf 12482895930) (leaf 13893058618)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047))))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 3, 43] (by decide)),⟨(m.upC 11 0 [3, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 45] (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 0, 48] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 29] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.upC 21 0 [23, 29, 5] (by decide)),(m.upC 21 0 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.upC 21 0 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 31, 25] (by decide)),⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 21] (by decide)),⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 23] (by decide)),⟨(m.upC 31 1 [30, 27, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 15, 63] (by decide)),⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [35, 41, 1] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 48, 36] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 3 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 5 (by decide))⟩⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 2 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 27 0 (by decide)),(m.bitC 27 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 29 0 (by decide)),(m.bitC 29 1 (by decide))⟩,⟨(m.bitC 29 2 (by decide)),⟨(m.bitC 29 3 (by decide)),(m.bitC 29 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),(m.bitC 30 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 39 3 (by decide))⟩⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 40 1 (by decide)),(m.bitC 40 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 46 0 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 48 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 50 0 (by decide)),⟨(m.bitC 50 2 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨(m.bitC 56 1 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,81366276542478,151735020720143,81367350284304,151736094461969,81369497767954,151742536912915,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,50583172648991,59379265671200,59379802542113,332092513292322,340888606314531,340889143185445,85771840229414,94567933251623,94568470122536,217713772433449,367281180872746,376077273894955,376077810765868,393669996810285,393671070552110,499224186818607,23356280880,19596021809,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,57718050876,62013018173,178140481753151,230917039886400,195734815412289,230919187501122,178140479787075,230921334984772,230917037920325,459649822396486,477242008440903,442056560644169,459649820430410,512430675628107,477242006474828,512426378563661,24430153806,28725121103,28725579856,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,63089119319,63089512536,63086891097,34536232497912903700571,178141555495004,204530908565597,178141553659998,169343313154143,239718501879904,204529832726625,459650896138338,486040249208931,521224621297764,486039175204965,521223547293798,450852653797479,521227842523240,486039173369961,521223545458794,21745864812,25503961198,29798928496,21206896754,56109797492,59867893878,64162861176,55570829434,408630210234900743977504891,32174977212080062009468,208931102888061,195736424386686,208930563919999,477245766996096,490440443531393,543217001664642,477245765030019,490439904563332,208932176760965,204533593116806,204533591281799,208931639627912,208931637792905,490441517404298,486042931925131,490440978436236,427975384820241810414702733,244119770468494,230925091967119,244119233466512,244119231500433,543221297156242,512434432610451,525628574109844,525628572143765,543220758188182,244120844341399,239722258862232,244120307208345,244120305373338,525630184984731,552018464051356,521231599505565,516831405510814,552017925083295,31947657376,33021399201,31410196642,31409672355,31408623780,33021464741,31947067558,31946543271,31945494696,33020809385,33020285098,33019236523,26577834156,26576785581,22281818286,3664450022650534889795930886319,66311590064,67385331889,65774129330,65773605043,65772556468,66311000245,66310475958,66309427383,67384742072,67384217785,67383169210,60941766843,60940718268,56645750973,302267762492004626020765886,274910391472319,266113224184000,266113223659713,274909317206210,274909316681923,274909315633348,257312835670213,547622564827334,547622564303047,547622563254472,538822176313545,538822175264970,538817880297675,279308438048972,266113761120461,266113760596174,266113759547599,279307900653776,279307900129489,279307899080914,261711418069203,261707123101908,547623101763797,547623101239510,279309511921879,274910928015576,274910926442713,279308974526682,279308974002395,279308972953820,270508584964317,270504289997022,552017925607647,552013630640352,218839483159155665702949091,4107749085576597733,30507002302834934255472677865918694,379611858025047785011482856,3723878398533908715133967536362,35421856273850892062959,290175846307156131593326833,33945864616760112255220,33946116849130403926263,162184964348604983428263295673479500027,374793864665728548109259007,2416744297419774144179768430848,295012731564574974149792002,2416686261896018120986900336899,218841106616742743149580556,2476109802223759500190707257613,27451673835331179581712,295005647204103767823323411,3367337155829698736959615799577,30506011840789485172599468301488410,311907879299243541086212380,23909610725211147211037,2416152863,4026765601,6174249250,10469216547,36780085541,38390698279,40538181929,44833149227,3490025773,4026896687,7248122161,11543089459,37853958453,38390829367,41612054841,45907022139,120960507810108,129757137703229,120959970414910,120959969890623,129756063437120,129756062912833,411265941475650,398071264547139,398071264022852,411265404080453,411265403556166,391706724319651455163306311,31289353326164871090504,33650536567599693697353,394124871286943072905269578,33945864629959086248267,191337842970956,200133935993165,186939257491790,472847183614287,481643276636496,468448598135121,481643813507410,481642737668435,235322603573588,222127925072213,235323140444502,235322064605527,508035851194712,516831944216921,503637265715546,516831405248859,110874169693,26714110299565811962207,2476177510334501902959958921569,257527913381994995692802403,2079954478262363281442927645028,2079965361398734984301899256165,276870726549865660946780519,111947714920,111947911529,102821106026,110876397931,20203726429766389912307142815322481,295012141304800008190693746,114094936435,4209126706414113260082641113460,28558900489821163078034899138744693,461828554846805744978694519,473913975381508598435877240,2476177510334555939557612818809,494455678061052546466845051,158197117715687752731464747466059223422,295012731600610359648588160,2060145022143449308805405741441,2476152119350389026202514690434,2198811231504886504403895882115,2139382855178826834701491671428,113021456773,116241895814,1911609144309427916660282003848,102822875529,1911609144309572045046792851850,1911606725867492890238977347980,1911606725867474862646328332685,2337464144601039569515252421006,116243075474,301056917940763964056211860,20852783344124462227777016631529877,2416744296976998214624686018967,110339068312,5709682305685905030576451060872606052309701017,291385511383846930658562459,36750364204313750999453,461828554846805749273661855,19797493857452180284986300823703972,3268312835528038054057002471846,291386101679666085457367464,126291426936989628764777006963582243243,102823137709,84567364015,116242747825,102286266802,113023685043,102284235188,110874038709,101210362294,30550979072081988686266,30551231273666226229692,113021522365,83493360062,83086161844304760700203810415336296897,478750269027835068952154562,484784271504135513069195716,3723878398533872666537954611653,267197991683150166724317639,102285480393,3773395996563116707419160842698,3819501137640591820,3070237586602510439716137669070,101211738576,3773396000105323967912179667409,267197401387339808018534867,2198811231504886504404969624020,162185370026511246986551563982979011029,113022505430,27747218134252147839448,3080142315842685162934636974553,3783299521305122794240196153818,3783298312084155274431668621788,2466236504464184582819367490014,470287788290532664729211360,105505984993,2297839181240481227019946037730,470277161668759962972721635,67797605706495997883648211980384342503,84567036393,3119739471842978618173023195626,3070244840157428127491185906155,28484961770008722477552,233350873089538246833541617,290164630200344152044737010,229719520423821929511358963,83086648552810605844948581005076337141,24015571433298488652639064568369654,85080896402656397139494066357909393914,105505788411,3723877189608053071708579172861,102823268862,3793203041324257920264383107583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 261986122318235796942661655757357724720915328798470635840899541682461528387309692356711306446951748616889071704199673442415019042850384205164411094443911180377843972414288333006351152011496930607162512817207392783240891451785664333064949214709970976253569816336230067883662860060766068227951953515607054243794196917646605565948625675582900194203901196248095705767509444824365761115976402971462202938871740567253410725310122757379472224155001898868907422479049739666394321472137098972638312355482268186003342808145401395192477677678141419228623563227539699986095429178975609361774513684862318225440408563359940175858207631349641896008657490830069013873944694677465309892392944417833126594803638304839260237069030352138654032477539685893045354611732130426584696356195346997648212637712460652638386383775164911279897583577968851551807226730778766950995904384630660607447402540679853050846286270596822861008288183996548459214708326093002220439966998808975092830698602974470469542028328275768503432965493090243433400807676099053308172816026037038486728960630389157063404503076350037164453567242643986327191769182889300297149560904684339346392662630212040875306249676254635443631729258161156174955309919079364641865776628662989812678124524446994883850398986682776514074037285153115050282023663909189197890439397562069017955354180346907831759811154279722247283936157206433578353549255576888456124885954428421235745550554232175700937310492053065616594708446281904371809584234591477974495675745002319540373970367771542792108399242263664304843982339552563228619085399151072742397191150659674935237189844162292940921594934806394111528518490358038661939571503045588513678685659138411184248317722749481779637838978075034377731869562423017752538487304656637400026144033659689178885294947261779821462704623534477845060261912781348399152780370162278657516511144561338487585217251316765400457995467767726420568163240250553859303403397455502708949338942761071197533405470250181903938014203006921772191815580583625699600470886825660254499921090012490202016611026035388465418725427558447160114596668440352060435257574498932516267424779914792618508075468776786672320614575906819127513264687848808011560424734153704462492300855689614393674543704701947535862992189135032752643819570388005151610319343544511440218501887060665589280955193615117166636419149121016850661501029098773331839304012937041471699375749583871140287658230894992983507431940367877837043751197000425987955609251568362406052186500923597221758368252704588037012280982368723833169243585009769922279723412370275458694123913557506832337678804493456575809973749250412665978493932844042888641201802687132826639163936681752403586131863998707110767816014077983619187806412208317642582186880944230809979433401606711460192288019157446790156797958198871259461024919458279757276542497650129333984437961606561147007994792176114766155511345792491908107083099061333430978338246034516736965139478546581573874691377652153597522571886928591675697407100682674828060736003128058917239039136385118750890565757009439913634597207040590732312432720342652651182840226448551798968686777824363331932399682244195477423498494917974948707103830345389644585818005998857694338784234191424402030896757939393847287539118850731730273873495747387104198766652230593500057231848624857085384021901158331389563831309268064150686340516230581371822483895341227845758376073166314928600242020945056189725107501660364723474091265828261991576097792912542894750883952971271296056415960194628060896884521916911089164480798405432242784666338765847591786515391115977697068870304230790125876554752880059644066218693564186060274842473436447531871877128106745517257924523589872049044674426327935867851317227094879293489291779487661773962499536439504932956861522458735012107293131212412417115563529638008273819280607059609507956421294357325790346961391455121409064733692636395928141923430981476695412753628924517559562895343125049151700641847587126236922727331423253280480216971213864353609695132123950389369489779983245003105176652648165298290596783718234436862780463565620421846074011039932093838387955557022861251001494335726020980829348382641241136527860433489762818811430609586587302082509117733198204761622704050571642071926150205479956982616669194205308350270433624866452012374472026629437608076006592314179227495030441142918827414958813210623370711793666)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [461828407236833154376339968,10304702164991478401066422056653315,111948763652,37192869928888724754950,301056475002715806500065800,10304702166201142054406405964435982,102286004752,19797543375053751772243895710323220,83493163542,111950074391,3793203041324257920268678074905,3783299521305122734857978090025,25151445801896717317554086385226282,1911609144309572040648746340908,114095002157,102820713007,2941500292524776632087035253298,102820975156,3080149578991026791500423828021,116242289206,99062420024,284125610047548079492993594,295012731672674566863458875,3723878399419406515654096589372,1881880445346907620353327534653,101211345470,34536232493505190302272,297430878405763610013012545,10304078169458791172989369094705730,1822452069906183584195434549827,114094805572,101209903685,3733781919733707583244231184967,207959003244717777422389832,302266581756288516842918473,3733781915305984538622387294794,2476152119350389026202514788939,36602664210315653419597,24339961175909654795021939850646095,101212262992,3070237586602492414317411734099,30506001937269466253650626960069205,29856974740725743986936139547644502,696982703330798953933988280747377105998427,99062551133,301058836456188620449813087,70456386216624323759461067773664432739,30506011840789780536712606355067492,115170382443,461828554846790351815905901,24177890131257704209623073411109487,3783298311641415349487571767920,30992789678531565876414272769593969,30992789678531565930457468298039922,116242420339,479948568225676996370371189,250273620792726850219020919,479958604479581744309408379,400169500385016218778800764,70457359891139638563532955323616924287,115168023169,33060294609090350977666,75641185027846977629742024993401953686893362746000,696982703006230821012279327862065770959505,30506001937269170763452083643093650,116242682515,3773381483992360453135567295125,24015403004544226530929624579445399,30551285376235382674082,30506011840789780536677421982454435,25475914766627096899847914417197732,30830530399284500837764636974944934,3733752895034952956850417570471,2198814860495936618340010103464,1911609144309572047243131654825,30506011848043778176258150432543402,3109912123005168590539379774123,461828407164757958756635312,250276129856198639027950259,3733752895034952956850416652980,22716853402797709424417319644861110,22717170333583424789525594194350775,250275686990227881483047616,25151445798269497118827035401425602,2416735828444972180940004954819,114097164996,4209150892753042071183292895941,17039457269808081410629497010919283475491361488,29856974740725743986936139279012562,2297850061572911867856532837075,115168154342,2047375332365407694500056957029573159162606,253228318989209752806616308309103350516,2416686262338794028548527788789,4129908222390964493305439720183,2416716485631858346873209000696,233350430241601706659713785,195868859424670205243167491,227305210955793596409877252,83492639493,3723877189608053071699988222726,27585315141253940271372237661836040,276871759909884336914338581,1127143484105361283242513704719834246779676,1851261038411155227078280137773503155344158,3733781919733707576651456385823,268409573888093159636570912,1911609144309427916661356008225,3723878398533908723922275439395,30830530399284500837703066202313508,3723878398533908688737902826278,25151356598887265412911171535934248,116242879280,25475914766626949163759140548285233,17282663238321195598732124329087794,250275687062285475521106760,250275096586322322739139470,93912721086356969533175411968896644770209755599827,51629064367376429666553041200656774190396712776263604604179448,30830530399284500837764638585558009,241809959319653350771987450,345608540405290028511593146897907863815704961238642457795994394680924390069247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 333668068189760349967683826652655004687019801990494777176087962859399507351204420932132487525685157341968184902673242945988471413952457705010819660632694886086121442309096446882328330479883209053736586466647884770180983434120624072043222329152502108245556084798066421595245540084423049848698419797695483136344017739762468888573682867016853889034090933922777290201107733435520274585832547992184858894017054626198514904772494877431444997149781006697063122668360979861596092058448165449522272062953151516561015494076393709794877720369313818831485752555493164695477617120708125876921871524786714596845103110431115731283472681443427152812792819737247049568295723401229533757615393122209026305172751553271884293976649887877934600207813288841501941257937571499430971645933671282661316074306071281196518363745340213645872078352868674281692767804203318260322016265912898756391721872704181498515641197904892011669328371183549026650486264510269178391083183014398590988579359560251310904078094708320092788182603456418948285334825129021257343297410512761322764341019054269116799805146619610013987047131686625733752491373406665460059605979806141704430855365579134884849673592811577520643737226652873609025049369839514142342614931459109778615129501068866940073771711598489265915741415024551673253302423007606529284088024983997058497528237941001537478980676379228494180950054703036395403792751009865394058683635967978288913726403432486952641874005858924883184272727455802833513435248666616782361765984550551156878211138944417147484701020089068783602524272439797380802754402598664463796817431317435285860293061403687332472789868202282579998311144658355342120287172291431606947721088689597648849942643098869035462732879649111771785789180112569234093393464000256751047003471934033093005841644975503828836709798761595030945049445024518593115515715949954160016121236295777804271875719518675923138109229140633392179644841535295274722822505850453106555157243054839468494674254468995250187462382131292983264022940046647143353113635946728854552219759241634982173288539350171391796062883535029508074903703870165296859303647551904159635629127245974728591610056377399251366753261594021494536760376441887761080254312487599812462302951574300302131313468148111278567556815952883310512943370846154462168129945895698705763536170232856588276215391050255329879480451682478992668335001925940426817021345441005955182944414638810352840009443927888696629985503618046688971316739665220338548263487849035777200256019737855698641573634316725895382145245779755526617637227828471264168970893721215229137170847382503253770734025375954684724955191786455567966178159784637896584147491123777277548307539326686664841261690174721794066220547449587281993625173234638128559293757467712959766597623454893038435313121130739445501757696458269472394079834480408535312993468537684769539727263926116404754625809676155388590000657113747290324442884434556805428667052834762645092585790886752510558067595718811919015088979829730852990452222883519827991015902545120071550459075976706618180271509829066054599221732895495356988994832992990987062916216971536953115714694320950525860506304662046653991990834257569729175889060868346289772958939355806853351873514651754925783498349931548476143421151910299307504802013911031105394)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22717259503954093335991952253424755,11463966107083430204315569785083638768702625112,2416692306967892101700038825305,3763492480676610742045980366243,2466271564641623431916009690536,2198814858282327329494863910313,30551285354249440466363,99062879676,28558900509164714133691705498047936,3783299521305122776637540636099,93912810349227460233753147681471240224236929783253,3080101211478870072072064996822,93912810349227460233753147679405168795412495570401,3783299521305122741453168023010,102283122148,102283253221,93912810349227460233753147679405168848189324760560,137590757406419391312709884346035377651,3138931043004267130205004245282356330808838714297024189951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6367647765515249761538012644573887524674297307855844387358929919141223227657118771838421184431489224970798006342023530929036487576779027166317846222609154517417719683712614841863021168704761942508585862120445660991906872820537714606657594327292022443021117061708887885847611720640318667801655988961388751509372968293777054613328191023901901210027339048523458728006262190143981206085877350201994365334664928962948736741941548545113713998387271128431152190903049250999920682159856943659747227713125622150352270387211440478422815809759629087419844119747015708709205275639597042973788136580023867149248019501648955464228827366686970877549608835469039419279957335394013482840713691576712864328558469416397205456993984089356003495865309208350780644122768502616056837643893698194740678848484705626616448503848689110418113595095451923569558274406573669093973740406692609382085367080295348601409024394679732774918843908527057088584327584359856873234862712581486706390034026423564956208006659192216835313911874248747270558397720893219844328436861121431816259131026391977202875067453409478702219295390944054139455918599003636928141716024469570168905413845459618963232080758727185817834852869292217172047368869697973689634018599262200053474647454762823697756735545654730007952605895315804083553062943348970020144997217824695930965140082928683378555615568634884521506121088552653832569762193310420543984760800953931667324636916150004418707043845686530018772278086347327941566594626489880511020863637312157478739691805340062054121038557669211853697393299065534101333923865944610491819891811577535361558111407791103191596257298536139784249835716091250804156388677668639346699308580038699328129545695008581733873318975868688409639468240191232440922646393274345930998292953175670195562044976428527935160545115736639185564443368676403383877416143302962218136086185960065375217619024639453604441002994647476659056268900362947702751239227622016166927665346909302882666956957212888758923665698858648222172460840977427875524220787008977595093546133025348421679936615674616221144150059822887876027192550517050884413033695336002859228726327380335176750320420550111573140374635050520143356071066002433174801995383484910214857604938756235396703007577558821404029610103036778543103296631173458386935941135995388826130700774918808282276125988284606679567167447306903410217084479817887577196723524365000174995931685850753639268368596338803578763701500757132062675456221964906216089573888104242093380293778770070261984517915986468050015610151889093552634796825151093582513772684022323995133019862826504565263943999600758404323396986576022190744506252284101972547712022515938896334708516337419784192329302031050503416747032001036272805118496994406252104688251526296530456210310303585515066018217952270528511843056368740975441702917125218721057213150900343392320508079362966471405333055689168203585945708)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3119763659953011050723554498085,680641837828544599656069614922436250605095,696981374102783336583550534367036677166633,24015403004544226548948421135439402,85080734083956028483959120700346537521,3367345621852282965716307154482,2416735833167861145130045183543,3763492480381408725488492254776,2292419178002394448254877134422637060822591,111947454016,162184964378319173067663356096038966849,113021064770,3763492480381408776077034001987,374776154674522877107836485,3070166259093691429063660082758,67798417171261757632956485501488141899,127895220370994013727906730510039206600894300591694,257527913670278155382724177,295010370093037178250171986,3654553756924295329479977211475,3723878398533818651929728489046,114094020183,113020540504,24015403004543193405159708329285209,302259497341767517918795354,241814238730091270764697179,109799773788,461828554846790343225611869,2416716485041508486718147040863,29856974723799011120428926998320737,24015571418791378817272311907096170,24015403004543193405155310282774123,3723878399419406482655862363756,4209129124560900398920001328749,295005647150053973879330414,3793181271361012626553895589487,116241766000,295005647150034184015812210,307104349844871064906372724,2387025268239722568324058224246,34831632655246777521784,422945697694207614153292573613686065638748299525670396762767922812,696981373615926283982748220930853237167743,111949289088,276877368242553078756578948,156867484428278604078075700368811660936,2416744296976998197031158060681,1246944813012393125806699218289617168832143,374784861591768861665695377,3070233959382329738058779629202,454574557099129818909021845,3624823851101936661010415195798,2347400303698572666690706478744,301057360662648111433389721,84416120145519756447639098199015986843,489630011036498777707058846,5149859945552664878946520334322370382028654624297144653827790552110757,3466348180898822679940456748711,3723878399124258614864468776618,3783299521305122770042350180011,361484464525216039005656750,70456386216624325530816945786311743151,9317956058027188911068416241286539404453251273538647955123,32470161148251430590133,454574999821002989960435383,379620269776376397172643513,37192743583977506772667,37192743713720954689214,3793203040733890052314860623551,696981374102783361978372380764608531011265,2179007819572186580172700784322,696978714916565619247766071640161929795278,3733767409819642805337719969489,299844891194440769243879125,36749391385007697303256,696981374021574484519590694426090201552603,4576057476125529821,29856974733472189105270564448540382,127895220419994674564521869248765150071068923041503,33649779844097590302433,85080409535713575534448343484636206818,35420667275173707650788,36601258895891119216358,26861378024972473800424,4129922732009773262039959377643,23909718829193849738989,696982702356688631741398027796764844824302,15879981794533840368576798089640575428566062832,2270441056083287990353557031297974744520435,34684040540910610683637,33059484033738884519671,20122527447360128641001240997893883,3773371812585659403318149388033,2476113429001218344082526770946,3793203041324257920268679124739,4540129834176255749,23909772878986988361478,32321614270791040505608,2047267004908734887574799967283777136498444,3763492480381300700669818607380,270826244791502937268197142,256314707179050564649096983,37191554706249824999193,34240472037204135483163,3793203037191682791817545258782,3763492480676610709047746139935,3070293205454462144071110170400,37486702611429177890594,470287197922664710911760164,3763492480381246595901639005989,256319724765496208757954342,138850729330981004085662928652287206318424575973160,459410703171527897864083242,295012731564574974148908844,30506011840789780320504635842139949,26861197825991664506671,680637185043761743939122031412482794526512,30506011840789780536690616122513201,33060384698677232178995,30507259758095331026126583596062516,3773396000105323967916474636085,85080734133505069652937873131429992248,276872497779647279658538811,1911609144309572045044376442684,1911606726310358863196350617405,304684728561435138729613118,3783299521305122770040470345535,769333742381100048579034234672642020669013908789598016,93912810349249396228162008161941283793957515335490,769333742381051033960249047830837274340854415434979139,93912810349249396228161963430062626544399938393924,93912810349248731208476264817835633993128000526149,769333742381051053901103170862622996840132951470413638,93912810349255378402843383177658523774724792850247,93912810349242748059605358794845441646614959822664,769333742381051043929864704032324715728898777557145417,769333742381056494430884111874892730185243560920684362,769333742381100050573849991998216042134994827251750731,93912810349238761105963038533409503695597307074380,769333742380963921674317287584190650441351882772846413,769333742381100048579034432756346638315892569576511311,3763492480381408751883483223889,3644650234838908650420291540819,276870726712037031118575445,34535655966782998517590,33945288098829181196119,33945288098829449795416,26861594246142497986393,34535439789602838222682,34535655966783267247963,27451890065298370402140,34535655962384952006493,29517817271173190391646,31584104809011551475551,29517529023204852635488,29517817253581004347233,30108185121534821668706,33945288085635041662819,36159672105764133967718,31436639013189729228647,285340291935891636538873705,360275537912893099765471082,340930363327552033328273259,442485446296811935570007916,442483380261475680100226925,336094069753274360757032814,336094070185633119124133743,324003335781555780356020080,355439244338615427194230641,423138205676134613663029106,6302382017585971690524229243609963218359198070170139694964,285340291935918021595535221,233350725623694065024931702,253902021312832249476519799,406213243949297436000262008,301051014243997462827767673,6302382017585614796933284855052020908859284033206070712197,1257898213499540007081870235526,3070244848864345375677988149127,1257898213499503969488221247368,1257819624170995367112986007433,3763492480381408787059264886666,3723878398533872686328894494603,3723878398533908730530352502668,3109856503562975099229216085901,30911660032861337989466484223645582,454574852247050402700892048,493256788495342665231177617,493257378863210619048630162,493257379079431785848838035,4278468280955347790035913349012,4090272371908672979719595071382,4090296559280619463344416561048,4209126711137056274081923864474,4209143638755366494641562392476,4248692427096181505826641581982,4248735956100614165207198209952,4248752881947676631531862562722,4129915476241102157048018442148,4129915477421837873158001596326,113023031207,4169524721794883800937960511401,104430671786,104432900011,105504413612,105504937901,105505527726,105506576303,475112864947218479671547825,475123491568991181428037555,475121130313705348586346421,106578548662,106579531703,479956833592163865285171129,107651504058,107653666747,107654649788,484794307758040261008234430,484794898125908214825686976,489619974782594029768021954,109800560579,109799380932,109799249861,109798922182,109798987719,109799184328,109799905225,109800495050,93912810349245406840155096366275108212688313751499,93912810349245406840155096366275108212688313489356,93912810349245406840155096366275108212688313030605,93912810349245406840155096366275108221484943710158,93912810349245406840155096366275108212688309032911,93912810349245406840155096366275108212688313292752,93912810349245406840155096366275108212688313358289,93912810349245406840155096366275108239077129754578,93912810349245406840155096366275108212688308901843,93912810349245406840155096366275108212688313096148,93912810349245406840155096366275108212688311261141,93912810349245406840155096366275108212688310441942,769333742381018372834550549432525686748563042429507543,769333742381018372835199695491864329031407845759391704,93912810349245406840155096366275108212688312801241,769333742381018372834550549432525686478342663250122714,769333742381018372834550549437361537727074938371512283,769333742381018376823370460677099587833003760631683036,769333742381051050576734849694171436314352511782229981,769333742381094606719700729817494748264103778113558494,93912810349245406840155096366275108212688312735711,769333742381018372834550549432525686712534245410478048,769333742381018372834550549432525686478342665397868513,30255578934535570724834,34682797512225863112675,4863988760683452390,4863953572553267177,11463966107082294280437831875589150779162204140,36602663928806581245934,6302382017586016259353502391635771069732930994218778662898,423138205676125801732085747,1267804147680352996499180034037,3723869934872273547237672065015,2416677798529620899475105159161,287752387290192793398777851,19797969280834683930549271726266364,6302382017583473653136427579780336126814067598470900291583]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1894365187476982845387472772931104010188431816660240562441811570376873325770890132851615196720974463701980135342922414678455593497539158068006232327672378037659200178022978402846468918603626208793369050196932335803654356860182954824559385070066448823027962656993000097883403851751018235571179931164976742657140240142173363717904107900850675141763625574947630673168061966681198421378885380216343279224501450484995940680789073940575995745700615702115121287593405082573613606609805574445373083522700876560087100822155320814645053239358591720279233238655150372237917397650274061081646455464802044348612472935485006831971120270927670305197479843712984585745972167085217283460762668913488387172744475264965658357807130141977008412223159689932013566767153936371233991887310061124790434454416778833667073843348444133836808789954002734213402837057358825620951832920472044624188539475263896864141755878249410136313799543067980523104332655669364138928517313677748447027540229328288258237737685266818247169667975393311979150610542277597147828398200424380425712097288542180869340850697942724253277859180768234918470002199750074949689792424147117508839242177722204880107022634782222233409657535647104940006946619794812931924374756812372730083871001930857067020805732115639111034319611889430228874419580794617932327463971236198956789978869724190657752843833741611690032440627937571296363043977492153148299984842264716293141501041344115571424868247179684736928316266920631134257811603661989159553972254288976967878366980253031931888079965942492498952604065887694895183530792312418105036395626361193948714574960919005797578335841944224955542733436482230945228683591239831600730910796146595942868516752898483568798817913511598833554274073111855510402105438178621827907922750970591394901815269466130717084442345361572096608188744920056618637351076320956342748784058664903331431824848455313989165010176952549341023951879440126700364711914572133905254213041102580076996807067114014025212981985495766448724555003760662299164882334577922814034349271371833399647047118822346212349450048332901332310183341017508573610529190108110746542900520703481609759531299706174420148359836622721386456100047431590657282028407551717192274657821217147822215835654093994415492750201125634399643573730517969057154391393279208837300509186414250508470839894587084414192489992535014788959035723169725328864911049285831554133009903217346784959693019438102088750418579916205750982733310804040928882640026871483118626022740135733537710161176884085566644861281380959670527139304567849186884428931576001895815472275511716257977603319042465832368314545204101202318160749575384305210080052410484981326598727848722125157048949561233454580224960173586616004757966261028376190119999256578657946633157927108043295925696301936211028847847629622449642706469547413986964393447193423157856750431716087178076506578765708178323430101237214930417296412464401395471859260447954747530355286111634461117268869078380282335500097486838045293496051321514554822670534334356032162261788320993889113093465701565987677998973165317806415114174901727808128263265261246650035486907167578802922081937514250528284815338514460203475964574500452121647184636293086446011241304661051130606463120119550494861315815192031527505936966984611692337455779270180796111142197678545085210616180456571787108780222669222872933718834881642772974266109650880813507111821419884082510478812693314078073602809629771771527572083348011885350231650626383245145494201002509778704269609394731556529544868718178602456004885495762466930131914185669477732551887768229744267103488440809448297560399779015052547533198142408481392364183115594027359193769656224754794214178699448468730635872258490899137279373098206968303415721242898349588782311844262789964512697034702054534316003554589513154045634744374137179236686471167332546959268110624820617569084579123458410142355118553251793277280402935208)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [769333742380795123673880319797404312355232860601784320,24795342688717003560965,149555919016413627872089975658121402381,2416750342639167902335458449424,3723878398533530386369204688913,3070237586602510439716138194962,769333742380898576824259460870391285869822133037307924,302264663006639271734515735,2060145022143449308805405612056,30506962616218127946426125511301150,2416735833167861145145346496543,276874268901236929497143328,4576066273292425250,3733781919733761615448401385507,2476144861072528324441068771365,34240472021809630517287,162184964378319165392880931968048699435,93912810349245405704231212584769533319676070565932,20447046011897116604632826269276207,220051213280179667255105584,30831778316589461103425851427264563,3070293205897184004040505759796,422945697694177669444193359927065114341164582291551541773724031029,256319725251937743998359607,37192960029468036307001,249913038346299138246847887147439757373,3070293205454462146271476521022,167502525477800362327216208234809530433,6302382017585302532048015072396778664254506562282383644739,295011698492852656843921483,460619628919076135833966668,696981374102832883205835612903788915726415,302259940045597691345868883,20852614927453702359517551235602520,34683139858365310703706,302267467019820483630143580,3733780701214391954837116491890,2179007819572222628763344967798,26861594155954623846520,3109912127876189896508756793467,422945697694219586043508542432867593585911799425670099447806433565,256319134397610654163573022,3070244848421623515705372252448,3723878398533872701730917554465,2047287610133179675142859125244639843719462,85080896313483610685307660605618067752,2416739461273719753907621894443,3733773447659474267062068779308,696978715322273227600782983254887592302893,27156778182317086841135,20852832871399654295611243299313968,268409573888093161519683890,208703562655783283247874723706804443446,30507259808878185001849201125792057,11463955210074349357075638385281354374250109251,6302382017584767156253621109214039226610960926268138723652,93912810349237429443721534551108494735938664864072,20852832871399654295545258106132809,11463966107086756984969322943039960651551185226,478748793378407555699513675,287752387290192760381086028,51629113488060260156248975586171245807779946515089712292993411,9220178689008534070903992447934129688956752941377383569852,2545499727155761662119159404990,2545499734240176183113789086145,422945697694219586774660970521846785639678155791797965964237347290,769324605364008535230068419970525983948073331464608243,232516193321165902446204906660120324976043344040117464270097756423302384196095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 732905569779325995114030610485968998815410805709282123484132015034936192649764204937042044431026005850305609451579142564970847912372969423692998535131700488573642827444449187132482645018306872175632480255826970048832725551080115760046520051254120208480781819613178043316244318639213951543478540183523087543850162808404035652289266810695150684368789960125945418374056751717268377041863838686010324411600941039514855345942221304571250488055135405101525817243004535198352381707011986871935987932789341379050405934074999291281525426627737751775154050953897028344669866457630976129871794720701570682602826351622021290974961809349154949580696844719744989842768363168467391173278057694484055773905181837470184524988421473836236017280805554490604280534180450126410550411121864990121045964218894790187809135027839353061926223653368535710532150921010184857434994990820146121000564079879854647205193003101872039891305400888606634450276185983030199549822281722388295509866055659406130818665162460088636490439058422187003036142160628793912685159123541690300067392744150834596374252422735013946390894005841303807958826572815237803786016625311406105487620255256966390808026143480690794535945893760007481013621320857881290054864333043072799742941904191877293976236092404796344857584949688897898980523566531879225219050309270436952450253405953569923876334202074905676471506569842082541498656831256062991256853007581816196014655434444286802187031226727180654255228059067995489101894634744872813540864692960371454608813997537327743025909643653815473032428023530612595259742128765688931160909505949440561624787261375742126581386556001202361198518152796673196935325232113357885112120879018121962386716223730570134590115367254889590889665843786553818069787758732471055877707235337550560145531383865522923986247380269200600524699433074461264591758812755387019142376038906133889745486479887939310345183106323389726863032109854853223256471930173289001864575638651188292844873858916372516258442653139310231934512938964181712818703531617058455002892150445086294410697222589680952125886895805961734314278440029035075213467343361086189826492360138468368294941337474399314833223762950866732361987307529391139206206066391632903916863315215458556048412804555946096006902938240856634159918400741733840570323182610389316858118080783364230268366573942943050337012728669068232124684690934260648705846568266514631439174888721834115950055705107015294836583966509954925568671746759086834388948212991550066764867455313814973782567210570647022470140191445281804920818726498336787936369833591132777390296972773123109470496646876861728751618094257656730600800106512707977573073399007858455365449234519588825554403646403116847550216300589236287730436718598388295565575404182414628233908266716587693709335044415121087588341884985492718524163567473429491540805145797373276699837842954415075257026895081640313545621036345226653222691521848189277127315784855261983562936043688388552240309782985267103553139878847640261221214688286702641394131241853426604707841041306172227062764)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [304684876135376720401668629,94230649366,51629113488059529628573889689268448249805886111401568772200984,63810651965122397204138449283530168860,1049896470536797712518548265504,2476164203885642158507327035937,222468326869541567297985062,769333742380795123673880299990363683789148462215731751,2476109802223759500195002423848,93912810349218154745346724771373918697089762990634,18256337770557713761610021663283756,19797969280835569356268003460782638,3723878398533314149815147076143,30506447633161342506327810904562231,26714110365535969745502,2337456890013122228009368132192,3733781919438559667073521162849,264782796933714012697238118,295012731564508993519983323,2456291877425353621063954340572,2179001772729533281170834889437,268409573888093128766495454,769333742381100048579683509477744748901627678389639925,85080896313483610685307660606423374582,411048357058066173695499000,208709403989753979929430320979849419517,218840368692951995351571221,2228558066273847025726294825750,93912810349248066188463736736905405058011544951625,85080409565402373451361176314947869537,2179022327420179975438831590243,25151386309447765522154606459919204,85080896402689045958799755536240188262,227301668748563888372357991,28883300214535773545715035251448680,443691420259010822885677929,10170294133399294109311005329425288599973436267,680643163324250194075370870743721303120749,24015403004543045831202720606362478,13203092067130057774983161646336515643766774642,28484961778804815502196,24015571418791378763220315990956918,84416120135610193865603353880189967223,304682365432396758633716600,3842681951956134581177951198073,307092543226093552830651260,3763492480381300674281539541887,29856974723800044570495395517995904,244588337076039802588686110220977740673,680636517184281176642360187802761217317763,299846662153940440689712004,84415795537818699746357208496049625994,122302606976214152304122268360259017612,2337458098201018016701543390093,84415876746691321939933853713387920271,307100218566825491315858321,3109858921414632362678089489298,51629113488059528914873812774938533073405074133588145542699925,51629113488059529048754507216312562138435179681543030657948568,19148892559436573398894741836929945,4040787420632753455921579236251,5040523812854111893538100881640523157217614748,769333742381056497088447469434938870816489120697555871,3733781917667456045622029196192,2030447759089666167742744632225,769333742381012935628245087618293640452668863186934691,6302382017585124142419315501100236836832600652440085404580,295011108088942715088804773,85080896432399607344587011642351164327,275661947511497510402857896,696982703249649489134464017534816590240681,37045314008291889781675,2238421686427551918456736684972,295012731672674566862412717,51629113488059895003999548657450519785816061960806248275647407,2337507670653596706381431479217,3763604910925408868345193044914,3793195785555478722275456654259,20365995605281247586097345128963000,275662538654002191240338362,2931643918988356115240302418875,51629113488052951533025061145049000976143327204317023715859388,769333742380795126997031508222750801277761486407736255,2387033729982698209565729758144,36455018197933184129986,11463966107085620813504785954588923946871921603,34831632655242214120389,769333742380931251243130333247785393343545000919473094,35126023839124121131977,32764840562511371803595,307092986488422860904209356,2179001774795568621825156586445,914746799889189085788320324952080806714320,516713542176878468666013457419403722997683510306693115406431951831,696981374102832883206426034821534257519576,3109856503562993133419739552729,193451598171349688572156890,3783299521305176813237878627291,28042438110221288938461,27156489905753658498016,696978715159984189434856885181354175929315,227305653569578170133060580,227305653569584767202827237,2476166622032429292946103639015,6302382017585436374630830458785378912034343548725338381289,769333742381034713700052546233613723226385246410251242,168822178809387606603971444087015480300,1862070986719092325309359889390,14929656121781454110424799922887665,2337478651710892959462247537650,3733781917667420008022474759156,67797605706495997293460516603259198454,769333742380963921673992739319971280865442129173289975,33101942368427631102561061720890360,285334978570979689565920250,30587141469531504705757496295857147,22067737067318784428360186361945084,2297859734160186512993977932797,461828554846816746537982975]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13719710787296137139228950181670048929154544140050345652392523635722318693600354769821822484933622953648462836318252287224175566889801846448422722128413547029493566075189159173337434405566633961584788356297753383468473205446457380336045944760480735830688247886208606125424271754955270187246868267010522578490756139116020613831824669867482444541980968180285349254503866403667574969558515405358195208814628633653703468152516467489152619885971484206793504159076980899950431466582892670782715971178039126947285850397982194160749641431659162600529444636926720901744071916545902455815310526860716481204161282580346547726413346782673436004320669201843240562395661630599864884536605350002286570347151666349721734863932141251065206867637086649694363984878076138346116149821674819667831612243563325612902528653329162524496543558885641893934511160062513255261332021934184666330122277512990459127141170883670615100626483268106004160758839953071983301632658678240877824405126335268252609864709609807902732469390025184649810155555328475090587842067057510512761129147313011957782985967953223225693300871854719613355018066825388259295048213796223811823639852531399545182624030424594466820994421590079630482699705219760215420015028989237555186795468816554746238528898924116206685358038712302881465335747056110986680920408479103839538095364764742829209361685145985543261729083468442279599994774980759983429027107425539685910973799905195430647691899794929981535446208168082222951469654306246334922901795713740576150648633153618392100220814128813703327817020060032266591460808569788935185190890328961227688911072907879176230871698491903210754177275472171185406107734191313461637981369539988867013006125977796487171157446109830998682525567021065010440185828228780692061204948696764850405510840436158885140285382115949074439229749117833309001652920369424426375398001736973829943414795256716247055030025319784361925070213420622433685881722817561700905882317850043701991524450721668203670894912895653828402735151936278779670267349709343691471266370380438820239641933754086001908257097554522183635708504681307461167750070027788087329853514383774390497001184786469106418629547107753791927259358673957692995886755898561322817327930906334516978425369453365015777514729287658541643630308079414193646707672283156815722149884254294763826294797813313688180347531493411972255094041596023792589667997104230666463623867403388300285153700718378814317622789816311734900093614809554765183853831354862916848333258119149155253568286582862481740654256573740009344890468661606132444888936286135537018037061729094621662393679719289448017934950100707182790055667002333984509951622129437021034644967343269283925008824089786863134834329261632484308101374500851050944725988678795776159285685094364035690819911294172168412845025049760595410705545205834393383232762526896406298896894972499398769757205241800104776125648857272909781637908238938028678002546096074121300030229869681771214148861590018481325377609512478156405716760886554224187747288708362766759229174271218538206328647536217906731340374112843885223094032010782384985413337733601105575083189926409071484649890685034081795516395850822134909604024448848479224265643481242677603457812599401341570934967050378636146009242491936881642422151907171616797027707931508900298504996684929696374908113183050776)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856974740725743986936139279145984,2357324384901914691888170343425,123626479682905264308842688850356739075,304684728399169200084917254,2287990063768852693607158782984,35421784130496021437450,4209143638755366494642367699979,34481304692310739782954165007096844,29856964820279730287453196325002254,301058541308287839143500816,2278043023158189261682402892817,28883300220580402643788181124979730,93912810349238761105992749094352352822194886056979,6302382017584856473571285008182625766635749238293085494294,10304702164990592849198520632843292,454574999820996384031808542,167500902667128020416826783050263829537,273244834714925284021345314,3763492480676610735434146159651,301057360770741099560049700,10142373488557809100456557798530086,3763488853161210035830299434024,10304672454430092956116870290119721,769333742380996599416420279917459472528837000552455210,15416493386690639870343116580035630,17525824341162468728607610947968049,261155133526676654541413427,222466703393909317098970165,304676020545159103629892663,93912810349249396228161963430062626529006775606328,20446580490833233284810819918601275,74445774203715787254945616538280205372,25475914804104092455817591959493695,93912810349248066188463736736905495130004092361792,2387033729982806295956517428290,85080896432399606900892277393736375363,696982703330798934589699265315005591985220,30831778246471320627713809648098376,374785156793719442013101130,67798741600669224645452894423341997132,257528946742000473762339918,274454203490631046900325456,93912810349256704142195384369689215679688453037138,24339485792427016597706669793254484,10142413177601617588666006243122264,2822654423304230979103673424985,36602664199304428952668,295009779797257610433043550,422945697694207614518534162139007326339351855581655983729292811359,2337456890013122232409830595681,3466348180898894686956422929507,577178715886279451109385750502753301634149,270830820106540948193811559,276872497851704879334333599,696981374102832885625458337764288428252320,276871169560019785146932395,85080896402679367025142574303210151245,454574557099165003281636691,2387036148129485328603557600596,11463966107082294280437831432867293013085494733,93912810349238761105923399063086828078323867688398,769333742380795123673880200951533468315948606929640912,422945697694222582122534305507905234152263311851584027041628102098,3070244839271966386558696988116,9087618902005669670419954672147926,302264220284781517201022423,297429992944022646649232857,2003805897119490486601946643012169627082204,2773083621764548016475554323934,29856974740725743968868964479966688,769333742381100050572632839434772010159785516409757154,2248773312146818621128288048869790425095660,51629113488064279598158078302806715781265921937427805155565040,615300976753017211059428764651775691267570,3783451845220452324605416938998,285334093019179959473774071,26714002272539253153273,85080896432393562272676988942349213181,374785747035484401603124734,30830500685096632955841576960925183]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14385151413540012882812527241216056306026628289417791657510915104689029545169065120320623720465308212867786632789196369178692324583799032170459886373291133961180268776122890727272540963813282966381217579264951042421869124649623280129905313681432133511649160084528916703888071685834796723916346412360771518966405757106180697249990895701814674850809780271171691672972136192034670658921528047110848868831279985006795327846845759918507141479614557958805643455773272113528303086068705545352735614434243133785151908303198778494227450867370100456590128942442542307904576023919864753824404298244649229470652128213186961377018445203136759402092448676624843923061358494669862574472387812189757514617214134190331898811800196435814647449526526259615349306094271420710054532519844782194533500650220946866151068443586147439934106378217194508111993426193539909844991484187980067038156142539864897759906009547610593040758004330506754590313628944983856090890760297251718000904569976151895097753961442334234782290623781393101044822416906571431528668548466140103454528618736241839125996543205620188477442720825112298222948934479697400756700230106847389308459138325342239834880758428595892816320237234792436659606488061595539731400667396291371683587618291940558381807357542968414810212765784390413336961985583168823809919421018249908715704274260086023699179021234641602922449668717846068300701186422224742924485078933863060908999490185973902954961985987572244462600239769578463469400596840763733544124569216488802214297098078647551640454614500291795315939688434400636819216233360298511296629444431160098474293596192640087627300343567485796951342811106443193230589125576904018113813505458765976464367643968588599035730333435001304630108198885811479757524006916641157742560303196164060688136587955223195396640175842744195750143486823950450286454373096476286618021889410775307961135936981695938620095542367090795607229241412453424266165105569712158621833610054763809802565588964418226053108301717622662436351040192145654583207918572601550098309132338584743924400579958594393830695185439092948660387106799512558307237382881052854336545172994685306009390932893662894094419171694408636316681080728899781797779634873665870275207500968568878165216607917265755225572892958370551169940791549422798242640967705969784162134550056338480463547603611052280549472523698044729417958906836959754155073272952563495507368296709420981248958822576594244906404256746414662135974365400824593103254832443336842150795915784206557607406921554813268603708874005860057857770031969288164358974946762795604555919433945251740746350751009592296118115258577456876198519158682688619393629731158490824442783669084284308170582142122890033555530309243872849037144681368482724952782899456747964681441862887974496812509157087201866508445694823303399536795490315114126687954061229832950035705183923691664971871725856960808010839321439794463192600224842651615400088295267669036911705391426452544427799132246188712764274252147113391371484427292526496776307652680362663450023586093174952242334406257615515599936852031365264649328056479315598288791816538)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36158356792969037356545,36159653829664943250947,36159095574643086368263,295005647204103770776641032,295010370201167567222087177,6302382017584588750286715870927943842464854713984283188747,74445774203715786664649797383481400845,36749301299813494136335,10304702164990297935546492332056083,284125314881608709078588948,24014927624686742370886763183382038,2337449635720280714297320447511,257528356446190115056557592,85080896432399606901774991719746805276,357850307612056555664678430,227304768017763046341254688,3723878398533872664338930376226,67797524626382444011397843746247810596,3367337155682124784364033809958,769333742381034713700052546233613723226385246410710568,3070196483124643542324197760554,24015373314535170207209913720806956,10142403270453787094221273487941165,2416692306525116194132773707310,1911583752734730963988171497007,478752777568851908727479858,34388009943404070903347,2416692306082340262380816703028,33507511276721658901699567054593589,422945697694222581391426658583066920695078635582244440337643937334,13630789516704225927292148277976632,470294576908542163070754362,304677201389016578637831739,3644650234838800546445638770237,93912810349245407408230925113864691826986446659136,2268149173217337386396398394945,243021246520722781740604995,3109856503120181183866148920900,10385831803404314033131170755812946,25475914801685945668672159140978259,253908023169185270478725872963636600405,10304702158946406833337084407160406,1911609144309572031850236911191,299842088370339622551821912,411053226980487224038825563,34805813319476309814635624502435422,196735561181581219042491285537764318816,3723878398533818590357076352610,33797912333214169734756,3723878398533872664346716020326,253907698650631610280138872415893888619,1017715208382050300251315152331098527013199878228745840,4549776740750834836536948293493531763521232498,2060165573882382757501375618675,251485055405562098671296116,11463966107086756984969322943039960651551186549,3464771155511046854848521304185996597562722445932068327363928223129260,418008781993341117142552924326626742499252608819310494271593553664,232516856266275837833464727899935303345459389985116419152543024022385341407050,205712377374097511735704173332796835429092302663700096918227197784,93912810349218154745346716307417441868793339322210,232516856266313693879657156804086274792534683581015929150193784458704168722302,33797822254624552361856,276871759909884328860098433,276871759909884331276017538,769333742380991133628548763697683669991839033630007173,295005647150023189973278599,422945697694219586772653669332399752755683898684435110122211811319,2816396540559103076183009897856289070399958814469264730880944071044206132981997566,9367660472917798711599516465341213708137501866805527322623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2605436069782442604501403414927371453821561182008670404129343241779304459037288464153564148146428829139921476654365237981087233188631002447560229950702065145458036293280781264997782434031071706643793894014726010639043106932356862432602605197393654498062044783790482710958286530871216704487160538277708826322756526650565317133815708994498852538885370692401423467433281884050868241083030151232461572108721455616732706045562411697668981370520527873572130821693838333229716017685945676521526284329433720870077786931423722164026230928496906872874275706259181605660767902527837655218108949093582233846831729342421938822390020372018938950176393826331026407181965342401983878591753330397562718254752900005197429162560432895246131441577240730077429636295657670689579029518858324861682480195764437684260374332114221679045518234544192471197801995696072827733068633158898567305876825140632853843531876185524824530584283655154248146933212879539014282719670413600439135277075654598731434527316348093856792453979110911196437296126702966498475383447640946289393568662141539818893719489223596756155764638569028435759770492140708651698180730723946675681134596487121667309120738939386975683296412053837438991490530383819571627861489310683189939655016085953686725850421168418302217358951367531868890648785270401566750269011422181814068253089617841159050624190597810856776826679769836105533165604857866484566523819338752579212230780207932588723501170222085864663414507742712707141262557612021904197025782315102885458546114523768640190254385564056661478449308280126568501046610295122910790789383015742656188396239284919321282833476863942988415138111220318697653213311020135820111573083966267440417841197409027621352183427577185110338018874081795892006426025952329530207162526794102820349024490885139355869729516968045878314369313499517309825091395369941386591910667419520687821410984834683364826706775793241817537443724563728043570250752673699736287078512078548143318949663110912474796569555020660625188973153349204153939214597533344296537877856183254564637333280109942060260145355127608769135165903364777198574517631227322720366394559995659303000286441125802409281251622714952686883298696590199679592381320978552776705379615616802243063825226500332494384046916278894881481547369585953340134956965865868881346339484352796121333265655199942661175935928474802164860511366824684979360894901479865098551323780914623680896504671546971707419941144333664819018514071156298664822309371509420083493637130519242646106288708126671613102106019065646857318593427410265488603937349907687277846546677859750522600801067450013021616391937551386876117959991769361252301165166591604969632271498896924401829591230259964445327949510870328297837980822998589218729092616434790983484721500519275625811452308669195329680858003450500706494927119439419418631538267435167319891178846737275428636178037613459951670052002539844024268441474637485972706603392862080041469655676342227785311251833606188258666490797202632358062409308642965364041985542023730955617446113183925982)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6302382017585927050910907026552692228260191736777277841472,625363248862177752031207093051114491096197287082891502167722696780,2931567749578026543114636861523,222468326869541575619485780,11463966107086756984969322943039960651551121494,299840317068524611945898071,304676020346983128644853849,307093871986212386994331739,227305210955804590183981148,227305210955804592599900253,2495963991697106281476292223074,37191897052389272592484,1911606725867474862646596968550,247857539806734889492553832,162181069700055300785376177381485387883,227305210955813386277003372,1862054061462415769924861599855,37192960029470452228209,78432889818080562102233055728447398003,51629113488058798163995250315579352813784205160707426246336628,307104349556640688754139255,680645826161727554313344410589044968661112,307104349916928658944434297,26861720371111921393786,29518339688731844583549,51652612997558112591998,93912810349218154745346704217716487827139452346497,31436639006588096061572,769333742381056495760111899678628448227511848009638023,769333742380795123673880200951533468153808025228025992,27156868263103848161417,442483380261466868974723210,459410703171512495842435211,276876482798848542256013452,454574999820961199659196557,264782501767774642820325518,459410555597586292834476175,11463966107085945579646452238391784073486835856,233347625940143951204360337,302264662988605082016063634,243019918301084286475346072,454574999820965605759787161,251485055405562098671165594,411053227052551430178742429,2951402603913293970901254086814,2456363213789078203247221776543,2931588307957733810748174934176,4209143639198070324804252410017,3525793483957514632296224039074,1881896165367509749794790809763,3525804362518949643505245528230,1109328479248702872074074792103,3367348035571725408464978878632,3783298311641415384663353434281,4248756508725117450018513264810,3763488853161210071018967539884,93912810349242081741726590006808393613231437258925,10304702164988674459868046803378350,8600633083084024112648552952438959,10304702164991035805239073043882160,29856964834787577992600490628915377,10304702164991478743359784409112755,20608176124192823071773857920721076,10304672454430092956103678298136757,15091123008167146522075523541246134,9087618921352024811390322480586935,10304702164991035931339861804753080,85080896363065285472934564519535354041,83086567492511346599498405828904493242,85080409565416877166995646704291881147,85080409565427757499354152972433268924,70456386216586847059251190246918004925,83085512351595613066579389929799950526,252580904514281318110729845164036497599,555392668548685893131951695983097139044544,15612209517943605191394862202922440310777487556,15612209523925131172426983630989572082039038149,128617809089700860333219428829049656055407378112714,124232813523199499542396869181042300533244967461067,63075383566513484944581720876392056029989186905497731722256589,276871612173769171545465038,2773168248785530329362929557711,19797493857452180447151076344537299,422945697694129774939188818011528593999590152566740269382066905300,226095842306254599969644757,2268126203183844676891448123606,29856974723800044516414816594993367,51629113488060991130075098339929810700384828329392517761409241,3783299521305122785448399151322,249913362567718171992340805548128903387,18012899311112706976300097765581043,229719520423813146037166336,374789290035334453138759947,422945697694129774938921176397385892671694627785235039973336555793,31073919309692027308583129391079699,3109858921414614328486222700820,422945697694141747560691008525773131793639182430044180475992482071,229723652998932800272769304,6302382017585302521142362682796272144271801127394406342939,24340129601038615233457584094716190,85080734133499024582000645545273893152,577748412356550435810774641731773496124248493688955179,696982703574088819461061451322748981092652,696982703574088819461061451322750323269933,10142403264408420504685349713518898,3109912123743038353487761842483,3109912127876279968501304205620,1128483882054815427291976250097356114758292156196823367,3773395998924552176819246735688,3783433712218764044866278072649,193451598099274489729491274,769333742380991156227534221109656643361167856803979595,162184314905402554967696391214505009486,3070244840157428127491186434383,307104350925728376260305233,220049293773888312896594259,253902993706008952314042989545632244053,769333742380936688449354605989179958960296915128951127,272038565226472660842094936,29517817299764519412057,9317956058027188911091680408669123405163299161895594729818,93912810349249396228191718722884132920555094319451,374784418923954293264589150,430393531643407235837731168,1862074615858022673997233529186,19797890041790804217986280237179237,14929596692195906993150097472233831,93912810349218154745346704217716487831533473898856,210375526448060995361055082,299849024147871589878767981,51629113488059529628573889689268448249805886165464555509948783,6302382017585302510253326941326241313443813689579434287473,2337464144601003531920529039730,4090296559280673508740310442355,374785747035486605189783925,10385851610443466391306522017341817,295010370147117765495497082,461828554846755158048350588,3464771155510948778135831856210082240754789670255903184193669881340287,2416716486369800167415628996992,691528875508913310793031386910261880496516,1822466577016127052733388956037,51629113488052585666950333390809264463785311440314978019844488,253901135869125508853244299,475121129304775871720661388,769333742380904021342130195897896400817598092941861262,680641838234351290371258073467804696748431,10385851611655196043942966307627408,3783299521305050719057461846418,1842265156787323341012868407699,3109892780929924519420967068052,265992165457110434103042454,36602663981590121456024,10142324031407546594694035724640667,24421288964529243791253746905588131,422945697694195635684311745001368999662482328417011623930215408038,229721881895328943919571367,3763492480381246611295070233000,3763488851832612105955277447593,227304768017760847318000042,379621450331966117467988395,2387025266911683102404143882668,276871169560024181851693485,24502408684908899866776931010027951,18199259295180862886298241711057086235334222258,2337458098201018027696659276212,51629113488064279598168991267248377227812191906424940702933429,295005647258153567937765814,6302382017585614824152551381948274276078209598184039129528,2387033729982698209564119114169,769333742380795123673880290086843369506126058798326202,2047307549526969251736977843374402010096059,32322569069099636367804,2387033729982662174168150745534,34481364113432920647118142201962944,422945697694222576274252818805283196804136145242544471440797934017,307100808070002313457344963,290175846847588086878773700,290175847388020042164216262,20203696714369596246749858442813897,116070898748993955215155659,150905753736704127701821282953430936052896224911826,17663899846303076964073697593491385225784402388,3773394791769709966293831426522,3464771155510752475017603950128749619579236756340144234005196274016733,84416120086088964778120943507185508831,3773347633478556918628401553888,51629113488058798476205687082773292834530109187860692998693345,310730685662861825823220194,227305653569578170133160419,494463942418609938515960292,33650122190237037896166,85080896313483610685433767993596617191,10385851605610567035968202602881513,2466209907653701441177980412401,6179767399768426452036459902722801332939541668475493523967]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3256922763398652049099082247202995750549216374409896929744761484710340092658643381064579013627702134149652482695498889904085982071113448778705630506551563248486834497070692981301014281287686328141908804260486180600926927706361934106159739819655221403504363483296364853714802205352442574827409318755842909500113341526153988008859624622846134893596404209691833805099628588865415937885288517400882617706785054237993528518805148261954244214345494799400552477507894177189250603213333541782790669811807620452488119231300135774310653899271576803822496048310692949214187740448985990808488796650323642883590995983389235409589553747273145196300612081803396213901466061096231508258729275333188325062239319594975893090209881708359357876082645994186197142808739986052543122953728500609552683640135109801295780768738879742212757579794275913198049528511765020704557844332568891962224321709016675417066297113083012005067264601455726838627663755513207328284041811770615064277205490111771811836073838104946135686768457871283768902318283518756103144560687731375215831227239525410364456975501022738565877574449626012693673357978151081891129800761608380869041716463747855382006738307767844103805068564159564093409929476253889473244375481427378150752936046426896020218141499795800708350707854724695282264353578403086545784020175952248457352109874175261287837204792164858152954203722658310322433857087588825314470864917301611313704477112198157263138980180811143658973241206692353775544858933757690093305604597155357513999298737539696348976635759999256357917724200582095776815317948351039633241943153996226588163782543002859316356217304334882288981596518522174712618144670104034141269350628799808763730544611147683801845610777477471588858257114610378763169043743875676328280791314282338520093643946542683525030837202236852861177556545922975902757313671068288245610278870755883530060588769125462757003278392217830103894870548486035725583366485318299678248534258610656248449610321467476707018725534803807070948619427024450063678691206122885240236679619167125495467152362086137936476092030843020570745562387208045557421714213589984805879629331044533369317890766142545945910540969924351959734494873167813397861787541444429266315213272550606628541329122538471347060460073472031975724075887611161794971314588192120717118779846878211009759975543123297771813111782595335206536202202040932679218610100586490685838000320812213347622964547450557048619435486844266323497027037721668183662148772810827963770769245531211579022901847389735886712028103972625954183396625557793340641822739260274140376395340734586010541237449980262741808828754181269431595407840625657726047467336690019654368977336534302637143824324326267502206110834606507786619390677532621625615140848551537095192164934676655384464442678991171398214393816976973713697098377290227658755583485653809399325859251126471056977093226006940997428351425159966539274429047844356964074050556867331326630120970321433787712493285434971885336283813794008421156902893072091162789552369055939554956676325411358989748048074979794850472372035171947705125037339150609574605488431850456245967072113735596863267497816476616792407614827961647151980608920555258678257402368112156952392327973409962264641013750893560065116572235730640632904765322107766905837484100671020577037392484663949977325620456594085456076475313602694489503006715580429690154388661709347011925551359795766268431850436898900035706900832018951179383471531411865707076828683621549270603901374106608901010072005032184321360636460260941815283958738611971699216899640024316)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [696982703330798950301011905231397888139795,93912810349255376861310915359599784373046631080468,25151445730569651220407800007074325,275661800874408003436159511,1911606725424771032469948113432,3080149578991026780494838080025,274510732585297806310147881850239230490,30587141486457203185341765692727836,257529684737870812538511901,483584496656866072398340638,2416692307115520097479606182431,276871759909884336914473535,93912810349218154745346704217716487811741723763264,2416716485631804297076852040257,2030448969196167534465169662531,2030447760270347919835995939399,1257898212318245725861173305929,233350430349677100989063754,3842681952546502449131768652363,93912810349238761105992723705286809373718218515020,1911609144309427916661892883022,1399409925180944126030008755861230243390231,227304768089831635495461656,3723878398533368230394339828505,3763488853161210035821708485402,6302382017583473696697223492870980858506138097132717318944,3070273854377098878590574175055,1911609144309518004047871517632,93912810349218155151004822781982953637113223291885,127827493559366397656492364245237390807494601892451205612979014922527690409621131694023675,211384718071198005333253325431873230666499125643699389355513263951490011928484942641996799]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 25053357082860905610322571284674385821849569258226445612740079975628933276251115878911857725808005194310795600455541769195989028882858400340668831026456353104541199035495176008803567203008326304764282991399970893442042095928429055185764545291515594454488258448626503331021017381153359129908665495438556118837484033781019819069623914806324191802461334547664905319945830671453633173984994917479621085233470613277302205451108406501455067539042334820055139092343209590120792799384363698574946982279200387552510996826540973667564727146229522726122297573523309124897365309394637836102804378388127449972411459217360787203560790481582819152303369764282078776527209391838167994589546201720916129229664907975100066005540105097016858064289693073950226957100920414272125057131398700854590916392894354482842809164049799137944281130442007973862275939234633128100288741092862987693669063397584042281301913465869723470562956714362381422524505124207829237361620404371272804124586002492068427272227991994582312237619341403318909735008602162789567907169909396546530286501329900659641364870521895341774812047280745163339478046392835758365970359470041874494229654614597572940099252936235982107857221012700464711086446816823298375377419509085170569397033678387798335270872742369454648495106117055891608639224601802546781786336461462581268674552424058309003445653835269685853439881542954333472245324285407965992032813527245185772646899324166573722179206101348226324720797031523337526698613133642784236387524939134754855801640101692480484437004367820668277211728956696494330361173637401046532512028281416790984302701536737773370808055429023951460713825979226476300709296742181003881054465349413240682736498760931456459801616994732084283051064496666990110553680625780235138352601987042872335949482904966514973642512973958218924888374358963485781020934325306493294160075425851302476280776057920268918087472338512821881707861982210215082505150720835347330394730539532082176270864438694846129881452303871119890828798090047365395344358756553528411897838150663233936811512517430910035924215150241904272133815989476610667929999151025114304147186779846333111583974564608485734633153151912153797714582349830956707669669980722650770663425368060913384905225936981598914129703950040068980983707356912863215084028072647919147094866218974042354128028013213951225632605309463885682929067028095243568435678043867832353005132087718215311244634785195792899869820687224800888711852893570759711891346401196219148653038906378187509411307875758667348945080792609667779889829100475984518767463289934347631545953338503769114446166374215892031211738792352927671175137575071664533411126440065908852620650928820148501279789841725027536651434127662553370406004139644673892399059190462072043190346618166228332277892589088134813077363650404722180651456984804035498940688812823503134130709624359217087559508555457041114639105295239917432697721524232197999000965969761074402294763420183039485)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [257528946850100063522169891,1257898213499792219662293148709,459410260377623521054336068,10142403199118751949583155377513601,1312281686647163645173389932564476605834370,22067737067318341706502417332708483,295005499630151179220690057,3464771155511071392745608778259318805927300508024720984982351111202059,24015571418791378817263515009688844,473913089847716669783811341,769333742380795123673880200951533468207862217751864590,265991427082939928335197457,17850382522200336675386873988293906,2179001772729515266772325410067,85080896392761338715454327031082394901,93912810349245407408230925113864691800597629642007,224886916450593578097124633,17850382531872038398223483368842525,696982702600533162111968560114199327712546,769333742380795123673880309897510775531054343903192357,220051213172135061398168871,4090275999424091667344141690154,3070244840157428127488770417963,307093872184388361979372845,1279386420631616578813421640221403631226705258133971672745090203517508584485945052101138425139,227301668748550692083180852,29856974723799454220641849069544758,3723878398533872686337485448504,3070237586159788581946303751481,3476289180570295207458482758970,691528879971449522330355999681588249732411,1916655063575693999298098441904903649043773,139579116047406914187329197901857014482057622168900,374793864827864733374981446,7009756077467635146284328052699491095829109479145458136288658957655694478087807519500200068209390331366417745,24015403058946036005546125238117715,3525789855851890215112350803286,24015403058946036131662312263230807,3783299521305122741461758977371,85080896402679366139698865363563619676,1560497385365775658718467145221897817451828851104971440258954861614499259456006393987187549539,183032922590832658839986958623980929329738086414822526918652812661055690610307221060625767,4209143639198070324807473800552,422945697694111816006801654251692045446666577824488919342768072043,3723878398533530359980925166956,28883349732136901950712539292804465,1109328481019049873395005072754,769333742381018374162886069677279314720491029182162293,422945697694054944228212787495704341855028999647067399465180734838,28042221911050895467896,85080409565427757056632295203404031353,1257893376614985299336512185728,3733773447216752409292234335617,284124281611710407660217731,3783433712218764044851245458820,422945697694054942035915610226231970901336703858387969853299500421,1176403966639049064511835935899949057997362639650563462,1164431345226034307805911349750337267500341240258504071,1200349209465078577923685108199172638991405438434682248,1212321830878093334629609694348784429488426837826741641,1221301296937854402159053133960993273658387929057600906,1185383432698810132041279375512157902167323730881422731,1200349209465078577923685108199172640288600480121496972,1164431345226034307805911349750337268797536281945318797,1176403966639049064511835935899949059294557681337378190,1224294452291108091335534280498396219985448237218801039,1188376588052063821217760522049560848494384039042622864,156175100174757883155935258816089310446494916974658692772963693429151152021913202707277201,422945697694054942035915610226232295459504444132542732164797703570,51629113488043816166493604763944431450847499039728723620734355,6302382017583473653136426362786185479839494310059761182100,422945697694054942035915610226232295578361196490306901097457067414,3464771155509698085158220678973292304974653729018469559782309235926424,3464771155509698085158220678973307593611921194332288794442395830920601,189004444547013313915225868905887908125085816325226665218193287391634159706136581675034011,307601120441927079540574045073129404522052610947942714104885798782062098064796,45059183765727913707194121697424825717048464599252838213318413767880091037,43733697987837452501689317900671505574978282820005688232163472171256948126,2387033736918908172859996251551,1862070986719092312114951923104,1904778086533533863130742319936183743615851375071088624653920464888557636781647266,2337449635572706761707644036515,28558900526089675608294316799993253,3464771155509698085158220678973308923002057408996719759026613213406637,249913038346299138246847887142071051694,3723877189607782855722345997743,3464771155510752475017603950128749619579187230276092081491796086105522,76738893509677290819089800694742361310918636844209347266651582,189998847571131066856036419156373362249231097362472621699543863595703752919348180940957127,295006385145924310243321288,1747912155219234608862511809859640385017286235640110686541510817045197634089204763831124043210,290168910709783553533027788,51629113488058797048898100026314530696802955003081067078362573,1285026526745352764367139456659619329648080,2337464143567985852795798988241,1802649865276115912289163093458,19797543379889602768805351981327830,299840317266700586930939352,232516856266300526628856587066078204819405015077498008926609476638463725020642,24015492194255641885658020816922083,299840463885652532904371684,295005647258153567938291173,218841106670827722264290791,19797543379889455050746396897715688,10385792183279755500077183667578345,411048357058066157857318379,30507002271410832065039536137479660,229719520423821942127830509,3464771155509698085158220678973292305623750240531213967111904200697327,24015492194255642137883793501070832,227304768017763045266859505,2337458097758224101338476226034,2476177510334664025948669978099,3464771155509698085158220678973292306840764192173892644241222712567284,2109703727635435256167126377979,6302382017585346975623465912223709287748419692365988636156,28383405305944085280757080492831945226062557263609243321837647931854726655]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 22553236037013154894465948311099262946997317090160730169492970611334179200523510430014837355867477400017543640697458798517764858252906450491283092247099315937593078513852943261362602902017234192735682149197067260534555407251775602390443104767433428178830407643305887886808634013396100429935057246260689406172445888912715740977748872712700997998785700556170390858529624556967457926152026033590055721965594556674432716340438943199087267290682364246365567365946962361949744604990428948864482733986044707521910177514152622836114029292425827299553708479842328010963563845125528715577396648505230571892603012484720438505582467615981315485531998339559818610389375518962239698931724720743023935979493914991961619469036681752468381122008208036371965028871270061537037287222066472662809844366579938950413853357918743544842823562483478398426104894604597625717951070333753973897177850831269360766701435678067768941640796717012641403864750196121995353813707446309017281694351512578128054184177517912285768487678410120608202589506955567757426241882636373255983190012348970895090005763914094272738278536486295192202505129067241313960606237403693098015300881481371862220412401310585588527084516627494506670304632236358631780330420901028604160340600351370480363077078352688073705615155985545006963820920855978712073234343341601953148795968995996606491089126175568529094354230689974877041901284168066518546788955327629666412617993475441659695816976233258626131966869695691525032384645335148196273047665500163457730810263328622909065543261503834365643448943948532320455706537750366872638619814587736189708638497837655587913392829101127611048309380979919172463287237696058688453615038387504978452046019996426624237293424844374274755150344627769566984484818986458438868527654192129454331789789418629735554898204981640296766710382453115366441746985097692528212581074501577899880372240102918039145517978708218324686344548017072778474990381180369481224188629436155258969005692371056503422402383422510752487497747050971907709599267545903591737088266836201957214240786608745903751598924899945432793536639581012183153804913326698154094781463885902200482366797464939990974982993525553708854466541823764599194295975354230454802112027911279290066997813681662960978151034919374708571077568342097985970288587404307561370355284438807877638552318847067341889329401106633665418295370307847769336239305628381299812284501134131317521700285866732008349592173919746813962093208380606731252241199602569973797812731229650219726163983816542350666213453365025624171069198568249024379129419119512750953288658122726588223042807100388503072485229204979439828800058806988209751729093133272044425865553548252720707805977196905499244354353497723810615032122159474924205333997465115971926423580032582281880183892615876626803924968706295823322348200695879072605694366323707146436079495027702812218507287353511739111855204790233554410308250561607655209254087145704138104695776327840273487983988446631517193628638215648361571532031993208960772527743826289870871077832222552959731628194711102063296300596596529494969225379800945969118971253901611140932100324839928879858411663497606633756136579550054245226317369154923370369508897538441247237032711871956932284601527858117917697984603260442599412919048450734399510216326131786421144013584)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [461842574390338143584495104,2337478651710892959462247147010,232516856266293938383619793068040052158272366058214574303496506100435407480323,137391859508299134274651705081689529907393247028742,760343313274634548850802142932993421293623299123455496,1911606726310214734813867058698,28383405305946897471293565608250263303944126667320262561017775258729883153,6302382017584767156253621109214039226463350938283299743252,6302382017584856511682910103327733674533705270652198921750,51629113488064279955008113104878618902262147604085475751405089,229721881895199168527574563,1236242590072362033366382571112953186400325769807603241,31732093114755835897386,411052931922660649335399979,6302382017585257968652625971377379296349380718180713047597,1099414072108212923514513237552,2085376634133427448864734889298414429513280,696982703330749432706229756585634296473154,3070215825937757376390993782340,513810151120622790387410501,31879288760580645824072,307601120441927079540574045073129404522049952410821503440238822180981494195787,422945697694054942035915610226231970505149947235980490517619287629,2456363207295680167516313986639,85080734143412214383964900943617304145,93912810349245407002305421173699624311376526845522,299839283294045014465422931,37192960000856573126229,51629113488053681793200109639480827580927675511746472731354712,1911609143719132115099280385625,51629113488043816434108006286989256379134350421687570180220507,3464771155510752585779333839610923142344206485637851073438867158935135,30587141479201287606885084151326305,4129922732009881355041240917609,257528946742000473761556074,6917767509678417121901326948711150873296657379326536010925141827345921174727705323584627062350943278644536955,19148892559435539876753087092663932,414715362373537633987992577438925103469918496318405279451506845323,422945697694225571621858561161909450649382570650997039876574586511,13203282627913908372431391477318421614237034130,2416677798529620899475105621652,233350725497602075847042709,233350430349677102063462039,37767507208925609188441095231647710891267475058301415850714786,2337507670653596743769121793699,1197918893760694118541687762760823757022886,51629113488043816255702044698987640361096867611527345174914730,2456330566888990515666221803182,26714002281350650701487,422945697694165704495663952047301407265319448342329845223769974448,3990495052435988909197492269232551673444842855958947958444300552644289,28558900509164714169720502517016259,696973397598874853084086703286658026481350,29856974723800044570495393638950599,10883787349875775530180547668575841328151340747,754357002568159860206240524654922191290916169029199565,1904778086532900286283312742622883781193317104426560172080585241835207144591533788,28383405305946696849389987505121613464975224530202093985785654664713414366,769333742380931251243130283728973715445023472144525023,20447085566742779805429023159232224,20447085561906633660997556066199266,19797474050411551790983690829244133,222469064811362123680360166,769333742381072801396285250567005718049404568933639916,10884048711990525392935284611381351379874359026,769333742381100048579683509477744748901627678388004596,229721881895335532666103542,29856945013239101721368796059969271,991022561644453062939073935470655010285305,422945697694054942035915610226232295459504444132470696566629934842,3464771155509698085158220678973307593368443141359829647493482483885820,1822452069758609631605758142205,2337464144601003520923533879038,3763488853161210035821440050943,12332715314162286802272137536874240,164843419864744179853863984487920576257,3763492480381408787072150284034,422945697694207612691567716462695516268001338854897546296702478090,1188376588052063821217760522049560848944816569547106060,696981374102783361978372254567058719942414,51629113488043816523310987080219213983993092810102148593493781,3763604910482632965180806801175,28383405305944084275338225979543656884342876624879967658076523022745020186,13827463931362977752884127466519889262379869979,51629113488060990907176549341489250072035865738711893702879004,28383405305944085158076611798288512734147662591931220140353772897138288419,1904778086533641780266972904724891530132734606246267718336992471893093958628615992,170826406882505968727823321627068639033,422945697694219586774571571533757018701320734268012409050596583237,15603942084877519145232897987566663936267653575888182148085693869858941542796274575212,942936749925456799483833129413025721303803449430517630,2079934112619932703194905926275890266449791,11463966107086756984969322942913835670849955775,3464771155511046854857290313982758760455204773560487638499548571903994,57422931026569185797957458480891652483431860630787309919114265042902913580007994062099611311208904877128194926591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 57792398277022187258099609026962773068269179313392965218768761166594324257244891465999498813035513484322813275263371479261730953029646908844799301765092172382998011074985522553654915645455179070121098359777719823764670294927061581551432467578214308995645323096793043150133232588299993265637051765596274437106180270894584584288596678202250552330360465688121767656403517280142433071704083290084593250070258339523791104840410059791751269650629059176033954308945522022262073066108360340113691950240699507590813084793098774385696981489203406249418536537826436761791962662515195792611476591518750945159776652691004856665198202528079832010733911590336116760016757186173000788777886777570802561573971298675684159925019494919938479351450504914075779173694149745727033360958930863777240686015870378231621288070490294318942809732218651527595046402596199480376449362359039908179332602850008152438369493949786873219719403236064900184567463614562510984155538357580357376887114946230730855307135176556557271793647509838149544446243978618249478322651834020485885358351301675863424848695997948854598961019977676072767649742364548135616244253484322056014338148938993263131207397267906605774835616033877004584275464503840968844271536565296619040914901394947642637513677811746339183493169402836135872662674227505086844130654208150779646130062881116128952514505394251289914578379244303510657591806169750532021069978422926978930331694799817780358908915740771209008338508457304197709264794786981188385619197414354306405305076798719278972820680395777808146874260138595886440588600481189862660277550221175431007274767289469326863340941094180799190468728289040302370570608269390838629520218248305587841357282441068074299513725438816121859267429434639885707842853073390842550504540925200194670191210602456947115862208818784565556785125749175756871758910562879297684357597771528604861706340789956963378143396511892933524384274073428945919791996632213545369535579576819996215286631123979096819724203206116993883312294914870790162262760419451879396611434079303419383501348965180251652925578158874956367166454639322730072051974017371102255708914086753192214955683865670175295944975667976303309629515696684669579950175812216889920527485081477745507062581283756083276713152578035584641914135214066857661687121710172318508097798221395880123621686612421407558845838527326173179998669659772110975199600615160007473595157957149523456526641816506458175589040351400683743742647642894105099913123212418490092897163633897403906225033811401154835054870459963228304872847518135778799788041118533637216884672808562330755080069553029922096651781839259932924720000112121065342688211195123883771995501216220418206092972107636058586273964737530465493761686034802831434036888025623489247146294673885565701605004858990413358999138459369269360074498424904213999261629604471345487974294713122743872494574774260200600922527469766125060962587110654601229227848847987392991446005147404915238677360044070353803274601883970294465807560556832377804371610583160954918323108959508474670911603696169257449921019581037245199207575034007328230729499015445420906920980636381734366950483350611112692099682192098231794)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [70273907758992551989013879524280732275759890095539388717772555434648328134312181922412790216055859242,51629113488063914401192818790417295105087828152113599629273204,769333742381094610708682959746721416694401358134945909,470418571287035069731725828800428892415483315314445796643608416265940514802031918523364290899140500051455000961394819,5122906580903743532955488043322165820860764931667849659839388352325768,232516856266313693880245635089586256000196250221355634075005170216861832030384,1904778086533641780266972242653890609153607681813345354340024502867493610436929754,422945697694054944228212787503015744918477001625516827810540562655,296213539555637529967962336,577745489576272340277573104048759171016128374550866155,6302382017585391577117851144324321368596671556935659759865,3464771155510752582773023901158265714617634593741604021039278918117626,28383405305946495834990922252146759765648956375369100127906623719437314390,6302382017583473680359682115489537253852518121170568096087,422945697694219586774571571531098481500878279296294993535629306288,3464771155509698103117519155224704982453263522746732879975139446499781,232516856266313693880245635089586256000196250221355634074267156217778289748473,1050916911169639822449024360703151961811455]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 136040562666752927145558176942536867992168295934043043282531579035726253679937243727973182185724035360524698907721109816521126478416581855104063566601708464300921398389550603003066232712805566668546997695721195328458111597850560217339520122495746677272530425984206761509986834367332951667618280773891311680514657199578728589004149971617039322439037152076296077239536535723095059355373444359915231044302757694540614295704817733637093558633573475038557715877798507745662312063455140471788160987758138500132488689846725962181961145756359522077669804580622413209587917924355764097074873404637594411016377195227271088215860938259541942537670629700593287133000672019650611337790141289145601732461024518891677662123594978763890402847035656136083772392475213938961087411133462883322837943864437573036448950280407181625624679977853813502094719173419412616387706390150255336052482972331757381919171385487339845735903761845097606041158989495662733585274703025837425574138680140006179296227886126496897613260476492207284868362059642215174227573020481857317364926848916777828543910778704571224741129124687865078405902713252618973932235839421747510257693945808963110677877451320091215947705472408304362481867712695892211359846883986167279137340434222417175684665069359866318146973026606972562300261349010492021199132536057090920042654821524811932575159228684421379448297914219547779586123310135802987411558010608614615129633996130923270046968961786546419543818734759144097145326487588097611855132314831475699383315101961235964544928021303652391985043365331433141772233708643555501728982397304058900560412547382397293590364189354152066763354469055898794866254816618672317145094758656663747511023758849209980129771688557940162652632940175801127808290835019451461305811645886084712126708099710501408137279244710578775027469778596018597561894588800875643590037638698395615423731572049560389911109576317308495526104371087348941831739610481999509096523999191819501805841132826377356727771488499752650143075227970316579809169688490680637459422496432537131977421503402551275662319491328408645837396575694885658919910799285786742252496356189445289613285196261530337543077849559947420605455069252173119765261630410795970651224822364163735282587028015015469882929584372490444511498339039121356094077748194076079404304090769031275063576616653648670835110917934842393336888646157175298184409240508514453042826067499267043813166643766352072685910318380220501103840214022074597378857009372797272368027322642128366536450045600668288572287594872167923921578897675530656010907714453843706890836368537227721774568889026876265262146500573693968000577931087745068802083436315646733751997359706785532456746990172255682989868174504857118269680891402049515213515620301192257490682556614088461938772523805902881450345394455772558453535249825803068971232436030027676019892202)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6302382017585927050926857762502111218882611374083878202077,6302382017585302548364952036471349222965083200423914253022,470400082458814224495236197625098889031967452479803678517781269590834683594901752340480422357756744343196908847835918,23253223081913227717853593010036614797657589462118089497499189548207525283314960739101,2297547567324619540383126286022395299256993008707749941653657318901432449613212449,12282972619372470895660349641274298143303638597694779158283402431317762398096037600506608896650023,19797969284462789104573518252223272,3464771155511071386758567187047136042261141510356652905382850689444650,769333742380795126997031508238468903112211911491660588,499319274798391648000387885,2248670961509874850176664857702510758210358,85080896402679373814301015759250828098,93912810349255377510348022676453310018943481457476,285334978318753916881775429,20203191563498827040223631745755978,6302382017585570217197030495246473540006432231130750266194,680645826161727560357973508662190842194771,18421450109367996951436727599666511014476196693,8609045998098420575199168276534307601166084958,233349839945800144047221600,20447135079508205076208552031169418,20447135084344351220640016974556043,6302382017585570217197030495246473540744338086651854629852,233350430457776687796890589,83085918386070918423489461105858227169,20447135090388537452742413626780646,20609394367217750816133991637134315,6302382017585971396493012534867897241443349605184880192496,2466209907653701449974073437169,3644649027684030510063299111922,6106144742928893819157460831389320435384367753699913378808,28383405305935446713616143802149210562350984005608505373376579608355482617,51629113488043816523343658176750412186750851109316387483560954,8296661307512696036942025531428306535106522107,165504545357517915564475334795529497599]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 220047309971811970036211256948536020181581202472584240359189576137513724677721429442820978890130342658772144686624007370870890511636517732038048145216470519220282534331695308978631159984985888309149477348269574116736839344797315435049839723351491402966773428304923346382726066831821897798282850749469153157124756256212410802029285647913859439416406016085663487092601265019343064679903280153867209216940606826511115647897781817630707480189340857223934331066983387247195728900672800861452573785967578260364029789801120820040160492861063448877875827677621765364904506043498353720992915437785579347623964120878516776825657352583126904237969222280095811229548944482013590385889343799543369445183775639240346652981337537493680175119342458539980447093426847912837679468362972533954752102910469536193650203232151575966547154995447559610436457592251390152354625671896786225643137000081098394193760949161938513853829813604887756960185804545658369597440198577651945424717993131742042418604490770613929701144786088128101334853387115430101194551045896774879604057120558075764755887552206290524662829335615390381420676941768535415346286085291083928026689936355719381142482693284091460922560744038420009021316325711839269545621994713577862063176192519207878022531701463220289907140679598984377286101415315584713889162886336448030544963150335516768971901760230680089518161997206738279234686766298126376036069512344042739996596509171905206703766721351800095335366052460174319204908431249645705195855311094694735000183925265666775258831715201261062468883047675572791990338188130754577219743403130918885398074506756533053310897291785344929000375277149525497786211344709578826609361353145142943376714516074994795601640947742984385813092019951467444618779089448505233299834466138401609996229069642984975805385200844084498378813285911200408255301094120606867930348913619054417459855594813444067875344037713084721093925215127419116560283017674675456763436584436925663902783502773489911433379632447437950523228990982052784439332439238443464196425604836031156524800891636027267767808755475191139842037720885016055575327593721236587534564958565217746373807460035250598962306562009996146000243356912983952073569106615267852699551696644432845212114022064355502980503214253688917835892194674151548110337030744732988896401548319168213968519074494110872842736318743892959077124625748303957952174898153137026956017545492264203894106479056804528656248844802927096755195329480401977749227885377679807156890339128665792597547277181787877415909472975823751139955182476854600772382126283455292418785596120169149574496159598812665913245018069827950589227628046501204731638423776848606484840964304032760982137541518724874877954432493246891098645599543364379747286742837548449357859960331127669927288470019281379027562590078136359476254945063499076630538460884114434250746770011184906560767196377553981782753999498613866563674664078376)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [9220421119245622115292469123201756593450967826067097201699,74445773698568544591579645105014910178,11463966107086107908247923651736479841941105907,24015492136224988880823779756387573,85080734143402544896157597950016793846,24016026984352613296048561921240315,6302382017585971630634531042823085422517812736502417632512,10385851600766894692003453246680323,11062182410460683288617198563614009149124750600,19797454239742965012289706416418060,67798417171256920748978227516539088142,30506011848044368562140501685611791,422945697694222579564549617365948281837818743754063819737500921104,19960307762851802840660115499068690,30992789678531565876379096182631699,4107749086650346775,769333742380795123673880230665721483807853070283648280,51629113488059527799727655179670731971576564637069448732421402,257527470606111626542820640,252573441568105699873661650736127028516,249913362488538367544040993772942077223,2387033736476961006795447577896,3783299521305122723869572934954,3464771155510752475018334923960314897691002109850141646241793052978478,769333742381029245253562759358926521454775435557809457,51629113488061356594883430456379401802032278054828657732693298,422945697694177674559939766875272728640028759325802934408791141684,422945697694219585311152010222760250846128859678091281311361150264,164842121790527126671932090932992421183,6302382017585391577113862973489801818993371909252721454402,2466271567593498765285663092036,359171079613530943670585540562681347950338393499452798539933897075363458264391,2456330566888990515668637723977,93912810349238758671796548839011616175993783561548,2337507665930563710560560655694,422945697694198633224883534533594980527132272248473701054872694095,2179001773910124906287098080593,19554580322064811292203874750344531,102315017178596098451267427433426579371963613490518,127827493559316636837747900314146110965904618093496295802729776446124261857194168878837119,34677838417431303220547231056029904620738972775554030299913594516580937090,85080896402656396549126187409244204421,14006076793934176422861085563716671034078080390,1911609144309518004047603084683,3181642337512098110970016415012108748257344086203584500199138866277786,3464771155510752475018334968561805294346431821654632788675813447085504,1285047795529189413062971928358150486044101,22717794294051064620286103180062150,11329998253830466878352114487177716114398686665,75531875453870350326394075243794906595468417408101410256760275,2831169071126282588644986591235261523224783287586669208618396740994190497616211412,459410260377588336681725397,1904778086533479943238613320293455453426340035191900998065152882632657458016071159,5149866540025473275172747146344145786080769743300646607858603767082495]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1928158704553830110927470805150283617557718667616609302494370026260120268628203126848018184359041192494739375320427731896906341937599871541091979447015629015985067798676758470412011939832825854855802554648161032937964299427629740846500215428526478822845161589301888711729757833955231471284591757179417487760012638679643402693426949923338023499404409310640247240880059704026451794724130927635795918897662580595201019988444956884190608335211971946887833444986888330737972157758649056053664551914626186578876158179136873112461579893825283561521029888963921489935158809459421203275318858886308289657962599271260490331523087217147125769572494390630960904198276066200076415705278652069332625229494461000434355424821594350240758287766333198874427521097298533216823978439937068427586689550793026857750220799656631333385961690677966481868835867237075895879878534708321202073477577328533032631343050137158455963161419999596096375179461043395421808081004762788979180814220101406806044196865365710918573521261897039328179375314194137038868585080628202919370768435864584677143500152608272174805138008022671302082190607976312004977773383944898255217115775950467013470956683928949130349183585571212122115305180316242615028131422126343270673445132096422801322991224875915667622509211481634493215018792261122185076813283202242176599946427281743410817298238555560400888479007602488019303748257827686404430216426780062956958114054253069162417611968986750762951006551513852777487934702610891214832200981580669540570881571094687115743887729635856059341871026174529502146912059601054215132233638441090395703677189430725010846541253744670535652035543110231271023682451857073622164228700931203934431016901327295602056268437905291517661433275223884643143173437169933205277325481134499160032454941193506484913697470490522458477205019240075835740108081162760668703959580171358236347780073307801353080363874980658813175721970776089619119689029401923463061642703796506324798495487465482671640137594561797401043796034714724501388195845346328953645288812667555278382148857781269859542056754754082418486698975887143294252856777814067527644171344911620815070196560296277399938153313605148971024733364358654807443995683018399447936702562441067137817216112084815726374627803047133576711502185399461575471450192953269344036392608409837391673699201649190806025151847134633729933346006271996796328285218490604805397377945138472736365656980569163274831257912421214316523992461717933604864789245312252142884913440185498437879320115618177861580025154501170710827615638796184962102679125623851116788121304388350375017894858604552753826468327451657668587216912580849238352743241302846600785816911053754986527376073939264800376352386224784714480884693785971774217041646561893968016794704348527955180908552873234231952068235462733585756346244992992541166542554333477654512305315471039346163497651105819573810891556567735621937083674797266991885869275859940126411728569132137425889907925840211673388517694510427275517010364125599139769877608)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [108159418025273395794967995115505109450371987943117,769333742381029245253806207702546815277617875453390560,6302382017585391577119179966662001018977367086470757396268,51629113488059527799716765478666147695882289819053144296763207,310729504440712970249121608,1904778086533479943239215995619838536208501778396648585624608418402041706735054698,1911606725424464748111257513846,6302382017585391577117850738666219730619791886253899853689,51629113488059527799716765478666147695882289801029933050671086,422945697694183651735547357193450881296291130030512928381962301427,464243518990627591494254334582226250550678088128934407734034146466639226524848201162230639222246848790865874072875007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 50467885385286976893348955046162478426258793989501119353324469420736064291276046476197426485068394417129136362043808903513894915025328954915662351804202737762512104055917360037155258510012710807554004610288860242293484707219810464314745091136011114525067341522853639716558922007556447181463633370520529790128495184994244734214097052082456521709919702506951511305001815485867228518434710599486873948265318265383543729344089518918731250343083900967073541032142905674468946627905045177869834051624863450073831564113139265028579373856509021478055009800447958826043016062466173932829998487960048307234160267218329525064298028940914923710668086939365950294705284549204073568470751086403887657670662858350308089440748417046447986770275410428641330153396877586791286837058361368538375657890936649352445628900317899837601258565165988859735200926735231495160765770657110846494306255321911526374449493246868230163951978660060712026490844783700132905777968445119397063459979614068022059888431194290707326313466424990057014997247013703539521285027490362134325314197127808610990306199920476740002214810254664898651646257305732729071488552075696512165161657705527921311057385504146901752835663896532114101280562610364713689674360036683774319925890856400364289669754900072978048598283783385730355100237921337971445612253907900410620784095554815088887549347467944091507411266176990909123343336134470468959258893153760228262520400013778863866147024968893868333799787015071182412987075646861260503752201438519180757059977777869221117516109647694957214669540438909096837356478780109286591798961542313473477222484813627718878764932895637969584483033772643661156343022837313379552122993743754126748215437939469424021012288124296279905656002138913835453958030891346314757385247451619052541445277103194352384780764427568949959280054248885029569065631630218423649133587680454689356877683197211254145837813766520455153522405683483825892389401392490462897706618994248814366665907180606829498168425897427163482808819977110477325250018407553787002855805312591186866839877865394024001938221812139427263950645448690302412433593520747127093703651672342531913798576322601456549191255382731107692796161098602847971723793485301449083913960405009904963908454403332575119627770012514049561258499599459403224133130132640549024815362132708725809007813286426027300888466713833606810245551200316475933158521227495527623449175704191086544521913535203261582921588756780413816643631949347302347380503900399044719611603855992184642925377134855470275979357714102616116135871447366899619365763492700598168127846160822429145681841852364367467654858667223497684425089506332576298863938971599291593304321525322438663370620770448670978256274585967732643276526015281299944477413747546920803500978868422360755948167039993454891418357423072472425727293)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1260185640645902907242815131148271986925610843676160148,422945697694183651735547378973516693087094861755071705380383043744,16530282385046878007516,2079890907517178566846244923576044542472413,307095643396065411756536038,303468127941406178757718247,2248733440337309546491374829143192973848832,307095643288027399213297921,28485105911587224170755,11463966107085782963829593379105022635084263889,2248670961509706490331322045985120718827991,1862055270683437321935680582104,696982703249500886758034990827336755196377,31436620998791220081115,27747164064665387053532,26714002272551601189341,28485033816619727237598,34831578539479455085023,247857392611126455057887712,295006385127909912807780833,153551437575069246501990882,374784861591768865961193955,295004613916182279050867172,285340291827831633759875557,1257898213499882300444222697958,1257898212318317783456016445929,2931588309728621241824291500523,769333742381018374162886069677279314468285049586889196,3070237586602492414321707233773,3525799527848742913905338266094,3723877190198438989235613905391,2228556856757407233812298641905,10304702164991035048625535794328050,422945697694054942035915610226230023651337659029511100767760691699,30994017786378045936772819428782580,51629113488054412544029664126681290502153220511480002499457525,422945697694183665256266337843130266399439268266339242363142975990,8276074915343749669611879468184055,10142413177598518121249085675254264,422945697694222578468111091798778898609952753888811500939080053241,422945697694054942035915610226231970901336699283595454969714881018,422945697694054942035915610226233837081108781904276080016025530875,140908553385004486398664453036908524029,85080896432375420562882314982115389950,85080896432375420562882314983457567231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2551064362465539100229664530614418486441022084700742272691868740637840603220180555696930483421111646835998559159238071739718050943146456536659546666350503975614150301479829172461199840421159071332530433377997534536900739480264475231149983063256005270853010323977522008037243597310390561774915656335418696342233483226841618241643416076711681531214906464683666341922041982508541380240829586696270383128187917546900923004644144489828960120457486813946283777095629173850574378356827525724751486939635450190696361387899617063250519869688125700536267466672948035091757544495059104766596183329769395082169733620173835698851229511140305152821091688991436300783162551590355030289755472370216507461555897393858641366569834334653923359089326067935220710272174685093231488193894714330517239357589805184482540172600572308073942347567247501310609159356460112477448662099913853949958480763432852154529144036450192570086574439135097026550242360606578014529039172832378693840872827966514733990557020027156204681321018864394186700175000892429932205971917566425803052068096507725511288741706033776555018121812801396564735367291618403468365860030627757291768619524233459601046943606385918411988137382041524072603832029269399885466084421902698454107168080927899356396411919655056825526599445772015487117964140347953530192477174108877290889854490151044070476942071895781712265830997463071673546820733351740036546546564663299766659274809685237618323877106814055195762863853188396795852252691117928130914936190849687018273352423600883424951481514989828811054719035719618280097835347455435912652939302902434426424053419858948251143400068593225076132748735132066293470096819897902221991718701936941134583827788257797827603986552303350064626675695697999498144327621172155636851887751220547759837292789662507236022868688540325181734299788885057452665122338435821962405282850880961857128849522612350389029562181864818694945020722132022225987525390997854505862434865536389690087876610185901069128686027281360639534169049735492805012168470034905928596052386459399170216514734553625050000338646674032949531253883084176420030978666436380855996776591548171127816490718329343025540371323633024591153008605274890737212032599979879978222905918014460584009941982688941513673183501615025940202154661140744107264848195758741278051410743931040261079810846362941707625615252485380107567862777961191390968496621572288168800641908215481738590388419075894182615315135107036049102494557324340947724407470392625240254452384001940652543546742959947341327709204967499641623433080556596721547603136680857678612861300894353574534330462242351154939643074127691244152455308417692075939843808179608200587821260110816987089899464381545019915948156865474900896309772293589716875528877081418344279191411223399544935011451755614774518718979792129248573572335554890530020943952167162560463754656422569479379066602616723378607326271656032558589527433148779713640449385821792176773665928637322723668422769)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [422945697694129774938921176397385892671694629113418636476905828864,5500388643277333216210219933767678920538043610026881061079082550833665,85080896313541645765621162123046728194,84415795567515961472821514555293184515,85080896392761338567880387636350824964,37548964897696176701730230111465991753640873642129764614987539258483618309,2248712171553710565360928662068665895334406,1050908269402537828443061185261500811162119,280462349526931096238174595461718176178832154383270256549223261529658662629896,137754380133644461339352569591962416345732710380041,23193218697647835309574758197799482696439298311039313426838011275576932133716483060234,769333742381100052567854393505223779099740979231371788,769333742380795123673880339612907569268625244801905166,1257898212762012445133373878800,6302382017585302510260638101030479798317348082759286600210,10142324030199653918879105344385556,10304583244158525925768669290607126,422945697694054942035915610226231970822080731475479980906494865944,2248670961509706489121953486469736703078938,1904778086532900286283312742622883781282672555647735235132072251290900274253869596,295005499630151183516185118,139587233524107021248928040063355519183711330742815,51629113488043816255702044698744211826935939545811484901388838,93912810349255374021664630914802328263299705909804,769333742381018377487578701425462702029135455950877229,760308233443901561984200600576387386350048853776806448,3464771155510850650524884200868191143601326222939980305243592595092017,1911606724244071301171686978099,37488107697127642935931,927965859777074222337697452688029236644607377438159492,6302382017585570206331921750136506949351303512729540539021,6302382017585570222665475362341553195593284669454414688932,418006371291960734367232041586337575533453641912033088490060001960,2079974658049265402861957488574382531621594,1197918893760694111286804679499728199299805,28383405305946494682392640747016221092250413207052307412927466811043918783,127827493559316637500329065783688829847813624721667547520457683614681868423073276829152255]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2182478375839259269438797378865292289851608223898520634322666577466445818328501336984981504832685308452818722832797904203189707045215050166284785650705641678898179288619047175715815204785080245751786247127617247860404034984377672885788281624281796498623790119670885294187465372612022832122610555962965783134814029411466275124335458520723368001275294295545131577124023878841340153166693664720569184267972365758340910863324891171512788083382001362969342740384915848657633685057607491114259597704903570972506603598391839756167202533937792005002222394507534987070378409638582059748761227962861143190520349745943532503022783962040578936523532227514567196993951488167644608124480398874910139322913287478553185810572915931740963685663955456734143785924275790949922270817695403272729040546098729046936441283886172122573351091998268195703388489023680629674061919650993238606250833037337962728260486159838341654173533603066986336346556662817374177598633129949745534042656014481719716659220163663704319763845623738661063187439683708863472872864761847668982879752766461418145698927725266119405841472619048881340255376661167984643578291454939096514588436497349936292834642253247338774806409388969936652188308698571763656176687826211298753709878417014284382496080964602414715322813307694350827232565602244995365470093835604525336484880875282725992679426097553154311969821958961067800370061133655589387826671803138412018972043419155192773711861872748133084241131537091514172409651719678825562067427559388672919616605758142113929918158582857305909349780975675534732666206223344961389858194631288947341265505665974255046852355946848280499394995550023367435463948211177214972849464495678732021118997893455479040835716891144618964649917361360178018252551299723901545247263522684708096959070238021786147759200010666234660600615536450708995903444353878038303542195363241087455796468236526642558693243369472434942227074026029963443896347533734220108503814892030363254181982920520979300260370215130301938037001416261307521474389467924338277006557982767496262001394493936652891900315897229559299230007512346436356679228509249426660626647929996599436109861023554717785800955807011124783127771796231896329947747816474562469745140784502593310382365936798693346953484118051634888740069770058610825458541219260706549602861036653905299427698026618587091852308894975494360404540390439771344117851639207834590270835942530542714845030325055670001304470648824290334268177584690900737858250723539561973085398000833788951623187826779300902131059283506410522054804159119283319999227076867633003501037403070545298739173660001450565286911785291547340118795051515259261245367371183024999328852636332573860088410674060193699444507373168461802804078557544277423734770701008259497634334632481058407279834439380637620497084660915458535094771275014871040990997645674680549139908806479716391807677738533179485618741916528312938179953172042779650335605822543371132190806001747014)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [46773717464514481059191273753346394406285044626462,3138931044100571780500984018766552178211934074235711272046,90623851764167396660668343803746264974259159544951,16993864823983908972181235327724694644591047814,1904778086533641781903839238264993307200090636162881490176608478723191073611330831,2179001772729479231376625677584,51629113488063912304628758187420719136299182004317659925853588,151549842149614799320482960668256810396,422945697694219569599518787071350531164562898979370406462661440983,232516856266313690665315156714415355320878036747312950181719639921999649453565,22828879352030976849939273787753598202484117622727465497839696630235387023808369210879]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1022620623107559504009958389326547363280655231437828299890847179331188779469354832419590517136753596249103555536790942065376857459882498415890039173797522194854512481547063261153839211268394722500582646732134273301214668984532742165657588048925909024600918713424824572276189284930577565887530082459303845678785396994742256427050643068991464044573329526769591295738895073803674361651983658622283202140243157012763658611288096277205709007626211949180677229363857280300052394882774316067555752793580336726103394832531039149039634128490043892866514413021419555346233242576011345142171878105968509638689990562274950520556367023102954897587255723003405279122819303646111580895500498926047533053287448043940246032945602949797466335529576232346489014774496901281680945257813126912298998413334464806660540122696954410207041132894317844225893200343993322402393953115258758602781139739925877760169337190988758537127223156237235198226233057837343912326655355015863387964918110164078103088848232107773247463617062479478486290381266898303659478242113362708964755930232531866381559284370600253829821534036267207229130114891792968716392360355090586150091901573461785778682651151383344856046852203291459062166275276427047216852634479189049150557212938200854376856417597056710690422360333481004415040103974863767211556640982615453330963228156873246420265185458251346415346396509329513722003618838005546417973649968839955665403098310349968471161855942128555352255212074762432776169548913050261833395648269549480584885326955257176277835504408635210815394139406367995846063723727208319122483114031339662948983446709397267658883037462921494885274979408293939245680276328027278755349427585935349966063767241901561470575542321112472019699863007675769245844556979484100590928600642251854468909216748956595528556814210823604169245382785769530092385106892950013544917278065076846473480378665490421021380419243114467649114081182872665735627107270943215240036787884194523390074877380289156969034261995295836617831212848249043869537885079042017375321997706575320240994615501546084733094492839556164865028722017068369748192794393193678280366637520658401578779170747895585523471003094860108242041840412064042146901191851884658640445618503023692558059627671835113709934371659005631906390038503766345177067152421602889793780114411974233244451675498533266557523397065392919154194979796093436139793542611857590661195621632181777611054317660879028952155805251079478181077403625702863103016237455172565440742016382227259579829790986250772245259422041094552771357615742344222469651709397290648393431457673055190309040325431098875616986991547969207115913022466455720129647778716661640914561196811946276951567666620600239861669132549160151486234566298330658866910368249828986820712410048786603256)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [280462349526931097644515106404721211411829905845559527122056804063363712235152,299842088478377635097294481,30507259813713888568542492291282580,233349397223942375017854615,2268149173217337386396398958236,31584104809011551581853,37488107906035926087330,37192960029470453773988,307102579209641568996374182,3773396000990839734438347650728,210377887775294474568545962,18012948856520458064676467965245145,28383405305941272697740083872681334150787461092240865138781216196979275483,3464771155510850686444209629219565368658808885571817982066562141927139,4468072241212077797,249914985616113687513409904506409006823,2047303561842684755108614097231221586867946,286550102550648480237827819,2476177510334555939558418134764,37488252056408374032117,1862080658273259230326254089999,36601619232245187131220,20447046011898444968406301624448916,307094019668240366435088312,270824178756111695747987386,11463966107082294280437831728015198184382773196,307103759873319880445736910,51629113488058798164055147323641749936194403133183185950422991,2179007819572727036320462288848,6302382017585927050898278954994062266259849695670340335575,3080149578695878881926783580120,2347367664767910788708401330142,36602375751213432485855,3464771155509698085158220678973299618000557578056302503760418205546464,3464771155510482830633122618917721345355605575128954479364041414195173,1047162827238270238624652550957575696541050322410522233153006376511283268282866091217356634095,18499726687010459338112428028016626,422945697694219586772653669332399752765587418998790245103036774392,232516856266313693879191257205383051689815490410122947287212931362870697375743]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 73730765028159682163589923816788158235935433576354668188200379965677835388211361403135381770625256170167527895445299408411238555594753824434391933925502157694953843254034414028372701373269880791206192781017897013838167684241470465243582904530691767095748491310628604284480951367592812533554777269339970847026891001292246904945735139861786984778172879821575122426498769020294520501486193053159311604250138614988398592431290270452220056224196685975762116020742671585897920253257961909274180556140367790684032084102877573504621695449992458505215758496401772476743861419623651064107516230653580535364905720272308104691957325742878748794355567055021151820042310339262171472212050133956066719578104296064408020209913818845818411774716214730066346607379086025491348500870332910615301178754645218671713366333856033045336202197029789164980274602654935554397963873001447607988520917579994916847101537556010147312000934487116841144964910731659038874986301965918731172653029345949462070844039942950520666972372709803058128992715525318654996429028612904381296290905075310206972869598127739253233489099774201775469311318480575884363865847235251339840073733431917304978131077202422852497140788258959423638225165710367149435548953305248591882151178952390580202845858460268167097067962003015675349112325196143494794548583320749854963795600370286963902201468228869830025764180083009387693968891247168631127399104003412985238343016105584530551611203964980029205476804218875169573421273233915579117227412342818740133415520200314013313870341667758033429485622592754563533341701904577287847773923446342954490188422761066418784769319074578386014429836594368934290590913327455516707547544603127014230960974808408582052881018733097907394363309630497640233598955514144261750978809350241805810079741925906217811686618757084467146170130964006508202605498317074058855414279295941202873199314966272575258214478599170676831908605456277439618406926479637118485824102964271774175280705199131439095999542427746507508640928914143825617829014561007445589945238265255080578132515909810832125021634371408521356299964664523429163780353464325175757982965049176031506315434144135619829952258303200566855185451715364570578856530624265717415551101430578036828695358313558209967827258968898907305630968513496800353398183537289576194390276074779022587460977451789756519157652664375067320502705620195279250191540080433838960394168095995706877478853054637218501206971427748096613281421268960919731347254532599639555992393830578098291671112683521444304542013683533894295924224961823117449420014461409084733060084703267656699958529074330582948556352194274617047834049424945904195912019315407185244735355585300650512807880571707631973544689319647958797955539034532146047926915544985851486646256287322200543582070217144304101433229072577830549167530392769853901590080272861812425818864481842572048624696655593189692998116465931562172000051742640362093412167039471583802087224564437818068518324056)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [29856974740725743986942751649839139,6302382017585302434030076913354730705548904277332491942033,11463966107082294329956643406129910096587569308,1399409925180944126030008755861230247131362,137754380133644461339382280152905265472330289363172,85080409377227024261376313574648887758,2003751407859282168365002131047617190443513,307102579281661762995993083,769333742381094579467930449905496587297595388172450301,304685908162022014687427071]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 946835914157621086258890763726637158039822825057098353636424336240328288468098624919593306532899809928732794825392904399613486743321155738746290452083753475966667943104247403482532513549041885959086456569555627545402236351537948259301952013073690835607839402055451228122666079866988945508541513878648047468915297786644773252096239858708396543930743234254704803652334838949220368314072982237312983994532785534423906468023386526801008807672940816735581234091066606485836164083180412925962127308068492262412332995604394107427483728410860287424963241989224710938028602800900827768093366364013300960046363059745442509975371288539102495471159049849602521932941688616463746523437633573701396735277282659832938719322087399962182528748859741493279188161025827097425789639961550787785803389313795684354218204227256845071118630744678151405191520843626199012494261464724430481307269666505472944619020607658997931574730309151849331084599990109867670849631655674735690667231120036594161659651732539731035932158296461327457256851951755699729882703261489224253914328778141438292620157253462235942939146576731878785818282394401753837317778095754026398231856351279106396114241381801813271955232145792928526251694418338766575537082987246676337509590748047365650770416969668579921660980641971593904130825110780818176741218970901791683097388992624404192009128618306837469046550484692394458176569480835283995464020169252166857701745846197961284768653065297222621074494775746141690954473961651859932127660820442338671036064909772461102682012770638833570318734634496458239685131484137171835584327928037132601114856435044707907368854466788972683489916584310508223479886307134449113329646991495731635595799899309498974540584671228995628439725827544318692860698764359821038242195883881752877563928539316346435898162333559477498297467622085143157359760003056363572905026226661251257865415846483777755918587705004012902477864382280198388615868680850208385561177886542579512584735321919789989983313049545897282618011635447613199946748144118455020197518797567561417828098434679162851463179601709337697353667589376846571937946838353176713744387886769819857839603428349769817355856263312500998084469600606315856679382622400808438796841871606643867645106376041468256349128201958305306458121411271784854493219040978692563953132784087559671013957343672606563469894444339095471367151362976880683985304158904905530030856742191932472349431366508351877872315744700372175945917384637561708665911643444962000835258250880103830805534080682823503312142188308193303020337381910344223688223327558314042418439099880408759557012285249337011044515383715689729006662383406467519866924300862892148155349493284162213717545229393152296965964754237459219861841274000726816502062418869513543910629398277268609764655761154117004308962562951054490220890749)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3109852884902137712962876291587,167502525012274453737453794897027807749,1495585109891330558036041611789,183032922590832658839986958623980929329738086414806198018312168330030912538909073615403535,93912810349255376861310915359599604224648186968592,205410100579326760729318101382624573625424657397325009401565288342438151845487927697226266,10304672444757948457363901308779035,2003751407859321850149647224732579010066973,2003734126596846772955166462402733783956001,37486918601672763357765,4080405129848008171100676274758,11329791356830734615000537334463535883924847187,170826406882439468509522553205716597376,14006403423132898435764934128416279280177003141,208709403989753979929376268988227959430,3723878398533872721526152510088,1911609144309572031849968482953,162184396084563407291973786858939955854,307100955878227854523054736,6302382017585570222662152292352090906206010925196920797847,577178715886418113692707796806582042573464,220049884916461150569642662,203121971530250076620864168,290166991869980946915375786,276871759909884330202282667,1904778086533587860372231870603534687279568761232518381410905282978491434049911475,10304702155311659426191274623154868,10385851615281973592885236000537269,11330085394030835805117537078730253548410813120,46773628196190831613618548605131235832588294109924,93912810349249396228191673991005475670997517384421,93912810349255377835302344527040224487562667801335,1372178030014690700431265479841058195192573,299849024039714813166467847,3464771155510850686432881876433100582264695951191518797942776553224977,36601619232240623729428,299840464822645351274396439,167502200929480525285523491353893485338,16414698855435700379622817232208424775378582301,168831428380554890646234972795497265966,1383072382911007831883898198987164827958066,769333742381051052568548384519222659932034524847586103,299840464822610166902307640,11330128960807625651500840575993662534264994627,1604554069186609504696944802628,3525793483662492838916586093392,336095397918854265183124306,3464771155511071392745608778243001203781211626500413984772450647489363,295005647204103772118825814,3464771155511071386757104971671617929389311734798122198245248476592988,295005056854223827994557278,769333742381100053229384999657961385875504699470035807,1904778086532900286283313110427810495689376589052007002679655362037938317907147646,201439528219462795624848461491580374070204108520439642186450318855848179757179769029082013,139218647145058385238069830888149735989216531954639,1350356088408964166089430329476352530725852,769333742381034689771190105459097229707485460522220540,422945697694198633589054654620951454488285378915045662441688841215]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 168306380738792901689965398617786026987453194667536529858920066515549443520083142035534039389947702666773058257860246980978427287162859547530137400604131793674124758315979655082190136474692687803388316505802232090183046408792326123206817467400899048203000194905047584750881737091275658044186917186960180017504482385975265543091115854242122918868576018217910908503169409393073878888400868781498250374156421715527457760052395202946523415661654114875443378173368556460577141149081361469382723940568737686988396687746366277204276692048830309449836134947235222489178925386629500292312224122943176546078521795499941355624920930564405450574911697923716576496165232691095257949710764019056893974516775361010037062730720892269000455864823853529511443698294070950384693013720653653058225165337776778624798354043552858453304802372121256204739163599576311674346691519389864553317438127175775954869306402181373971852253761816267301251624266445751326168673022501610286953913656278265019166022228150885249561179490848345643382601658315193990390368192311236584667597320218237767373225469434913833200014466620871877029680486951913189069481786604632068295108275439277618562747553429359944236293113872860247989112056739945757174729166270741051173327126217239418374138359492311846870205278178606351909132397659319083716602417082637942212181100786834438892092966542363125097960491464348383811217915178493474032242718686625615431111854137729499920369885018977716461635514441889089299903823479470774819278988961209802661208680722155742057769549469669862698008741200370767127563421845484314876199519019979194867957547946728401955270920090960179999171055054000814208240439103557674242076970564517704404515796530755692031559008266176257847640101186785552246366958458171016521985230134243447103946553819860698285469362878451020286059708706727670969344814504930420325899352636861891477229626405716807285254153383682236183958970553077427064724015624596581829366003306154074348011624121506913514682051327847685676697227384842354156243962380999253512255750837724184116303951227053401329536836866943826525971541960595079654546633256006224987548544930883021274991877023568391906486451796850494423871175180098028540358992570090836253813222788833784253914934196353499064747291295241381656683272704115950251664236275079231038579787575900534061264590291804733169387489509690040204024456386202832772042327592213626274024680224704774538086770313411116433931499535400579641393954999458507045542930273029958456575647488809627853555794111911976395208413307791730907540963240960396449113686559737038739188977554915761511719583753901354132934468164231162491904202163590054098858476631797634083506812513559923882454352889896185949190124905998588524059656145825932722378418657248872083878184122856090622833919026625181662015859913554258697495548492255789226183572035716494844405998241686109366561567479673462270054976111106119233269786524943016455974155783341758914475004756308946375674710643422953007923311688189127359344314229209261569536301422869207560374102652569519581)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1911601889721474546360600411140,680645826161727560357973454610199220730889,3464771155511046857834734034013297191587298528045013920328011023694950,24339961226686310358480019850050671,199392962369014254456686341409119452275,24502408619624691962260516243979382,295006385127916516320361591,224887063934445564301458557,1802643820646927767148326337664,299841055298599695343729812,295005499630151179220860114,1911605516498951404646633880806,299841055298564510971641087,11463966107085864093468007985534512438317989143,3367348036162021218834153356568,226095842198148417166556441,295005499630151179220663580,2416692306525116194132773682461,11329791356830734733852453841483261337099025698,84416120086088964778787533428788542755,167502768866715606147261295601824972068,11463966107086756984995919310567024353373273382,3464771155510580898375116355159178454770683289908473108304736188316968,3464771155510654458161077917824379655427927081209401896347557817433387,2003742102289756029907115161750462042684717,9367753207391080946287206259965093421735053970534175587631,1143524561449106560826074982905895193082764786770099504,25477222166724803548076349318741321,290167877674017455007481168,51629113488062452364103487525581342127549885057211213460323672,168831428420178650099172794196008287585,422945697694222579928006923021576233941846263517364639012424039834,422945697694147741544414959919366719755862483020373979922983697820,3464771155511071353825818436466906430127652554495683862100822792027628,6302382017585971396494341925132870967406067673970619170293,28383405305946696702117747849793488179269059052089152135043595788552551935]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 200115007379507769001544414631976103902688817822519449882861967460080199521278708511126635124358962416530030818393754947385371318982272701819292278050940245532045776323223809162795542533557480995383374266834717087538906251909590066705552854599625147306999574456794338294703263211457146405516598477070859382961335565671185075696775038296249964255675755873687542834392818005998741696791831915388245849197460298784016743303407965257078191760712443605399784324549188872665027292846562108225211847341927944955152730918615931831791034748026304153723287583830309909330138304200379196026854991748804737491149143455125558313963454853357153465355465168439248587159010466192442758551354307950016361846427358259200819392799633335367895152949142737021711069139947359907936181011212636228183449174575830405355385980961948518846532857035535049196913777907262912563026648480933516893660770961405831386760289432649023109296689456516738509207489085150085263215512842192932937530318568710070823508574724242666402224848776382668902114708022173877591082257103794946435004674468707171742738854377373155369373041749337640495191355035704082656228280142405733708647156761815173763190450159977410628216914953596474747054846909854345244738746588088995410243346928155918645685249997119327769553821441502188352782731891217253276475374633986127204617023118794714422085143809407690430485069585329355919327472184774746034024175851560849478845618591153163273913254656336164815771564282659740259339682287106223596386640904748394407965092773378296483971186824722430214987289703630016167034257632450174413754845892881265676474907827495338461146635148639093541153873759095731810967365098893245771261989275794134395187373483650690120106070613258088115753486648968149010687023935859856345802040499999776978386399774529912046521792192841943938071730381821044755468449992468353701168688011155884995533064365143075157514093415724660556950825014848169333318237814211888737071149379303025444863999178759830811351248067603566036133230511597041865971514124438539795545432250384619362814263952676819623160364117289250467035624749065509404900324401924416306222385393228126182086179615322173575701941531193111649796336893075464615812775422706408214079455082929598908147647207300736455498631143642118278423266142941187809738390692739554858045361071780026518092608990726386776813507618682082839598756015904258478770725294272502315875311454250759719204707823388663404979854985823788181158693956415218841225203341489772921317362412771938080956785413772022538027878018878080574836146023849411130287288071616136019231505893620769969148788502550103577840241428975757437558228042473790709313163325277674702034690732859007927594042272586675181336581169785315430639868187591697711426450253788609965034407663752628605914555328737622461970703847823498620342427900396444290246854266558909744925658693695117491203144360702237248860376532628686312945435043363818224826943078698773368895571888115804168005006251942891840401494031354610227414653795223737469840)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [151546921076557315087465407751392017922,379621155166037741365804551,28383405305946696849389988236006301935832316191078709916635586740564999693,422945697694147733871397515904126094086713988325292699971781541399,769333742381100023986125723282821163175565581943094815,51629113488064279597962071007324539173962838351794671366094384,93912810349255374021664630912736148798653427662395,9342853169199761706313970990824384580103506199327620841033,1140461618768244000989230022403691457320455747999088205,233350282775713517270777516,30507259837899193614943741500407469,51629113488063913910342308160622255841087234895440739134389951,5136292785789891076508423245246209005848897660659628777551203191406277,276872497725577695851232973,28383405305944888602578811177802783035750128338989506403713550680233787119,6302382017583473696694565036879423117199280480791965777702,15416493386689754300513593473187625,93912810349218155394393738024474797113598562582317,307103759801262286407679791,93912810349218154745346711471271405514908057255747,422945697694219585312757723773397904032306712112285104403214417771,168832077992080900807816652733571055471,168831428420178650098380066081845198704,422945697694219586774214759613903760989708473392022827336134999970,1383072381937531454682901747938994366627753,127827493559348299951869602174321055397963247963360033800050469467504985246688710682394553,127827493559366397766502415100808324558489688216377441957570838792331564482208234395287509,127827493559360063951059017467260110402858984233228539398756438586669612301741485125451756,6302382017583473653136426362786235047863575357979111112698,51629113488043816166493614734128430925702878116602865324638207]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 140654766548886461294217895577749991087258247243558598272236590963958682524989783852860606723894707721738061771438900747765223402510923655885877125096467199635003411751289028761373379719274517547937174996844825374365370822161724540420085374935195162497833791742863712230089591662668040416505372235341364885196482163834364405819136972898873834978202273846227697407088373594643879451920248779335953800434797526233870294533946703741299632652752790414394420238654551180802295394088125970292739065079595180598855502768710817643871893590497573164021977444023135521730790629679998981577798683296246343114100903465414110335456196853832082335869469339507306396193232148928206760523972068660153177435336732692564601390141419025846796465699139627305279559921850099314342551236079646116047723543049520223670836501036291694675993968265541458352246270704906512219188717718176977310102831967238434792250620027791512905482448145421835583778348986808504307399510580892795228455482200112785309527715932378865831841269829898003099275685868749895722584629451973877398160581340819031663997527427819053159110863378451759740493750752433419713431690610293422288650658417994287212045357092339232340735115552787470540284736624978666294135396692216370993101051483337968241647160000906341531033284654352222831044525676180818919736616236523541366726899105669041043544177298832111959449861484758088893911391086234245116718427077858165660556762970387538096124588482360040904992039408721462006966584085042699242614093292875423282433094891233713670281321866690184880954003611932602442661465607917053035483775786256795401271988115520516758822674554744030174369557675668542745400915938304166970110685722427768675063080090398551188314241889695682635047611206168684683123184425108565413371809211687635801769550758868762546535473396068253033996607949748532755548882740519543863026166460679655685530975642293698145169081971392257528942133379274761455299730218541343581222925726686056809348728635414773690172972742259128227692786408575887516136215734359743736052791971234960840550702056868236225435260140886564946710848617702536612516439649433324745861103948752184698321618918639375251699033061672372382535734598429989706490745960310540693687555790992914348155048972517378765950841076480507935378439391674299830347219674632712252682444345257272426013198365140908853197705202156746222053637070281268961707249479303476705065456365673670439348104708974951687905491321129649336742425894545268243042395330354430225928751611653226189906354185958304012803646166710423385593729763459209141050780511797985124679947056307818915243789665228696733224952129780088795480068867897753971282687913944647289121203479101389030347799073068617415369670372382856246358837066962671041778296091792488756773551822071818158597917570299325147744856895978142632398518594220314308771337266011123652834129975837379805108248398312036458830931742072667251515784011302993342013785558397066861320346859113)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [422945697694171686787240956765671344656729380030444567425239007291,93912810349218155151024631033455980868216835326027,2109692848188682590625582432333,24795018356953785483343,183034015342071868402976319468944844225914855484812394339657332707626067376810154699931739,139216506197295410277005617969200617221144828428380,10304702155318891306556471733895261,1328590646377420485285854965280217814483046,1383031171488562557088055237705623563321456,159522451330302317230174187641269305467,769333742381100052567691777688364919831026925225033884,257528946796050267701952671,24340010752750362510993420037800244,6302382017584588750286715871017079152366207012222617665846,1911609144309572045044108017975,30507259837898603319098197885763896,769333742380795127661645506112790886090418168696815939,1257898212318335824243342098821,1911605516941763334408210268558,769333742380991133628061956144543467438958393827934656,1399409925180944126030008503655244475711951,51629113488043816434118895987993741602699339730522823817576914,1108275398619519747566872202395015865183451438714038190238426731605184967356832992876539625943,222469064559145150310498779,20447135084343908156484489159000540,10385851600767042319999238451675613,85080896402679372190807408674972680674,307104350853677382245073380,6302382017585971652388675529403084054992910010350623441406,6302382017583473653136426606194962171116049385863449690623]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 35354530747397564783678839233312147756131586247644867277048372812873458184915082757972705360194952812633617393026372953587690529320156495696601038809102536177475986566470862941369239353994582947222575599344921009556319418115313776708108786258081677996046470943276820208000947887583346884580759870513879551782076674442148675072168424283646019607163046152132592711800498598641435274583699765285540375905367315971977156429418620277698350450793282598166498175109453874025106540166221486031729013535036471687264001686590963599226916183314815455475777328325300956724391574988752499651480775489571519752047778693402577976759461944382951651021348472921681062546046950269788293885045045905438475235191537364512058832829216053685548208918655555781671275941007201325057020764117996143780111012251476941615879597817788667803315996129865714301760531646379400458059111337177873873394813683480231895815191213329974018416233465986408358631557891682103866915712724173401711947933318019194484832348661727767751926246821144102964233177154165045421764825926151458265128342670065223077008989142552111491093995738426503596195390982496878133967917078509673283736039446820318799166771033482068733048778613087168190681696964912715387391957429265951487971817450946280035094847297396406052269846922157237674920850140805231798908518036012424401072853522157414845940391758756327666380916928728030653771548202750550546236701649761097368951638792517514750124679931882207026730690672400630145839872309412058636462104700317306793238434571918774254509679087832170975560260748282682862303430040946124456483760608582425427143272347353699692884243911896541052155990538850346229841683285469026204405726299655408090442063097443234448510018622085040716170872086392143848872671873421898075820954819262320831169818528432972322716802049194569677074867436368564873279904936320956653866990444891115693999075615725782363471293241044067724992447176204541978637655288990952019114075588973445896817777067800982815153451392216236410011145616245286776630731863975471644551390689590542909964651913660812039086571187098929199747541729863752376828565256326619029884912320411084025100117994528005680945795966979301600017446226021210482046831761594795696880331024290859744659326270660257048386314790268207577130966440155764661404695424273928885276919089622967036744207491270814290116161821059573198879014040558367098864782811463428321309307413778740318525088057360185532251033572062640587639669036087499057191003165734436296306583289356332592660429387170794896666775740733866038507384350351873890682376852597856043081880294640237021310851345796765438655191616545496747144838715795260325763378756179438590817033067349915719542794855945593822631772087373997952089450284112308504581902948425555104412342107777649610494864405537486856090887331900231891894571065470589102746209996790976339038690333600935913918477115138262883808745601685137529036865606864146237859827557689850910928665936094194399271586720)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [696982703330749425451641064552421783814667,991017908940453151090696271043806633411085,3783299521305122776650426040847,5442013464301227563431575513117774825011855897,93912721129903802547954419115195395325649717871139,696982702600533162112558927979952511009404,760353542938689346970497098312522535281220310179168907,3109852876342722333381017649884,664272391165903886100738620193052010529503,304676020473101509591974625,769333742380795123673880200951533468153814621757129442,170826406882439468509522522418850874106,28041933645486076707580,28383405305941272697740083872681334150788029019518017235158755119647113981,422945697694177674559449123252998707954890514384912119658860135166,20447115340175244891023092877509375,85080409535713575534448358878604608257,51629113488043816166493618056873921642583983254999157467923205,252573441607618231214372233678394147592,6302382017585748389040362776907778238480200964404823671586,93912810349249392495683598792783857230379558028105,6302382017583473685805529295409392285485759242247952548682,51629113488043816166493614734128421019764121448110483838518158,51629113488043816166493614734128421019764121448110501555258260,51629113488043816344905025492542126414670836858398591075926953,2387025268239938747703778657194,15603942084882820252605863825942197222066135802165222601306509768144470951782845432831]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3073494375735895143623387229739355202123694064370062027094030188814447021324480173003197823975320860507417855160813995325521012246147365216070658110820310226899692444174750162941090790481934846006978187400673429089372574945343604740760967248505220427397103424140451972031178380015575588265305979646595087702270905055517656023774347622292998835359223856512880684444529567544053401690454026474694559320619553663972991378873286936050439545969311321656756453878024323172067700543674788659494242368966432106915919701833405732508948412061036348876518665008155338422743288217976411910146229999069170828946208546756965706481325215942404441136957645104424637082133536915003245394238478657236971906456329714972390717236206449363020775207597110189300308625400710942593370876211633006699497870150184236117234032420765455373903236839529728646236799468020834685648567847673047831422385171762728139779998087291680826475975340592993957110276510947106009241424992319299807626612517373429402263443153195438620965895017774666292314053507266534426815228382927741739498711491560514718326539359220924086025467001628089253593866758729410620239187391108811783411660838329841827890596128815856714558970435052482211901280581061643351122782143322451868624804529963087449760398201921929923144651499662150189513486194087426973178913504988078438416627387498456679478939394688982718662645867906043959708494052605339877148803720781904268162616367000140911323308973295813739965929478038636247011901124979531212300394162559774433231153853937852756251370379277516099294128179765718119155519892752407619431964737993968284424197832099383336353293834972446634141318227456175556995627622442454748000597230919933305409509893692695710434148058515568780258445894114171173965702867383303647615956894969775664520465822682162477098273256753872986026982668815690941259671890084147481755749050182565789110130274015525238946844153909953385901186585003823455504260402318941956405901426314804489838857630194809400029304549801043478860866657187238216487002648582787795856284548504963038225731557475775145657088078933164175510552308408746622531111260610825129517727790252030592418096697286939997638742477849713993649586906539506926069445381093350957696230488312894507589408635168909742201897621599764777952855073247631400626271350237822867914190241931287162103423054526791151537257757398004008065294666426380360707143212121593574742043226101305680695654231290383610663182280647069041562503902707663661895865322528680993246791801510650244502588977228225949703753447301912554504476637137456965728742273971496916202722662159569275973866031606840857197914331779661177204887956262587539480449516017441865719337325001131008084964745466494640867971431843077693254442417222843679517330710579676989510250522852825435985672269409823498382295954264180342167062403018283443967529317502075717164568628164800078624448295841990140337734994054283122707151207662404962086437155009791994)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11463966107082294280437831137719387833192858712,679645011287146139226525583383265815502671133940133777273547113566,1383072382911126739417634073236613509858400,199392961962955412395102782254962558049,290168910637725959495107683,85080409535702692103018822832827581542,25475964284228668315058909844980839,76738991254134389039796247067680256345210323833075318873900151,2387025266911773189790659462264,287752387272158597237556353,187009140832164654969568958201192202541707049424126774328286332326262021629139766747546755,22828264261738849483589960717918970036829473806651447515889027876591621576150470575237,45610204630747555205454024958605557499385842435464014758265520910674707596,37488324114027913462926,769333742380969355557065853346582956920133193575482521,3723878398533872699523302999194,769333742380795126997031508242095828054936396145247394,1383072378530007405852909122619987419645095,25477222181232209360021626944210088,270826244377184972400444585,10385851610442729025953329240065195,13828062789775710001088009932119039520344327342,302259497341767516307965103,93912810349242081741756300567751008548249275679929,85080896392761338567880387637424735418,93912810349255377834866576334879784574130475943254,626988865452867545877566569541430599343223586239859221646391625047,20609384455235103387762961663477084,273839466412666853256309520857988285789,166173297392874088971662289904080110943,10304702164991035066639934303815017,1399409925181300666059654679209099869865324,1372178025876633470781004346035002945226209,11463966107086107482383251805579599812849223154,422945697694219569599518787072014739494451403566000374264257332728,28383405305935446811698859611267858985556711085792806621723501706842785276,30586903716127367748288533996127741,28383405305935446811698859611936892233208855492510689077154200926303864319]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 305946544790644871634206021460625769817716872080602038607483822128606692470854896292990174945630095361847921633251328247079703032301216613704213489753043668202980577310725681292912015940136306710442078166144919428530866434117435178745972111654117334169108597975859488172447432510437226282839476002696639731833002924943217653337320821267352391112496050686352356881138650209705223192608975068564273680055195366145144641493949332075990298153968795386667127052015700562241325210839812406430071920342427656586229535176080356969388557137984644613988424270788213525270687204348609216054666721625876730721608351890075100726888288299284327892320473423764451922169371937889331887880751686288082847677548278036031005724814842616661547379499715782687571333774126260410671032110728861827231535280146019889289071007841477820083834999598947883176807174927259991180021118588069548799526493974731899592222013989092060985463549636906716292241722931799103897850381945245908779615173763600969147423918471131524826736088550704762886016239908938909555057216316876451308900317752879499794959238409558567434197450876737123462152001870157888090867819029731140337113359461673364642672992437671726650280212317706085393648696116847242384570341965693718534871095664161621418666019772856375644234544080205746955240466408265568423758667786202430651416915682468963403714060414413683931855897860083693260903370616958748180599852795338868458632664764323505349042062798642728678901665520380033171031240804164486431038273685881097373164484092413677538351651493186784171223043051321177794607807563921681187748736557416411791980274880306794937336543942291688417384234777318172464897029553508957245754147706414700988236007637895425710528331863143552989046987475977107437251206436136022535295425753791825567046752706332840741691498817988571239066148483544948794308942618351797606280845874310697806603158423253657394591182833602549539882427787090571650825173284442012321841563090380407860342072890234111084548175252509177323988704073379247622043494956003867012516667034349541199658544882988024960946490904556901786253973023911586786413207649453626878850530095911238659722573337248531857081391581742569298288387645376407309639787189051255795653875218470533387488937330344093190619584836914890664470358550321930775748622163578673525141218405630867426066621566624738773051160428260168463093171592781136547264715799808436074856349105987002942733529349481846353836011181057640596381710043091923034952517650089072780600369292859646849259159743411422743239889852637351624155093075873919603278941909212506873385885704106059043444488407382364772036635239358905209533295943934706337700456140118280029719598444539475076177969374690032037057431333817993191389957638813584546491225111847747074038052353474051150628092898802667519470863814359151688771933464150905476209461178589320016789867462196876742011246094034843161805081043543158417904513720094760950258664095026731617573)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1399409925180944126030008503655251991512692,29856974723799011120373950611506805,1366734176108698603591385921946755317810810,379619974628471217819829885,2476164204180808097878546826878,10385831803403870842890248682522242,7356864657108652269365480748969000631875487073963955340933,169105504321412335851975197267906652262165820686827794832595773078912999094974314268739211,85080734143412216007620714575462942348,299844891680778949317248653,295006385127909914686834318,5397422862939907787224068996826414734591542931,696982703249649497591336151901919766660756,4995971333752116876911113419877538653989455509,15416493386690197022371360354748059,3723878399419406447471489762972,36749283285416058603166,227305653569562776970380959,769333742380795126997031508238468755448187329264895654,85080896402675740247755807804422833832,30830530399284500837738257286874797,51629113488062451695081129575496115842195218262008685697320625,422945697694054944228301995933644974697269483402358388954831931067,769333742380991133628548743889432787206375119238088578,11463966107084890537807032705588354557515548623,28383405305947098436733581073297457654013377591985382167277932107749017573,127827493559367302723483409570943006698035922739734049075915196252746940286455697856317431,469168769765176903855011017013811979032150984002909448270561636200531290643046781245017884231208897495258593904248831]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 22220000074619732414831595478406275231923646616194920789941766275594498472893701216108014346914336451124143466433968080238350339045682946605672209513691298372195413029496424016800477330289959663687574666034773533305808590251276736512657272373179546432281705288720120488955726576531128403738448520257343215928347148577547137210595198552870602199013940304726780872201440689644363993680630639042170917791513055222705932906448834269381604326842719217495957278025958438302003135939292738922245614444144712532239157983988067746921836811895081473300976944195282687626210808973492581364908627062183587029301540381917068399422000155951252314731740347296110336711530655297849315108758096406294220424126217517434397890722654674489360268958657151627047787169900580372534984953402738301373913649420723755006667165664471795699259961393463054106020321453779435260651863828814243339982466052961643860756576496730874556914503072689050580128433442518688188208310101169281842868255767269833896065994988112146115585293947417702079116772587611112515075935110190983583683794125789765003195516395731744382852829304672958888512858610955570237848299307838978938340920594516203291213470278028456152750855456799082417116991179643892072671532277521424170694968177909524214839653397982036416151543607624233257308883445865884874061327052949354918249762904877700539847320903082385196309135991640385216424896432598032994233370658354586352669526556830058871802587689364331746046448183144526062699249384110209770333712774045162622117768895985378667802955637421398361542494529634835291368141771323659287549028010457584355664222010353643927167799782702926039186473585429899101026445824777572342881490255626555845332322232165658794096956043806188168651675375037921359912003317791851444883255661712943306583910803584591254442865460167656547055286003701391854313189931139040217664013440759233653756260154758448800960314546746878735358955191651725536381074333516353699847474788577207649754399027801103004630416103812219601245232656509237418577802992237081934035822319563169300221700760739179436555035705291285760306799556804402408194726993376348063053642545783632434575437196312787245678713224755136862943742641333215187453659985660464087971922526032299973962710915670430645181136892450315247719198931892920703659734583112651498940164303430515051510201127444711841050628282087018545002101638464595463658627425096817990900738934466836571666668674520838260633557435670859576140468276798261797334673445661918799707391277227366792656144783574772940060778288789538799640493496319635343910826162166502869143821036418902097290087787513837119178328868655297448028782970761690759624440482010989392258671308503476192111273194547478856475664615735867995437427342559414175518196799904863134387950369581254889455701783644206340639397556887579505617181863602705659140450264377472945271934994346508831893581282832064264011527773782780747062107960)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [233350430403744487384336475,1399409925180944126030008737846831734999484,10884043258167166261410153625189545310506043842,17038803896423976414816845927289357712839395780,93912810349249392495733117605052159635465031928290,6302382017583473653136426362786203615202942461342224239082,4199238910695999567118928202219,257529684611763422144416236,769333742380795123673880200951533468153792631524280815,186107579262472339216769938872158374399]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 200240590112294809989336926344229151501266947300978405905077019155074551575009532663337998680146217742024132361874852483759067476318813141999361368953196473184276591746510597621670177388502779762094057536040304687805473405781761473856254985821288438570680425304300800114974538301533732780549114264885585830873859133021855658773599769936963477454690162392641890035518281408516953792775338296978986397300697828050932934599877817329926602334556569978231213849785581232681072091340303524757304616746785665684804639109736407642538991529714360736365328869713163980094160830912801433620316541841980744439948283236827424064741277940208598637993633775224864818272741024572192977309745895507651037435995957663207899974584762979447716341825064746831849122650091865450295178288416429766987746192488121488620740969429833263510296908985862864204248499077158169807218666532109337829591139952476312193206593565969792322486786322769309702726677553974621345631276443501455032918307767840725615277298691534072302445057136219611600165005047726728508724402881471539503018597170467526551991734288338530564738604870392567325648936748532867424874630970813647434205041578946053708987484104401867122649369138890495955820804231917119560933353771499512677419002302506301582847530139677460928093427905312303296380411404922006957328754398746775132829576115243769604348937100719784344378036580760524620909874313768172216875264981169260439442434335215135096508681772225317051070439360768848611404139910337176294097498908533994695709957684321867848068510317744237863292046856645143338214852379312848100440939189436452320178338405519243759386056800083887301533363479796338101442092182684094144531192722119830440195032309272970956212574364357080567372867657896200465740878817900110671768172606473154452120931391774902611210104529330757311285901789322308170987053546799653167701299970523741359085287522503274508689277520598391554797510246271566938089430453941012680510984982379916430805307839711351110291939679100880848857733351881628925212687230610073274061485288557591846310966924943448222333339268811264646921291071819914153412737437954262536931059961928510670964750365667640690491776917332887053142573478291606557167035114352370006055274587060736212237261142325696691614864694645604456484145934746673225876485968141883926634286783431463808764737520249278382127033713423501345436358799177310757013420076792640014161631414471086141786763484189356118041927746657930879508747770993429901686565404293837530964530955376652476625463944658888011707624837037238494453107190489094054878385811595930897459891123645897544545944202838139298024325437075094841763837663939874777919299470562034291161847802204391574437793524807651324823015932687713434867502394495693658719422533713110491170133373355794671024501038261)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1399409925180944126030008683803636210125451,170826406882439468509522522418854022045,170826406882439468509522522418850450336,170826406882439468509522522418849237927,206039913683939478554197982272227036090,1238086335986851560501816904642,2941491830782053207821417991139,1399409925180944126030008503655243402693604,3654553757219497260254886775788,11463966107085215056367944834968907664847260658,605595697773722435193553291971116680458333428268740471726007569407]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 105759067496266229186599228380530204238059045530879044706874551747621455955571067030412623628250874035483221050573620802340467034254138979168523386795212603620821132485068929056019829785227481556775811037808806149925556230636758491219760212048555249896637498714429213754656878699276845820146694615758047544007440796105050548044964627423316261001883383332573262103079934298500424496217078998202936829187543369410387639190713849819184288169850111013850149234708888250655468987431805778908193600639108402317824918121529686579028358169187560325619369003184047525203242115691372283728075972542463677191828447622266616971017925438695353478530328460404489585724481220631732961177442425836278880140679654576099637626027485330049544255394210014601269362716154831644504436805073999259185382106749458085375272101675111053504717857633510598539297739369598461873768434091845788589909548726844778829638416976624664555574057214059028116650560109615853869986550503471959163852392613559301689819305323826525138276330174440789010044705736941263626930038257996099988245253869583470709341727252168453803862690394279858056508759296766492009515259772934722937886199961933826464166494165326904625364394499948886827137522687091714191541649044106887527541585561475815428359202994435551018020417636370420195306336168570490122838676906480550836976443268159940214095052213876874209177694560400547708418120797070597125392195823799309463350880915362647075790635180381070567536054170713215283382627722017398265770262686399523541826303841199002005709924637534756941120280216685296979132149581262336844956836500422680426733074457497223053914898514271750862960082933530889757616502664992760691630909391396942933485834039153187100945344025459876614037543305601231509673279888818702568766529034893541344294212417508023331952533072977013337582097338270253277831731285472190686244392537867649562919966915964064343949565460500673936039868881432948844322355265627821525507417914950289642311271258586951565855116773758498352120654764782464871872127675694166698820230171729407041050436849053650871047670236512525376725261737485620689377147122851641156535587310964463192975138351146222087703356532322107833585285215827910568276225291014012962459221086910378819433476759124776477759420725023658363003374166427525255548672950660790836066560397462296754607098679280259822301321719257589253709689576016918164028971199087855955625422856274802669471679700991202824062525975095720782131344626991533055029008150381473753102818692717758047436459797024927343630185921104358565623287076334134465876160403476518733232606442774423912698118566726465736643998392391104987019257235117793913261798372213271362981427837522700420191580151377514306864130657655889151593167411675702616249414203151437151224990712281166886247857499132304671876548007789879498923290055447417807403152466869092039562105149272771719207966)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1399409925180944134492637211231412219694121,11463966107082294280437830547423577469118467114,275659882268902548737281067,34535439787401395227692,11463966107082294280437830547495639467645357101,1399409925180944134492637211231412219694126,11463966107082294280437829661943806747909442607,167502525477800362327216208232658160689,143603999833868294007792472644036750243818681551925,147988504745861002762403527142185599302786479180855,149450006383191905680607211974901882322442411723832,145065501471199196925996157476753033263474614094905,25477222166718015128097689085332541,20447115340175244891023090726128704,15416493386689754300491601089580098,25477222181232208531357077693975619,15416493386690197022331776322161732,170826406882439468509522522418854022216,6302382017583473653136426362786173386891624997487244364873,149084630973859179951056290766722811717080265804874,143238624424535568278241551435857679638456535632971,145065501471199196925996157476753033413026451311692,6302382017583473653136426362786178224956411070976717245521,51629113488043816166493604763944035242325488377653136313175122,51629113488043816166493604763944560194193142568056116794018899,5338586180155939026085121814046814645383091162131262773772882560339028,559523178602698098148856015674263116026533747347142765137476865112,51629113488043816166493604763944332385411617186900622629456986,51629113488043816166493604763944332347934916778847119555742811,51629113488043816166493604763944580003649851813859113142045789,51629113488043816166493604763944431450847499039719926453980254,51629113488043816166493604763944441348322593838815428372647013,2823706820818984332387832841901873152542355281484693503784800681687450140394966139,2519868378660266635596382577239076081844654987556156439074810643002853680820145277,10304702164989264845805377665027198,51629113488043816166493604763944589926518144929661322786032773,252573928623278292400632431446867758215,1399409925180944126030008503655244743068808,51629113488043816166493604763944372011589807369686448794913930,128258232641893813366653781900515778686983227067532,51629113488043816166493604763944332385416192195636675698838670,34805288373654612761776108930780303,3109834742898240070094595476625,33945288092232380042386,85080896402679372780652826090961947795,284985478012763760121907837063620047568472113270028823131681238406309336239266,245252951054120384636087392799660199076,170826406882439468509522522418854022309,51629113488043816166493604763944520588574218563140161117670571,51629113488056970171894997194959110231641674434528743169936560,24340129601038763005572956227259570,310731423910927149884263603,81087938364829725631864089626882395316,4576211425201867959,23193426197071748580196957237004618265170215999569473211172862313781248063377411361981,30992789678531565426005931521199294,3783299521305050683868794801344,769333742381072801396609788928914879735493071415430337,3070215825937757376390993595587,17282494877266779267425920506842309,1399409925181409604783111792673290992798929,302267762221753456221342930,265992165457110434102791379,233349397223933578924969172,233350282775735508039945429,11463966107086838114607736369003879952896806102,93912810349218155232134461195409043712209249127640,20609305227072589123330794281422041,51629113488043816166493615397931102706524563314624099855879387,166837667982018872508696036822754446556,1687995946017542724742188712394883097906397,16994202416662037387329787349755798379667639518,2838528208241360805402049927982985204747508489352654175121621614899796807533513951,3060849019577007900615306219199665987870464584191516181849915515200830313410481376,680641837260637130753822843051913214610657,153552027870888401300802786,6302382017583964329426474493618205224784597982194095181038,2179031998089011244711923240203,3070244840157428127490381040909,3783298311641271234289026452750,267797589766599637363721518976392936132134238662050393556157653787156051807524,2387036148129485328607315807542,25475914806526223793726146133708128,11463966107082294280437830104701719703581773170,3763488853161065929439658790259,267797589766599637363721518976392936121254507516481524031316750725771252288884,2297547567324619540383126286022395298989362283599735279637657267640589236980239737,2466209908686827208890911346042,499301269460948690666638715,84415795418963151149918903067333938556,246086573034602850721801959287263953420547117277716877763542640587858719821185,30505942512520507678364206554205571,16514590362005230003101709520742533582202366571337553713001105223120524903707096698245,93912810349231447917799927179081670658971350781322,36602375933722696142220,1399409925180944126030008557702846643621262,1399409925180944132074785572037338782944663,137392484038057709976347226539920140232922506251677,19554580340197813196761967642103199,224887063502045025833340321,422945697694219569599518787072015469681009011357962294628009627045,11463966107085296393994794774761406451002822056,51629113488063913865909599811233519524454399929588069930257841,11330150738882840634184339367662796173532220856,37192960009647294959034,11463966107085215056360691132189036923973094844,345595399722921456163933274529105124351754997631932712344841180406039464332734,11463966107082294280437831137827478623373315519,81091264709727376477944521111415115202,2786653352263043149852290126699093021761661829060345000909335389954546485078150595,51629113488043816166493604763944213480302079748873035777723845,134104239191217425039468521231380910616055120022982,93912810349245406840155096366275108212688313470408,2015941206299466553113001650481266304904480731845607192476220066446530361501896139,253907698650631608804507435111357599181,93912810349218154745346704217716487811745217695182,5136292785789890935826102289687465877408553985055171419763256926686686,51629113488063914400958699869677704178092738770673186483490279,232516856266223180281437057935506300804236059344119346682627012106228845006329,12750452033431877340676198979905565097022060035045167829291453444364451275177123571598809786797567]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 3457369268467266305918627304740914470727458520961994300216167196191831318788326182572112434750198823225087935062236381271897476332323154897562418140208174490041328998640138963548168378429648790323369453363751490121034281129290931671779988859136587588703104288401798314453867891182313407037468953819452922284832392209225877962621923065595908652737072906477682764740755212403695178494219858667583384806535133428813895027885481872535100926738769525684124359287865747542726567190216599629785648265258961823344771391355060817485611931604625893059015232599632649313295788320289720338726507717454825986545843342273156314618304236600065284037940114063732769099455926169855628459860427841731556125991895528342840494235062398463036072994279147223628243389210486278323936205227983437981217948171333904636911406565993300789023455497938438624323117784958182773593783890497474465659951128251107492794419004043086307398862075749091507329116513345128785894886117445541551186798393268393307246110358496420448649338595866697513426693397315957816359908340678866905671558348230027142036218127575535197429736872005012484338924499784301968010976817447479723988871783917432595683233295465092453497385250876694034247534018800746797229668530223555951783007900974339651150595208358808560063436017395533664124796432537942008287815050563887609846001319412727915751117319565676685133566135077033112967666261058481718191818934296216160889143691411493946683598041044873037097951549341429175918408310693550339115196520432584543588395710255200309433183181339919117224961928842388728550251082457798413635552262679717845065517084468775657347819465701913836802607827384927630638778814660983016405300058991434418817518407827705552456376463894168622132911001416731686206126646745607363957162755227536125058740744075047769127317722498130738017734011795700426887012397663321837528827669460569110349324410315157576220329505791754032277488476663246090158351302038930457102615157082484205185486504592960564038016442819283595857179491412781223422453475663272860236887635322491203421021030292597693255967158841469892468553516654452998371235170779241145481582443913954749432034430848295166910166817901343624416672930413822333933628457727158650732053035296201775467325740720630475546196581416827665105991265861321750215944865736401056177002627276815519048629150346852837485402004250170359966482828431253300858903180318398571567221981939293680135425086113435402456080845553299886943035607854541740153823260165394374333501478670980781367994932875403427344202786094950504435672632083542878917823165176214077604921126782586023331773315995213871651735287703159480117660122633847546340958729107471420199639852079369457239109857118434468568908072282605102434860980975125335772579299887395303909667461639978346784867392609033975069201026812280891645219999183992885489340220827031742944672274336102200545022785260762780288074429208140016381949968161943592849894357381407552181652854313033484049643447991869474487034566970162234870534315510642448564758634182922253342569940547132595119639906255060275315130029982956650255900057193301021065688687261839536508180949490467617593117925296644005233081853134048020354830069905502956494526453304477383564697537128805114299074385978641462632080864867204958451101943807710332335441166299141006437149135151815983269978328512257056148812759428685141863168843220458540543318145716728965640133213574277477392898620834288578480)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2831169084378943288244067972826548706293716691783128387281166170419895353746443779,160191284624064434127591094443447995911,28383405305935446713616143802149352152387388879811947568303194574741622334,1047162827237921888974830799373484740116386261179625589501295017697304988725794086720367119947,11463966107085620952167370161898816920494198348,11463966107082294280437830547423577472608128592,11463966107083916982153311128061797031536938580,6302382017585302510253326941326241313443813689579434266197,3464771155511120417635678084796533659660607936999257528042990628425305,32912270382318639206072,93912810349242081741766206506064901093462823751380,1399409925180944126030008503655251722391362,93912810349245407083682685074634839724691523817283,93912810349252050951734593375111679668405696122693,51629113488053681793200109639480718628906034382521363908317000,769333742380942132967712128750692142765472688446525257,422945697694054942035915610226233512612088444036531051539486691146,6302382017585079513703670062170898021655426292531027595086,422945697694198633225418948440944159276776211937569638882831060823,51629113488062452944157002213585126909324822134818557781790555,4209129131350365186308995207005,1383075042016571347487683309602540145266529,769333742380795123673880171238550246068510517521305542,16514590362005230003101709520742533589876276126835149277941092385101702211677373124561,3464771155510556408378016301083278867017809790225019402381334229602281,449274373262177293324829897825236744805088112751432596404741853181,15603942084877519145232897987566663936267653532325392068631372120013701716961934495743]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1029884784659946187579894746187443078583019732652492392017632001333964686953693553863879737344972070836012551596667725009960511752649334925898475736642690024078275844192061175813540404249551796347257540851514818850229432546923027153245076091607932301255593567744601185625387310503454371743264606787989501557805550164431617216140325929917334019078953764406604232549624467326906386849159501920351192073141954140510277539796549515732068853731133237395534031343417967182788672841963626089040193599175318605001040984471503223047559398294098098024759832218494945195738053389138871849582545730777230671552497700903348600880959787871062119953903539928801548881107851617750442480613235474334464851203164679044131060037946128692575357359151118186956860586779453083546777395473817392138340790227166041253336826005752981955231889366611108065712942121237223633535074497437729831659977250154406924527524354835079390849133357601634352877937986173619894071456376645016033841187566208504451131012188546855409566471388231862048775306116426888597539818330028415427227151296620980234264721605431101467208954904055165541417909769459393661953275309123270352694599345905203272324378953218536384993946780686944940258492465956718743724398167611187966048481954039761299621039765716830098718218122974572864938588211416838644407565404370091029050435643373088842838929224855243356331207087450842803959812745564844739265080419650615598867295451007801482605138417736437706716012493452250155488914150151875935297111301988315515910404284463005474129948444262356328414408295727389591617370608658165060001871517884375068217169876407485334448719169732527349538883849333079935418926563456097532588300028586828458850775184073134736034842274716902297649851563305394926636814752107734428728624047839685384375389861920871991054678654792086903509381400583773950380345706666450677416647495405361394484266792469948763782786944932598712729300001342988634236029420905799079102887658837337643663664083045621872507766954942976059060606306900676768920764044668011896143890300425242092404149509992459169027701941072106776807351738163940338482978979816202701043178833274248562005616026171971373238856407079819358750380364359701830507948282780947439967818511715474872766931793658932124545486853973162026223721164267094533724893626012949955739129748774635694045922276786729878730092107400459813728163391556623016270673672911297505931884447849872012148588699842398649125398607456667406072713804725772885427712671533541828610651598938464136123623315261871650883949969160639409265141038970352704605057695792796280238554828375176487203396298865871741404222194080364559646158123455150392780426956337650766839838641544458055829197172830912758847978821945579309724120568592825267236259252146644986058993984254118389422684597180155761374277699127472055769315843110766871077788783425235510815016396126494733236178233618629972509495268132200841679091324690024)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1399409925181300666059949845177056780800076,85080896402675740247773828800002216138,93912810349218154745346700590643340584534975303937,11463966107082294300246082462992517929624555816,697757010924810544825495608552867367531033828215201723010311377207,35340985710513456881690092103037033487384804048542559108097687204519596367,170826406882439468509522522418849796437,516740060112346741052826816927772003154503160331148906505259864475,6752736410417388764297525283421390954696348854431976046425555218653766883826433213479465537815655962632901066,2838358848647290720232563236274237747447197072009227109246428616171731647074762977830265871941830539411765953741317041545548841152169449261750432225660751311797495148204538,12283066324519473845296321977808334224882439273032287304164292852946457805966744831195737904796159]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1419602678186350555166857502889082601930999758140502747342400660064718471234346861844792155485576277690439211484105239535560295612421396749236212160013230604586497968012550825736072409875072978598663962198028484713761569531596582397957178823975919166562628717045206630825513219187593149688004346987045757410761454825621275936655585967130758357813006837532420282959192997565694769863459587184309890342782665766184055094727199077261370529011160028262611494634650759078348255947779434000206098069928594156193247969655723706606711111428496660995329311290269683295836190084777629550739319048802451581944661650327253647094209791216888975982069804414566958656680453509606769187157140287395490900852269292470274221608736501438836913670543827796750471354937084446299106128963168707165628447691418075290782332318864668023127094076571630143898108442672810980894597797766780011817265277235528358476549467149133852704777086883462595572682540294202160286417950994521557112469993569380426964909178634431970227595310188256124238157102644678944238575203979851135219961683804264845982320194199954155714710802065893462836173026213255911327211983290776365916409878358495466373337220168665161274641405602814979740834158516751228093078828149067025955399847781968529448537055973995620726113531976797640151450778550827977644695171288341012072037256535955979941086422741311024878796030701565394542920174980416664701887085544328791951619082561134592153714552922825647201925486710165315948300358581071322906770455172388008803623939158251869201844018047070042075493775783424924531473141918083474680621088455639487970788459525641827787003834681397459987075534855405334527193316201652777201706720990243748920081406477649048785660898786247999020645661246412649686825390427266894561122770256030054129474253695035820768591476972571382937375373783591273080004677255887066365123016794482146368177918527881813529973819985077600805805200774198250082434660137646168766412767650340809474895419451340626673422516742120435891145695443919089827834911808953695771775796270727317691733556256872819550971394157167483574827398997323838954322837729080043524411804241637303173175240138648350369945959711942863923313813121967261000768008814381718538142170995428536941207604832487762644839577649855246966149968838208410938277744740328782297256515708507769458827137443072662445117788200012569044911712541470899254050690048166677784221658521282836687021783478611884757940207144293131712519803296941423990235779215392962788199794081840141582791344798861782887255170681831777403359762888962778531648032404394149294485384509724424293664335062645734024616370510666110416806371994482864212112003971575643014369961594542188727449746500169360655331993968565050411693631001460291461330385950681056135566987668834362972832007643656782077089042070865403335065038683674269545023645424829)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [25477162755274619536619973285171838,6302382017585079513703670062200609791819603231307786179319,3783299521304600310704133362424,25232407009138767390326226687415034,255111833098654743228502781,93912810349250060679851091681983121719363583791871,1399409925181449218864368924864078534333187,1399409925181498736465940340075074499302181,1399409925181409604783111792673290991457127,422945697694054942035915610226233512552661274716820685525036913513,6302382017583473653136426362786204824128545782228510364527,1399409925180944126030008503655244746380268,170826406882439468509522522418853139437,25475914766627096899858909533492206,11463966107082294329959061405451147548804174840,37193104124863022027770,127827493559316636837747900314146086439988557272859953547831299162302144431349613606884347,160186253972428196825429833474640073726,30830530399284500837720662952793087]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 363078748501756323063290093540660726001133039940605297761201432664707310712438159551549429572801249057402370257137015472414502709589952998166974033076784209473695784102096247856931380440686680691936170652128617210306380341104553484545921781840409831757616570408460443223488372623715892546720242598221395294288516816498578918396293119426681157374251032964463528690824433471086512350183167420369012895752344083231814501522042292532441748816344860680587193890294524992814473348477984185191260182264483638490394284529607586954705073880005072368033562950555009414527615409539334727178179575290745039009727648438814672791562056922281222706072856358206082551152635181655267736177410352251660825926870450685601474207272450065012134870663864598099058515670885569312303776381731600344280854404831826947574211874531167133648303423884687021622756136064350939674145769538091446180943998436148570509971519368097532121638950530964752881702698975699507677100685872748468256149002744161272194549327458101709786005872899629250419200616903245831302016969941829707031809320535823674543212189323036418978800428362116707897686883019999089858471190304290602121451773534560043517578295317633759253321018231278347466717287239631021988995332842634453399661236385014957347671247089697230289814387988985238750764930157130895103344349716903502401277578039311381729216595803337012996240065104424202300907786351698049044276185612274584751653421053439843823170762414557386303631163242382106457589018353283366398346100786225221467198064861827140156614651549378625059613623019260368599004478950133013763940581034830512974692079502203154716484512840214515501868478374200716595262478638810207930164479265911971197282609593107155924394111719660065297881930829005279856512010758657323737308344180014051727619541797938304926640590234092517231585692313463227957223301308398315496178004658149286727411760270313881343025368463821021293213368915775354821854789367421498259053904277470975523597320357956491277541369436744602892991603998613931443838992520605320134234726998024792551121670318691726262387298972958642412160566272963431680305675439073716473758269016154369635607665014798321687646925489851156594065376956263884216260693303852750115963176234294023667861575737649115882113299338956047778759340715047298344481291451131019565629115967660566290454987322506995046301169004535943511786295151637828780712632471227245375659145589423931982212259908131386241217879034717686472850912961139286991913751327576347459395973891240316703298942718461615699226374844518225675653652403420085090840618943502188656080390028921373860493702931141402344669488036974486480226579887611193324933541002264054470680382728910493214139447820890023949623648797693138492000013359032870190787452352076145227113843202990889033985354485807976205168885506277408858826644219057177812010404040753392343874009834206802947700)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3763492480381408793662777611264,11463966107085620981888811437124475180645536769,11330150702989952705340759739331250743233926164,769333742380991151575155036889722874977978910071772181,345595399722921456163933274529105124351754997631982210601975916094104282846230,41634798734996190463891605581933990838774003112890688250085857188675114021,2831165460023433276811701616087863689372928875735539776937906697670682982579229734,1399409925181498736465940340053083728401447,310731423965091317998474280,11463966107086026748898948102205626668493067305,11463966107082294280437832318599243325878326314,1399409925181261051978397547040303096550443,11463966107082294280437832318491156934821434412,93912810349248731289239459682482145294659322663981,11463966107082294280437832318311008548458877998,6302382017585748585068927042950739961601640107202326320175,1399409925181261051978397547040303096550448,1399409925181261051978397547040303096550449,1399409925181261051978397547040303096550451,6302382017585480780099974089154569579406949004001146328118,51629113488060260200850471300225723724472764971250255964689463,51629113488059528468799011796426041350342504863870098540614712,6302382017585079366682412853950668398227997489902235702330,3464771155509698085158221437258557305778146101453768296509500303103038,1399409925181261051978397547040303096550463,41966082559642138408438830477317741309532477245257809261945070529365627983,769333742381007491110698871156536653005584724821300310,422945697694225575277887542860871269823711991362719017190187521112,167502849421877297529724933387333325922,29856974740725743968921741038113897,10385851600773387999962795708044469,170826406882507169978752482916636218599,170826406882439468509522522418853139688,769333742380795123673880329697297553815164075208594669,10127499867784174371155631035748863246329204237691906675953,224885882910272572060259571,299846663108712359662408948,4540129834176271606,696982703249619783403615970047619809858807,15416433932924067207234252601513313,170826406882439469247410348144794195299,6302382017583473685804199986254246304509818416343260255589,9342862150860839275676157357679523333290682120027137365371,57423921817971293508850474355518422984990284746862629812894538125844738800128338073085295727745454807722264155520,516745081867300844227346830623189447332480476613785055727593280915,232516856266223179477943450027207492799684400222653670102119708656535979218395,575683852361585481080088366030307863144522541870239858765961849019369392177190813262833977159319485470207]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1413930521791405543714419555234899417573222922869375322046879252996898385755754147630714764040093725390357764570965020679589324794192220807782140313182924383493374373887866703357880760660095005979800467956593399046436489190418955770153507423911704600961291493561166552744135320402281996267711260438632216836323051966673160608562322569548372179034897460652174085691178842512541634563016588482030386421930456948091014541268686438934264385626612480487448695374250143759224144302335102164061800386336832201179018958843832176319243768613971328796197410767523796778230610484172683149906312630572543075881387125724446422423849072630360549125799916142107465416538241595923458420403352235347863261050785835039139087753938597676939699571221497379212996880489076882244190752201398781394278091836618355858880073969597014067337383088236826213924229309969815784187584029646978628305559872466461186062551454535656043091374885778521112251741532293640902017044953147228785593472295735186389461324506577324222918414253110810306988932711443937607464219045792591094825184897687467295824393886794340778569874046751214484357797290044418275244890769282810548148808586226154710540661281564597177793729032349710894059087399557062765929355208194846141266502518377004860928272565681720676102356468906447686842188157881169208049989266623808151353276721433513919440876564037932604397996670855897610107414343990336402934488719173768644726202212239416320138564667573388003359492994825091169084693250443178145779311532346503482558797721034744939749677362412662700995341769291411622650299743388888144806164638198135749361804568895195469580080799461465960576469615997204888407580744021778145418630456488140511363114523987114445988080977018729099526001909519253201647548395078175397949391336345628801698736912257860634319246840947947084764170774804017806813144071732313537091574394451486252574539977991681509729537874735307835045648088521056496346579329292448742360147890992884200401590620209858868862328026253227509554032895716498744302834362148361551280141196589190281260654517757378172427263763179209116514264209210703816168798382499605599021518420122915738730021802440552283446675117052592961297792267722031783681093467403089849532039050418231712633705520526807869128287895501884262591199671126153322713650006476885772497866836572772379313263531574570602373111302915386668101236821476278598749230497946746320267993394251547004323201255966560825114611880379627378983898813177420671367655763581059649842467445336118983123282089013820834991761836502889313383115333173756805554666264563798032026583729048870796269844366410735440062055012856094137689533252686514751037308583832030131889787406303124841780396066626274230103898079898292243598362940503610321269207181062702347484134604848369380437039948282765235660449269873599491085514124882869194646719360900532956232357664614332362458194119000634510161918056913387908987103044728116721954955346733272304916747841153897593871663713957508602276801639106797011654794799168861645896233755871925)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [6302382017583473685806858523405177201358662926148432647886,51629113488043816166493604763944589924099701877601453183129363,41524370793447541443292649488137558431534299185773519732367991401700185910,1399409925181300666059654679231090639427383,41634798734996190463891605581933990838773516899610431123777357711907018569,1399409925181300666059654679231090639427478,93912810349218154745346700590643646820508174636993,1399409925180944126030008503655243135375326,93912810349218154745346712680197225109737432668128,769333742380795123673880171238548178844096413855700965,6302382017584677953267509993479931107223607485643049654271]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1235416346191809825037006484255819925998724780338415087105660775033174153491940450691953411257765395016410634657074127828463082507735953013097752103951720099016108583869020492117559972922183299144228504466885794475115373607442563344480813624472069226534867024135754283135031264008285888126329751278174520279670855373218799366944314651117733476527253567466572371902610632250002017114164844918651758171441696269295604447664759031145803443241440166826482552785606971985777489272610555398014085015942522930335701268785440926283455816664801200710467584260298926427557190724349179255007511966855776342711262698678692710536482889655773714597289295232506408698819539126354586641271806150795318170096514795099568686787045644241093019297412546599568803942800872658715264724370661811317144985669768670255174415365126176603291605410098097362009405520370590791062482991899374619199509676829299495081062990521473455197456468283822586256494980407368749329802403715769338701092841625557136957084218036182047285160936238804704997499246505634591807399179518409451455199543986043055853571775883546524005699920561071187517225691217799946504565695814643465288875731782805011710588163799918186298268598372336419991764123135244971369700012653372735148110725586027155802009098719387473446799612786435188902874022194088069809166065483151312174301316240877426020184594059358753447361944074719916840665333137521882994316150098800155341925666516007294056750328900069102909538725192749374432679465893315862465313549283473489821532501786381186415783862215316875453333795243773014941006019044720931939691268574604821398496615153330840914681844534430925408234690743016315903606358097418399256737657026174704729533497997401697762321239638556149192140971549722647774003609990346539483632562834123850785335871683351500709438557176362093956723188817724301206556774376785537932251207330018116909225003617425590710147029629841590236411611079175271400296932722046134899461157465596099650119533822193661980565241581811110397020816427079437290678378243200661908544214465813775317358930393990838038733294035884060175579595093855500864458608781469318476401798605831180042326108282353287477098964706774200697841634104386557283561365159775046279919404963366944197913469329426800942702522219755599780078546273833935692214216051427942949479165506434126956459647761926420944133863460464645751520031536737647764459080967334720736827803127680957553995547574648381969715308438635968632403120247785733202153791945703278566958172057726005619941943242430210394509624165128737906736480802583569966161333314119231208393403179613460680520792389486476911537018512300666282645017990361936448317938687277359844044093729968675419811514182582051425650216683770126936515139346510086307008783349759986907199287797058573070012510943027283506444675224017235345808)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1399409925180944126030008503655235885717806,11463966107082294280437829661943751764543789412,769333742380795123673880171238549950866579734826572138,93912810349218154745346718724826323112505435216356,6302382017584856359234415718494347839919162039049730349542,5068892919122014429131270144688948118383033461924995455611768348137976,5068892919122014444108373771637826263781150776339253600197462650051067,1108275398619519773802232248939112959197487620362518359418865756136821800850040636336415234559]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 16156448939887952929173417499468625730975557723315707388866915112233133918100680167409515789679237989704421732351029075534773270262889334121758710786308496427820748018215194211030152580314701304880065699666561978438185497857757047276027002704793889979223692575249294037691527162417999537177747200811003012512427658071116746661121913171176092691412005274168444588645420089908426538140747403871574384772640324257233603332197406080527996794070962316896995353785930933462815612187618596978323497603458175226970252167285383131908422185178839260510342784783956351069461204319439523527982731379025223475648983611636443978656061836524628913981977755600358475917006809505466643439559637794922800963083908235383326609311321424133106460079560488924770125617540309117128627055088060301850670075565952243187381834384923878363978259245544695123183463439223431289128373383294787720116571611585635832523802177679843594555675720212355796816865889997661018261194144576956440615704456171566564052311514541422135456638598349552211800955755409624568308108370717073848090040481054380732432109266707423034743685590489992705212572707642731273300130064200575548819267634254182516200323163934079544610339305725737708222949546887631599440696522064865463857753481902289455020999947113975741049696828241637576195522140117244050951583606609078758001313532741436721881417852114609224638017673416084021342158310068766194915873477157666958540438425314870612413052411164788328947344459892283644618047542657260306527838663405186905604254231852998665432641125205529233878165087266579985574459919897317594337764109129698053171584278098815239366950883186809484802193468865200040307206441494417283320229246158730341636756007282824759324904077356961193780384218296485667136717041531817108506914840415834234405180577798706316664443171426914737933522546634331286985854248111376684393680684940165615182820555018686666545139659078120141579528401416822320864087544210914919603155301119081878511405768642145928189062295096573004282881649919994042196987593098905867226443424756320830852966962827432290664535308357022434202236438820451236196647091931402108181523757237047307356047175393385691413610637789095603502271829655503769989295062065618936353846912738328690316789516771863136085653905114991036739900385732687631965089538100242819695994243539452191403087493741827084265190747056560205195355868459358223660777568299366260265054086159712768726612776633123772807549537188213828987863052838558276076848240469914119755433004899298463707216368960837427163639409143131336119134209510668610084474764379517196921470106251036759527174814984882134954337979004624719815193748308548141342507880977113984868644300893329800797811839083058865001479653269238558415497914760795037522135043536792895976686968698)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [20852832871391536683291323537480563]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 372 s37 23040 (Replay.Compact.unpack 372 23040 80670538191739096766993568043921686439921748524429863722530294131019528432303592928825592015506675062196270432170068367250152749390050270913553138937430223615175954685716529541639128159555670696657002626218980633996383282549228305949715276925422594627152284132840028702851285792889002218868819315403493864240682744868329723849417069256445924696179018256006110714941830312997313077261301853077742958726846440154932159677626163980829793196843267301229514414599877494982290575148561406474884699025707682810932760064209113345857926118337884268403849460581447595983886768383981099571300567996052073495782010691260311794214205611663719798334665069385138468429709207751564981086763477680644322932548135867927754038003786322620976771094722887513002568582555185171245479260853029217520228794024315993268081139362069422232226817608770245635188123051417614852409908892606920918530276541683131360023821270683490557798362733031285420398401432922109607655023802094745819554449380870358096152001270794839633994609145424427492303272349737312094922429777167615331161340153199603361695564507331494334370260360202874967437321203548693202457533005260114924797249317634513825257179776499622007796655479712624184162371981506230361142278974743008705360497629419872086490334446174709406972692078687730190789221494275181240670434988944702391974182005851856318714825857090778884049700416295226781984749271362856196795130833254822812850706701224290879888526356771024877932851420858838147574819511482502354052578120240958617700065813520108513753804779730295952163870588635201838929108660427522851613128544365930123254433716666026843468720892706083365454334172396876312734085023760580498806552295217286312973549936938259595486110374398444148706665468057791503732152838905409442391787311102541380612121775982439208459382946546697528489193307853500051614050412299968850632015329341960253165248122841777879598946705866896602259627293285061960131617424773797073396539163347645539464908943444882438416916469897064756439560409373520562501)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 267769206361293701929571301277522782294840382791749342048999763229245240770560 := by
  have h := step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))) 23411
  rw [show get s38 23411 = 267769206361293701929571301277522782294840382791749342048999763229245240770560 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have bit4 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 127 = false := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (267769206361293701929571301277522782294840382791749342048999763229245240770560 : Nat).testBit i → i=157 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=252 ∨ i=254 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (267769206361293701929571301277522782294840382791749342048999763229245240770560 : Nat) < 2^k := lt_of_lt_of_le (show (267769206361293701929571301277522782294840382791749342048999763229245240770560 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (267769206361293701929571301277522782294840382791749342048999763229245240770560 : Nat).testBit i.val → i.val=157 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=252 ∨ i.val=254 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
