import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 25840603766799)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403)))))) (.fork (.fork (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 117110136283283)) (.fork (leaf 117110136283269) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))))) (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48932092846101) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 1269787) (leaf 32437673631771))))) (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 6862900449933387776138)))))) (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 51129237069845))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165851) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 88521357615255) (.fork (leaf 88521357582479) (leaf 122606352326807)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (.fork (leaf 106113677910161) (leaf 8264866511433774596240)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124805778268291) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (.fork (leaf 55528357404677) (leaf 95119098552483)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 25841275035683)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628003266595)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (.fork (leaf 31338833158153) (leaf 57728185999397)))) (.fork (.fork (leaf 57728186064937) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104447385737) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58826892337187)))))) (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251))))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 1417261) (leaf 59926403964941)) (.fork (leaf 33538393350181) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 130304812884139) (.fork (leaf 130304007577765) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026184060967)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 97318524510375)) (.fork (leaf 131403519221927) (leaf 131403384971431))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 26941189333009) (.fork (leaf 26941055115281) (leaf 91882494649641645491159056)))) (.fork (.fork (leaf 91882494649641645356941328) (leaf 106114751783085)) (.fork (leaf 132503030849709) (.fork (leaf 106114751783081) (leaf 97318524493969)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 132503030849681))) (.fork (.fork (leaf 106114751766697) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 1466419))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699)))))) (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 103916265447573) (.fork (leaf 101716973625493) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 94300641436780481776877608) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 1531963) (leaf 34638576050203)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 105015911211163) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 68723570745373))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 139101174472891) (.fork (leaf 103916399665325) (leaf 139100906021045))))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 106115557138605)) (.fork (leaf 139101174472885) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 9298010295745849426076)) (.fork (leaf 1564735) (.fork (leaf 34638576082975) (leaf 69823216705583)))))) (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117023)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 141300197744829) (leaf 141300197728441))) (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 7121298999747529801888) (.fork (leaf 1613893) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 44535388921869) (.fork (leaf 42336231399437) (leaf 59929625469003)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8855446076609906966672) (leaf 1728595))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 119311307415701) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136903762043093) (.fork (leaf 136903762026697) (leaf 8265118743802991411352)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (.fork (leaf 9298167940976408625308) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 140202699612375)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 53332690051161) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930430971973)))))) (.fork (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 128108474179749) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 65427989127239) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755045) (leaf 57731273498665)) (.fork (leaf 66527500754985) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)))))) (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)))) (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 138004481532075))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125)))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 140203773485231) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419363537))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419314385) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 70926621024313)) (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224653533) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808609) (leaf 70926889590881)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002305) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (.fork (leaf 9482770506747171700960) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178761)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162383) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3457297))) (.fork (.fork (leaf 3358995) (leaf 3162391)) (.fork (leaf 3326231) (.fork (leaf 3375385) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077)))))) (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3457315)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473))))) (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3522861) (leaf 3408175)) (.fork (leaf 3457327) (.fork (leaf 3178801) (leaf 3326257)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178809) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3260753) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359067) (leaf 3178845))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3408231) (leaf 3178857))))) (.fork (.fork (.fork (leaf 3309929) (leaf 3359083)) (.fork (leaf 3457387) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481)))))) (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 9663807495) (leaf 9664782352))))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063)))))) (.fork (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 12482723847)) (.fork (leaf 12483354682) (.fork (leaf 1105999) (leaf 1695879))))) (.fork (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500))))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203))))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85771570872336) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (.fork (leaf 92369446043676) (leaf 94568469331996)))) (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 102265050841116) (.fork (leaf 10469629980) (leaf 13892812828)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (leaf 131951865233436))) (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (.fork (leaf 92369580261406) (leaf 94568603549726))))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))))) (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 102265856147496) (.fork (leaf 11274936360) (leaf 13892911144))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 102266124582956)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 16 (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [17, 27, 3] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 0 [21, 19, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 19] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 58, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 10 0 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 3 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 23 0 (by decide)),(m.bitC 23 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 3 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 1 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,310099059052558,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,332092513292315,340888606314524,340889143185437,367281180872734,376077273894943,376077810765856,393669996810273,499223113076770,19596021795,23354118180,27649085477,55572729895,57720213544,62015180841,53959954474,57720410155,62015377452,62015639597,57718050862,62013018159,178140481753137,195732667797554,230917039886387,230919187501108,230921334984757,459649822396470,477242008440887,442056560644153,477244156055610,512428528144443,459649820430396,512430675628093,477242006474814,512426378563647,24430153792,398961164933269543421546562,55572860995,58794086468,63089053765,55033827398,58794152007,63089119304,63089512521,63086891082,34536232497912903700556,178141555494989,178141553659982,169343313154127,239718501879888,459650896138321,521224621297746,486039175204947,521223547293780,450852653797461,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,32174977212080062009449,208930563919978,477245766996075,490440443531372,543217001664621,477245765029998,490439906529391,490439904563312,208931637792881,486042931925106,490440980271219,490440978436212,34536448719079703908469,244119770468470,261711956512887,244119231500408,525629111111801,543221297156218,512434432610427,525628574109820,543222907768957,525628572143742,543220758188159,244120844341376,239722258862209,244120305373314,525630184984707,521231601340548,521231599505541,525629647851654,552019000922247,525629646016648,552017925083273,31947657354,33021399179,31410196620,31409672333,31408623758,33021464719,31947067536,31946543249,31945494674,33020809363,33020285076,33019236501,26577834134,26576785559,22281818264,66311590041,67385331866,65774129307,65773605020,65772556445,67385397406,66311000223,66310475936,66309427361,67384742050,67384217763,67383169188,60941766821,60940718246,56645750951,302267762492004626020765864,274910391472297,266113224183978,266113223659691,274909317206188,274909316681901,257312835670190,556419732115631,547622564827312,547622564303025,547622563254450,556418657849523,556418657325236,556418656276661,538822176313526,538822175264951,538817880297656,279308438048953,266113761120442,266113760596155,279307900653756,279307900129469,547623100190912,560817239724227,543220758712516,543216463745221,279309511921862,274910928015559,274910927491272,274910926442697,279308974002378,279308972953803,270504289997004,560818852565197,556420267086030,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,4107749085576597717,30507002302834934255472677865918678,379611858025047785011482840,3723878398533908715133967536346,290175846595386509626740956,33946116849130403926239,295012731564574974149791969,2525699939344351588941450088675,218841106616742743149580518,27451673835331179581673,251482546378130106297258219,311907879299243541086212333,23909610725211147210990,2416152816,4026765554,6174249203,10469216500,36780085494,38390698232,40538181882,44833149180,3490025726,4026896640,7248122114,11543089412,37853958406,38390829320,41612054794,45907022092,129756063437069,129756062912782,402469848453391,411265941475600,398071264547089,398071264022802,411266478346515,402469311058196,402469310533909,411265404080406,411265403556119,391704363136410020340699416,391706724319651455163306265,31289353326164871090458,33650680691583862575387,394124871286943072905269532,33945864629959086248221,191337842970910,200133935993119,186939257491744,472847183614241,481643276636450,468448598135075,481643813507364,481642737668389,226526510551334,235322603573543,508035851194664,516831944216873,503637265715498,2525699939344351588937154498859,110874169645,26714110299565811962159,2416740667838067872545156763952,37635807919851809476914,379619974628471217820340532,257527913381994995692802358,276870726549865660946780472,2416740668871139603660973150521,111947911482,102821105979,110876397884,20203726429766389912307142815322434,295012141304800008190693699,114094936388,4209126706414113260082641113413,461828554846805744978694471,473913975381508598435877192,494455678061052546466845002,23041778044314926414897535674814796,295012731600610359648588110,2060145022143449308805405741391,116241895760,2337464144601039569515252420945,301056917940763964056211795,2416744296976998214624686018901,291385511383846930658562391,31288614639056880046425,2387025268239992790898769662299,3268312835528038054057002471773,102823137631,102286266722,113023684963,102284235108,233350577473036604347912550,2436495720376259463441191375207,297423793991242605182685544,28042366043830084112746,83086161844304760700203810415336296816,478750269027835068952154481,102285480307,3819501137640591733,112486027638,295004909280271238586569082,308304126367774272855937403,2525627403204806843238224007548,2198811231504886504404969623933,113022505342,27747218134252147839360,3783299521305122794240196153729,470287788290532664729211269,105505984902,1938474340153056681989179226570437772317064,67797605706495997883648211980384342412,680645826161727554313344698854611398824335,1881890119114936044387171766672,83086648552810605844948581005076337042,696981374102704108421036125896660724355476,105505788309,3723877189608053071708579172759,461828407236833154376339866,3763492480381354750471275680157,10304702164991478401066422056653216,111948763553,10304702166201142054406405964435878,37192671763905632932264,111950074281,3793203041324257920268678074795,3525797111177821447951515521453,37634727005355653271982,1911609144309572040648746340783,114095002034,37339687195366940021172,284125610047548079492993462,295012731672674566863458743,3723878399419406515654096589240,308303240906033340366393786,1881880445346907620353327534523,101211345340,308304126367774272855413181,302259054529800367040696766,34536232493505190302144,297430878405763610013012417,2357267557714277038278685790660,302259202175839138057359814,114094805447,101209903560,3367343204000643734258936058313,295011697718145550341771722,3733781915305984538622387294667,691534197451538212190534726467527252087246,36602664210315653419472,24339961175909654795021939850645970,25475914766626949163754738743677396,30506001937269466253650626960069078,23041728504950476403144989771960792,85080896432399607344424866670119424474,3109780340941191454815375233499,308312391481982579375968733,70456386216624323759461067773664432609,2050262054748691116086126285285,23041728506159402222755218484400614,111946928615,115170382312,2436495720376259463445487063529,297423351269384840449135083,461828554846790351815905773,3367340786149004507199608328686,24339961177118580614623374885818863,30992789678531565930422283925426672,3783298311641415349487571767793,252574171734845386261922925516495426036,30830520495764186554687255288386038,116242420215,30551285319026145235449,479948568225676996370371067,301058541254246842370396670,2050258428561816568058815648255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 45615707383556012792843501415431094444554062077082441047625698926041508719093162489408300071369803657227235499587660618827682982274696386067983994482134885894744946725301952397415743908724853075620976237462455376667813896791634857967010229522848559433377062774218911035111463726037580746232858250484241529546507845219207700082922738083702280033085937932121127292529474402194233946524919650786838746402289247840203062779804029578732418085375836926031352516419126007114213445883056082581566940448201279099408660625201500270348463981557974577141194087355711342742728340456705223091217252902144602069839530848259594919300377827864506587936263859774650271509909174530749532747268909938755789686460673720062600616851578397423590985550423709214415888592321364366354655671942922591174522526348640804832937217973391831198746245813623021132682602656689259307415871371458158503106140083023108117697381171602516765702290364527480634291263371515925349466913183515833316251977713602542859390750084597619650035939276368016657700686482839852188400674005255169219314229321295711249361807967883603203592398650506424626838595335798201932433301311813740644869182372627601499928597046358912422291385192255911318898381533957726071508960914455201273725272343162703968010126555952496907853562350969652221944102276055700259828799378100147377175454290358317182702353796666322553719637449414334063179794937126187511440919696343258201912474981962340251566906165247026784716247204444775278650042708949563858001693483842826688967190076084713575531069906864917225097369704737676273046723049252886207714315975511593404686598994623646655749138770384575406214747027922311245920234618268032010515544967855681740327837145397591412462051671757227698084130622530756761891881182999005250854358931081245401545788371746171295468452228952717896419999900206754880448216423562391114704363715557551302827562399820806582506055281369567216010875586469532653307563325214812437295696076066565906309618425375034882866908364222255523262156761433431641864000413417040094949598347333642120196509556223223032974369406398719721900099655138900530258565915187276879145799342267926496082870734265274882604110772532917936081588324020475927440180631552213062413319461495105399156661729722984224038325806889329740809854440777185808946993994454662238079688616764410843585991650793847992391625462146306594858789607008536521553389098973065238160356349778327684631428137011587981555312164510031257660749926446541637155145001647805702770659525107342226336907724511596957929874668008085821073842259790671741636619244554917681202203119101536064704280598281702616741439644947205108795480038176247364361620118786878161184047234093434781014899259747864889626134117584668065959491987129593233563314827782625435263895517835230409923766081797780479338681210627310760684821446978392602927340253637617197702425718099495959466700108875525838724182765843100587237926282157019896425457935392473008409956651473498974797695740928875373259560098457181827427678642749236773601507383751019207526619544722228682009815051940315944546586027176743033582542617555355808920443209612537722348148524288005200017872423671742029127834496693422596691261251179580999837063299052739855337895427903923520303587579395170193488454628149161722466721571947523588435777019813536112439357579224809960435533071208604137165003947632812409600726797629905354252784151791663403834608338893374045103399195520961588610497825871747822025443198126015188170009273982713507401384391388512699922627883511420346823291782708359297023173607862482372879855423500525801106179674588531837455818730350357524986562281207284024154401037529157384638309682054155620903287073887053229437658915822670563269694110037324904531717701204697136860799665895798886411546760897760306948515034826916354962428831299038877680481619329394045256388900335744152626632706154998686688765392211100797771992682440024777549419941795696061170479712212301260991792551290645923320005737699796897155755956007105665472785299995827874347768488533364550155080067676028491583264318721243304121485756307733513967432993372960136484861269142161079638610413126420783131475091260895717803202239290895178293375347815647835949707424419685702540188662112290973456309755771900407289502443626086957856103585404333523529750875179763589893773956685015044281879543114777568954787193010754824989777462095249410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297423793991242607867564546,479958604479581744309408260,400169500385016218778800645,70457359891139638563532955323616924168,115168023049,24339961175909507221069350174233098,30506001937269170763452083643093515,25475914766627096899847914417197580,696982703574227489305465605738508566008333,308312981777792938081489422,302259497341767518455140879,3733752895034952956850416652820,22717170333583424789525594194350613,2416735828444972180940004954646,19797899912666431536179420566295063,295005647204108173386584600,115168154137,3119720129029576518541408604699,37635771961429442105885,253228318989209752806616308309103350309,1257898213499594034883698889258,195868859424670205243167275,3723877189608053071699988222613,27585315141253940271372237661835927,101209379480,276871759909884336914338461,15659902110184014211015733945275040,1399389983110173629679538462107992965386913,30551285367443585012386,3723878398533908723922275439279,30830530399284500837703066202313400,3723878398533908688737902826232,116242879382,25475914766626949163759140548285362,769322779111448074696823248435272138569257033021690804,209374261871835620392549196057384227767,252571494288321144833046076759068283860,257528946796050270118876117,31073060470431837379100038577271270743101594781978492746370516974085645824262108727476719448770113571334616887458310119887871]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1042511152913608853434192346524834268019378613396690761121947825307873497827590449039447499998214602975186244869448569846522976745354453553441036834820975036324959273324684661346441204910401188613657034821647749353723162976084900730930958987962448710649313227028286457634224633310473051429723936481814283289306742113065285322368309477240324154455799341359336274099939525609736297424202078745857110086604022321262049027842727811129453062509230495924874911715278247874699730350408640541802935531567091260584611507538467894264221011130018975659085825194362261367652646387476519719711420518395445688095934414150531709780546975010724272144522854864196878010357034404001475338155252300842640780817060563986848314428180420110942716830428551846430829375566347457479294861179688497495261102503759270065681482420781709797181338904927522285694909744001324712503324957738381690530170848204243186735269601204595544759934971353652590264422192791802176225190530157725628383260593664405684293573157693362264861658173670023572857400564618846889803679322683202830572461764629458484866586893836946239369232299290635560501613336933809759929128817139334842606143821635330929686407730295734068426330712201055430960362195177558728629957862708264546568835825550549169984915817298447460253072949867589659901969857523380222956757597739658936554462810470614951673726704665240512130242760238107807975413938349998301036243195403068497640148101167310308257859116777814534209639522030357961962878490485869916107657366235698645851579071636292001450588751056976806361504766293137651659465864339948326799505953652028590133321931776275864482938855422909308946145894482577242193135562984863695983911629430226994796929282470989507980323837714979142380738028816579745373663959119999219007927737498728807168645748499073537431401969698825371509932361713549255689254720679054147976449435231582159505956931476565108361578657595013876636712696041589973813344214093082333883011983347938267807284888023697243095765508490407525547746876014225925314809031338361732783966608394498756417086613394349629147299927007529029649310172722623445620367999125509596362512832140322920606656001890616200084548458450431004086214843908046259108896818335340255563986854414105823654649495168439667508151442468804865262900283424400680005144427935328845209766071913372577434907923616559467767117594144127618156446321946899755855560674697148571083980502863300416525326521963634795083846407975653695114152955098002068787151171023993852980830285225903041139661749828863362889351563832265625956328559088931379752651104913257775413617764152474746062504062749742554463960990370681577087186932666006906655719209893896373649271728524326903983836739832119007213289960125620161289654514207822321279105027756680144945016020739005438604920787558601430835236115452640285458441999984519309845136025059433648798646815200743158599552611733400262220825883119428051750639193330974866759791342858176547812554437529354751404737644625952992061394429297284121211733552677280)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295006385145928715806053460,1911609144309554043844301952085,30586745259800272914017127693325401,296214868243694372581610587,28558900489821458297993274483053661,2416692306967892101700038825054,1862074615562820714623477650527,22717170333583424735482398665905248,3763492480676610742045980365921,102283252835,3773352469772257303686535320676,3773352469772257303688145933413,2436495720376259463445486867561,115169989738,680641837828544599656069614922436250604652,23041728506161468258095874416710768,85080734083956028483959120700346537075,3367345621852282965716307154036,3783299521305122734857977959541,36749283285420354081914,3763492480381408725488492254332,3109780340941191465814249510013,3763492480381300654490599134334,4129840511328094432420354724992,111947453569,113021064322,36749337333016075900037,67798417171261757632956485501488141450,27747218134218052375692,257527470516024240295744653,33650104151658132509839,305885979580639835958940816,114094019729,113020540050,110873253011,302259497341767517918794900,2476107384224474260752938898581,461828554846790343225611414,30506011840789780320504639868671127,37339633152170875229337,24015571418791378817272311907095707,24015403004543193405155310282773660,3723878399419406482655862363293,2466199027616526871086307972256,116241765539,51628917295706320526083536130393539036243314155460507423347881,307104349844871064906372269,3819512132756870318,34831632655246777521328,422943688727398177869026512497461999657602663657832825310462743732,3773395996563080669823899800758,696981373615926283982748220930853237167287,2466271563903663596975080740024,2297893588806078745407587095741,691534197289090745499707799550777822418118,3733733552221550857218802980040,658865096222756314780510634852445407810764,84416120145519756447639098199015986382,3723878399124258614864468776150,70456386216624325530816945786311742682,32470161148251430589660,454574999821002989960434911,379620269776376397172643040,116241962210,3733767409819642805337719968998,36749391385007697302761,84416120135592052156078966266611766506,19959772940113096557003625862894828,23909826915584906826990,297423793991242611088889071,33649779844097590301939,35420667275173707650293,36601258895891119215863,20284846164662158320711406885868794,23909718829193849738492,11285538356791257764309948971861605870817875201,166172485690399667443894345174160053508,83086161844304760257265753474571834631,34684040540910610683145,33059484033738884519179,3773371812585659403318149387537,2476113429001218344082526770450,23041728536384761322409794609124627,4540129834176255253,23909772878986988360982,32321614270791040505112,249909873854646074610233937618923689243,3763491271455481050852513191197,3783299521305050712447506158878,696981373615698460698393135481845781009696,256314707179050564649096482,3793159510400823388086532183332,298632424662947662058362149,696982703574187872805471228394173193688358,304684727102000548824913192,15416493386690639906371913330038060,285338963446067922303620398,37191554706249824998704,34240472037204135482674,3793203037191682791817545258293,3773395996563116707419159270710,3763492480676610709047746139447,32026394321216353146169,37486702611429177890107,27451565702741574980925,436437274973455094019986750,470287197922664710911759680,2297879079482201671667853497665,252566950523490390830327832239412614466,459410703171527897864082756,22717170333583424789525594193958215,10304702164986902995967419068749129,680637185043761743939122031412482794526026,30506011840789780536690616122512715,304684728561435151883965772,33060384698677232178510,253900722076133343326973521856291640657,252571493783271832245303238704474363222,270826835159379685299524952,1911609144309572045044376442201,1911606726310358863196350616922,15659872394787220599591808007345502,2416724951802412891149093475679,28558900523671824005096054224491872,769333741845827721295102913013280496741843600963933538,769333741801199005649744915231592275194135708085917027,769328626545468347489531202334677768203566912322016612,93912854923506566947304935501804140505007478412645,93911739761016083249263579582004133516740075853158,93912185775916731116324838400556800008259332871527,93911472146631842602857373374505439375016154764648,769328991653241511255044316741483916102324085252035945,769331914656516173060880724111149348668363397117121898,93912810196791595705696882900672267143638236665195,93912185775916731116255501665114053771465747731820,769328991653214282017846841280992636994055872909546863,769331914522684474627964195299237807218858186637972849,3763492480381408751883483223411,188758245818256041771140290495912908149,32174472690159508329846,30108185147923100734839,32173968282603196323192,32174472685761461818745,27451601799733551109498,34535655966782998517115,33945143970446965806460,34535439789602838222205,34535655966783267247486,34535655962384952006015,29517817271173190391168,31583672463447323907457,24795162540335207421314,30108185147923906336131,36750039967126250624388,31436639013189729228165,406215605132538870822868358,340930363831959589640279431,340930363327552033328272776,442483380261475680100226441,336094070185633119124133258,319167042423459685991585163,423142632894712303955416460,423138205676134613663028621,6302367049981436220372230491633549592858948649408934843791,285340291935918021595534736,308303831273901293110203793,411052636774753270960887186,295005647186089374683272595,301051014243997462827767188,297422908529495076428682645,308303240906033340366493078,279289906697023172663088535,1257898213499540007081870235032,1257898213499503969488221246873,3763491271455481050856539723162,3723878398533908730530352502171,3109856503562975099229216085404,30911660032861337989466484223645085,35049271596843900279592537636476318,236630168396478300677392952305434891679,84415795567524424396280674722102875552,454574852247050402700891554,10385831787687244639828752843969961,493256788495342665231177130,4120007120223468589941995541931,4090253029095270880087980479917,4090301392622498481251604567471,4090301394983969988251246466481,4209114615680069486109910996403,4209143638755366494641562391989,115168220598,113023030711,104430278072,104430540217,475112864947218479671547323,475123491568991181428037053,106579531198,107653666239,484794307758040261008233921,109799380418,109799249347,109798987204,109800101317,93911918166980330274758835357922903183686652007878,93911918166980330274758835357922849129496007284167,93911918166980330274758835357922849098709681706440,93911918166980330274758835358955938866212896380361,93911918166980330274758835357922849052514085869002,93911918166980330274758835357922849116301867750859,93911918166980330274758835357922849120699914261964,93911918166980330274758835360136530486930307683789,93911918166980330274758835357922849052514085737934,769326433623902865610824379252103980014788096098309585,769326433623902865610824408995306510433435229787657682,93911918166980330274758835361464696060237395400147,93912185830371880169497931309494191660137193280980,769331549325681104154363460657041850645900807470978517,769333010827318435057281664341874566928929259496543702,769326433623902865610824379271447383568547709676033495,93911918166980330274758835357922849052514086426072,30255578934535570724313,34682797512225863112154,4863953572553266653,4863988756925355488,11463802732333134978680234673725565098876605923,11463802732333134820221491203117735106657785318,11463802732333134978677816231646410293745685993,299849023030893115283379691,32470161148247404025325,1257898213499720155471990953455,295012731564541987458782704,19797969280834683930549271726265841,769324972122167526074667434404122901390067772880983538,769322778486972757978219286760792191352717174252180982,93912498019026586654839408868273884909782429210106,24795342688717003560444,305893801810869576514278909,51628623005669331814360240337461547174286550187472601650697727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1091596212763234921208754294869250805615038427829507305112859145912557104173459099273128307284125219828718308400512930949168612142351640036391645539689831802931584509603699447345180003925493839208334432539094841566795613193163249309083877621296656095220658569587114353943493238436843421128831142520175218651886500442684235717682197294645155435408332452250778083469677132574415472949586055197286125432373588742600618057279228873012100446391085677726576486972716844671603404619444686862521443948608053614348651746587209858578681945235435962782190991052612401664995795693589537871783052787113273107378145751200607908358108735217166980929973866286683144160512161637045806746111953603249632440564169881024575024267027109508382217616462965524693443913745963166463946282570074760016294346736120492715958125743575605145851529663215016747025617042587089085776289567546160812219434739951456688158320814568620283442896246070342569660861325022332246846999507414683368048365998939882865359601419663542849504943982693542506128144695605701406121872517702612406340522182569503577770631288593787609172735750760697410417314888919655589997504082627707690246275819767578753616944195835326384266669936559321622426805473369959487854075121555833103183863373763643398543906324593271414765386699707987737383884200295732838554709334529328794395282848201522776222928103562539124573735190358811066068348124006588404263819342494595436002542548680081461927430856489232797042614287172509379946999419547504989496635337346873486837724802044547709859313727364268765521017261910127789871766192135135938731168250207415035517860898064743418567244931704859304149437869742444673015025551434475999218171294558680788101246036255037692650491959983656143103144672437578023963221064842052763363707676867763657434455269927808556572801379371839748154398993972105293308855479596216043135006751308770374710906449932626065114973859002042086928685235037951275459420044531897483409482364117824607712732490451046548790452718631982292559369157334036884313389489986244600464904996379784714989014847579920973457961389932359024336701741127590281871352939296370889699918481233128229438570134523982166711847004750204569105750277832097004505272123176891320511245189817140988609521074914379524482843193979132814622507560996171946205769396697928204241893123003123148076994255184658530775947563969106125626039285752924117379385538685264529720740318970062506896567618054808788602069334031967970712062900039978436944031828706440063351497019470449134512999561923736185552308048270188343580097346179719178006361373161818652100933579501432622798513276570205435102231006243133459206936134474385591481561124266858664577877408581200743484449850077201102308257955552218704160733508255200356096195052082562541600078107431143741844174256714105713529433090900879047738945336375037921156357008693917120291743571941785505817078461821055212538109859597563853366967217712119695388188960000795053811322705064051538792968354107749078906678886360317582024187932713969316345617948517327838585729185306351790177743483894912764590136695655330018183417714342134338765551370756356430165191971345707800788071435616238081749819011594992344217063177411664783538471439861972577779467640594784017612218632541522609865245984317447211163635207885726557023628381189900478993670229162604922446667486070510539851154405326836229407669674884998236684928523327351606773087007713554216004016528940186417924505086052839513507568189477544353977041813465929118632382402183565935845507051870472919043204128539990147304815099180181744540231099053692375629503499575440204190523656424331075812124967578417386352923498044303569964170004164378893039693707060090994837309590378168389401930656366941629423889147076718404161710442763598531248677227418126320355667933934021687117160004157380840422431400008507442371798247171450204460758273946558124)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93911739761016083249263579583627519092402972923393,285340734711818994744169990,769322779334455526682616297325425053717675774244951563,308303093296032159240263183,2060145022143449308805405611536,2476148492572930182314990343699,3819512132756706837,2416735833167861145145346496022,3464764571885585253701923910818010222953263689387167441719177225311770,2416739461273719756116578145825,4576066273292424739,1312287004127529658985087727291440072627749,34240472021809630516775,769326433623826635049393334392390610994510421317785128,20447046011897116604632826269275690,308312981777792936201655851,30831778316589461103425851427264046,422941679662419220980413059331073145279468285108485910937626744367,3486308759976618438091416278576,2069045076715945866529697570307655423628853,769328991831647472843613820427428089010322720622777911,37192960029468036306489,249913038346299138246847887147439756860,167502525477800362327216208234809529919,51628623005672986683605183002366298185228999612364409433364033,696981374102832883205835612903788915725895,302259940045597691345868362,20852614922617408839291871359669835,302267467019820483630143057,1208827870599468130939414827478079393404500,3723878398533872701730917553888,2416739461273719753907621893883,27156778182317086840603,20852813059522141571217234651485980,268409573888093161519683358,22717497199317983720579500972709664,2545499727155761662119159404428,2545499734240176183113789085583,3464761279671095423617183931075594999132746702344759661935617237063659,4288330689821401220373610633196,3733809719270985422684650346478,51628623005666408811085584513637938288566768752100228015462386,769322778486972756648991290975876318448910113971771379,308312391481982578569746420,2773168248785530329362929948661,18580598797625725655170018031572987,10392844243889373216838847746095285147301189631]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 603819191936865854058334824153314711716402170596278687842807931924483911363732910259080921446300560859325892404614180510719853510055891760577899614440324114231287309572871233001061551664442774770520418658946191005939470739791336815758332827937379485249678089054856366822878099316634860313803069526958987563284704391304473534320400471916404395996259446200650187541733145317827237079282135240692205260579323692761940772244362227021133570940718033648311298000687863274034800836438748115760259679950959612108158343232012795561473949091319374282575920006291630354240650473067841641874499603095618820253136705316188422967220193928269724384771696719098491830836914664494890546237317936588414385249020550930203097873894538847550117859718375623332807007745528568925172528478138537114548007721821019491285245357524219946989831505733206647886848883087350307187445366140460875927961285283853351163797691059830018483538588777501907224598974496287819907640891786116456766131482235899878021312661533719606770666496473880796349965151367278789200363092151168815541307210515758095859409741051882824067622701723450580512842007753421969616990506880873419832614574282148542143936144059817658833559584267045068719120461727760360043011706513074869144748068259513328032003841536931135089375998309636000404867178615321163804177787506299320052455225142490103054024398906427271419959677529273000382279702625019614471035639459812851864316587921830427113537055163196497676194641792224913515753567657961152542871111672098047467674851896853194546324788577617674746470429792001360733629147812293550059498903640040468796468109016272479952947828558008511217796182122147392895110715612675117029574427208615104209466251298493221413742478475018426364197244538979115548837241944306220845129211503217326303871341705717882609758048033939218947125281723829477723954914244078756740268188168085920792608475904358482935854953373235118777986994110436806468056596275227946260373375956200490760268582024297798590973849385576742322431947522982688458791075216448450473523165401851481429043855785283294916170478247416135878524706061796849252038163822701750613206174789258465734449233094388475463442171084911449962985618304727888468211474032786378179057183842025864074458491682325246163406730102493009455278010117170972696883905438691225075312464208220410662354621619919210447110183904467937130805106033295618321489348162414242623951887260117986949714388332287622776509540768035680801580728413244024744643737750287721828284145285343438915944876380715357268487067224118436459580562663755424722750042471179050071283366982142327446237524535109741019592504311364142204696929345720556051485785930214699141249270267657410391088377823594574998652232175370415625228580835967758009392777719241252991480966062388779272352285976252031450792533653297504846302703144655855366136224616205784815740012775452753480610857654166119599390191929160893435740624736591896112066488834041009100742592389581852044614382679444521603032202389073189475581083821470265104284424590870554347948)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2337456890013122228009368131626,2436525944407211570107343935531,291386249379627078609573933,3733781919438559667073521162286,264782796933714012697237552,2812787166336308824630218070072,308303831273901288814614585,34978161647371867461690,295012731564508993519982651,2436488466673677744489534298175,34978377824552296487004,411048357058066173695498398,3464762926380929852780535097434270126931595177521527239347124479596706,166173297343346817027320409715485776035,6302334118695569885550247374407555534221063103639392098492,217629671319171209031489731,304675872664733015638186180,2047364697973484414159784232609026472024262,3763492480676610673863373527239,28883389355890008650011861386041545,10170294133399294109311005329425288599973435596,24015403004543045831202720606361805,31583672470044662274255,24015571418791378763220315990956241,24339961177118137820708011818653907,10304702164988673919436088834693333,298640689452881403854854358,3763492480381300674281539541209,279289906678997778231400667,392916535835196397548017884,93911471983275700931724703263164308215013844850914,11463802732333135038126744001635701317447588069,37191933081186291554535,3921925832277013384419533461737,34535493832798366832874,36306615475246240864492,93912052025900689229039046522304776512532530206958,84415795567524424396280668124764608752,27585225980556892053241344731945201,3793181271361012626553894803700,3109858921414632362678089488629,2268127411667122595333709863158,769333741399731136261715270928515006354859316880218359,2287986436843855914930518726904,6302376027255600337369905117727372294134395287081716422906,769326068471533658623765448779041458246829668996618492,2436553755900015493231129434365,93911472146631840899035901241181583010753335138558,696982703249649489134464017534816590239999,2416724951802412882353000192256,2337507670653596706381431478530,291377246143254120304482564,6302361059651600210320601412976590590626651595166604466438,6302292201365459288319821722173220864395013080867166361868,27452052210267646138638,11463927976848575210751142656047085559836449040,34831632655242214119698,6302310171625420794469235291382921952299851017393316436244,20447154954256206821151155791468827,286547741313379242513242397,34978377820153981245726,3109856503562993133419739552031,28042438110221288937761,35568511494295473494306,227305653569584767202826532,422943688751888172776828050714316742877175759556374841291039185189,422944893955445311531342194752600565141393998329835134038822230313,168822178809387606603971444087015479595,422942081593167550153343994847274537568401527316801505007945521452,3763492480381156550297638574381,37192905966481298561327,210376412107980105617119537,285334978570979689565919539,14118221077468883868728607644391733,270825064307981805053516087,736385646435851453441022134830014390995975022057888063,3836152894397205858900489783390719197829011776,362693684952231313743911234,1034583358044311649148153289762184828098890,461828554846816746537982284,275668145689535280325761357,290175256083412164899936591,123626479682905264308842688850356738385,290175846667452899757824339,3109856503120091105275994413396,19311171596153290128352630305921367,155534929721124678267786860399553812824,2287990063768852693607158782298,290175255597023407560464731,24339961175909212001093382643947868,229723062631075845329590621,36602375944750834129247,34093618750726335109473,93911471983273042232165927016057105720720014055778,3892234614885201898028365322596,102820190565,37634727000958949562727,3423140386208717162,304682366206947704148236652,304682365954746121257392494,3763488853161210035830299433328,15416493386690639870343116580034932,1911609144161998110052523809149,31288920883831541242239,304676020545159103629891969,298631686324746573507533186,51628500406028254795734807230971031116133450075418201083746696,51628500406019120142865314809954642847671157769202481319516554,769333741845827721294615828161571494497972965380594059,23204334450932379557535878146890125,23203690676168195185877944975694223,74445774203715787254945616538280204688,6302334118695569885550247374457073135792478314635357067665,23909772878988867475858,2387033729982806295956517427604,696982703330798934589699265315005591984533,24339485792427016597706669793253783,2188940345103552745353074448793,308304569143664240955300252,15416493386689754228425211498797471,10142413177601617588666006243121571,80808417700,2822654423304230979103673424293,3464772798604976382410765439211260451870245279553346069224224988993962,20122012411110164289850109524056494,299849025120701883803277745,422944291353639792062242374115039220025723458810234850743280081332,2337456890013122232409830594998,577178715886279451109385750502753301633464,270830820106540948193810874,24352620850743750105531,19797493857452180447155474391046590,28485195987994196285887,276872497851704879334332870,631635859755516942799583184777927449516489,4288330689821401220373610240458,36749337333015270103499,696981374102783336583550101968689448753612,11463802732333134948967255731663239061085755863,28558900518836120726619945607928280,769322778486972750002364524317288999592730672936655322,305885979526585640750291419,308303093296051953671117276,93911471983273040771773009594662162523692301425117,295012731564519988636260830,74445287386268799915788224592718535135,422944693210777451632560501525311550746154043370544611165740866017,262366568391698090033551843,36306507388855183972837,23041778062448813709110373809428966,23041728506159402168703226862934504,342142536692963524563442154,297423794045288006176938475,579285906007988436431581652728403278976458865303760303301979675125,6302310173452743970391650528968799509468280419714422413814,34979170576848733149687,2476144861367676229619079420408,4090308651047897043032960768505,769331914656488943823683248650658069560095184774633979,275661653210286653181663741,275659882034625200912079359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4977618839499033822018969579099522152825913722344296432365920165296377920870384925999854829163343396711592213630122220017396064028244490494039004947396852330792660324522115536460852230077279900745324128412688564236328936919399145758521167946319268835151358940221091809925849142289511645899890638613712033707689826085410508579242226922135835548630887646862669363082494907146000336151956095815883343691914280569129070881398119880353981188880223550203978413506652996309885979246985778632255687556655930785310811222591699810918970920264197318039974990504872838930266309217087565057900675310223775676973736646237586385885285803998161773892133690452823015415605780931166079615116323642600234162464847012267072406008974945592199403824801770811956571854178776082343070278124952447196580937667781475824149296035855122874014234411954825600714203917034386823417236853083646827874397001811285545459221368314777881470473472517317966157543991928405627759701964961093502304238909044716550120421530906897383492326083691595811864699335100345793662427340945752267236425575017528586075007388932009027483872645228728663626951810902862832050863989070016483440421595626219243703501755001507270374532756442163261445891122676217768491055330208702926620696771255403988870088254455187667635480143972716297545128452396139109628354291723505999942324587961239461140223575145602492337924536991276427182352020221270709664502103761688533057206911834575626234283212388058407545845425176639595122723352629698161705619352033188079341433562415370952315627222028926446520532160479501161410397033518006533474264900348473666355214333824766019871540347734426181643154663741419640042694584909516708698320288592321820740476233703649403317410886764699314110735926716063482657595003465635120167834172587054523142001763197351209500099702038212550109009703189595109828765555570140534942722850749237815399892356315488084967781938573735064764419130601191486464340651804200716373508285084693415523583007382548051174619866599318081914847277904848618131539625182543495465006517706985357326194923592107213302255848646734231374201313351730420424878061705990428914932197259003116645673930871053758839879236361893418986677554791547529615542218044686117266915735748448618933906318120639221118362545775534228785221208801622081030475414605731638436072721428077665441836052395395333238214498971833431870458648613577416642478229563875712499320253390148849866439426246140591338943075305511448591921144504707082820922447780905276487211078518559592312910406880616496538186068656037040572538516909238418273254369656989393838163144958426072302092567317494764414879075084319454366423425998345041352807362562164914491633085779936015606682266329415062483601417552988359443525915522539822927659397297858102986237296813447469865642259683204747631907605964627079444783387398670866783577338099814560086707632240353351027277219255605658091090533593776848616997730355766611543459531904157174320671185743067782799182517608827561017312907362676994517071301231058307714829292389570418059850074972534708827029592133687744677416662066631127805462401939273451662852487803028039108610346576804524716826097466160247231536082146283001526112440157726532871142496164431437968108557098695393141010760553968709199089106232840081538799031662018120809825336725014516697771436206035539433846684786666772283772856966992239606960363821705994473186660514155961865384393460335162535164727528995169774203750353134215541486345274964194701614526221376948929597)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [493671858133208324219337674613453370904007656660679965088390715908,285334093019179959473773061,2377054043947056028433671002631,34535601934582855080457,295005647204103770776640010,295010370201167567222086155,166172485720110228386743467371007908366,74445774203715786664649797383481399826,24014927624686742370886763183381012,357850307612056555664677398,3723878398533872664338930375192,3367337155682124784364033808922,24015373314535170207209913720805916,422943688629288529507556942045648980705157069495973784662224542237,34978125583382422362654,307088411101201899805121055,422943688457640048733320697269246272001042775007087487105738873376,3723878398533602450560311925281,2386999878141017369512365136418,33059375901157869918757,270830671523630291931273766,33060384775652712028712,470294576908542163070753322,2297850062753611581562071128620,1990830052235756898354532096560,243021246520722781740603954,1165253116251117068620707708585978672945733,303468127941406178756696653,4090301392622498481252409875022,34481304688683962324103680413309519,2297850062753755709945628727938,10385831803404314033131170755811999,253908023169185270478725872963636599632,233348511491954676949621586,1911609144309572031850236910419,411053226980487224038824791,76513319768,249922448552426884191353136115234937693,34156845574283226654767691946826591,85080734133492976262689068722957359970,33797912333214169733988,37634835091749663349608,251485055405562098671295338,769333011451826416890403897013588135882934008720006025,33797822254624552360843,299847400960540079474613133,37634654943364911504270,35273525725333334072207,15416473566350498960768513977293713,1911606725867474862646596967315,3882326258719940343936451812246,51628377800389540299053739644541106946335941772960540336462743,19148456740462739556785849406528410,5709682301696517132684382637595283649372756896,37192960029470452226978,93912185857594467494724047496067959210493802584997,33945143977044304173990,51628623005671524066816242673851651185481275742669023779363751,307104350061043847020551081,307104349556640688754138027,680645826161727554313344410589044968659884,3297028587833334701,11463802732333459586390963371211611071047146414,1399389981974259646996510962261398965066671,35568511223815076060080,769328991831620246264547817987945832261293411984350129,31436639006588096060340,769322778486972750002364494599473763956153351927372725,37634745028553745963958,6302358068323525454844181656334194039768092805701511551927,459410703171512495842433976,276876482798848542256012217,302264220284781502705277882,769331184039501978798901539653067826444032222829353915,297430878387744801109089212,276871021877967608932834237,233350725605710460357811134,769327895348580308294707931452279435521542763017018303,276872497851709278186281921,308312390563164690628418498,264782796915679820830972867,251485055405562098671164356,1881896165367509754192568359877,2931588307957733810748174932934,3525804362961725590651708677063,2486073775323033812326495165384,1881896165367509749794790808521,6302307178469130876814613786600546354968681772511049423821,51628868204948928000798262375611381544595154531831952082344910,3367348035571725408464978877391,4090256657200985375872209492946,10304702164988674459868046803377107,8600633083084024112648552952437716,23041778053986333224013949181926357,422944692867486476029820719434351886488607688365615278462873508822,20608176124192823071773857920719831,15091123008167146522075523541244888,9087618921352024811390322480585689,20040932297552012376965537136319450,84415795567515960144007297550290394075,85080896432395979681468193672747457500,85080734083947566003203784101304638429,85080734143412215417198796830121139166,51628990870456231888740295596351507659442632247380928072653791,70456386216586847059251190246918003680,249922448552422045979533735536020298721,1328590646215161207247715620122427906005986,28485141944798668987373,256944619194042551761438540782643419983691450284243344382420430236412041960430,696982703574217560389443564147258583030772,6302379021506499830883433319830611818511494312438909246456,19797493857452180447151076344536060,226095842306254599969643517,5787265939829797048777835585733730018931986986795069676543]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 428989711003071224831869372140117561337032081601764840329100405891361516153642265868598532023138155791593528158349119436713821232295338171457997294025973514740231926238727783335785381806340571228752757729345014637471329376363710001068512188427381524850101595120340122361333320019325797607701982700191643918609331783436516721576698020047932519060206764872256887405059444968288046527258547158074546579010415213233841775960569505481838168455813051697477064468642531810482325151119541228570197230090494620607983436606531608210929444817508433242005779621343442747344010374770163322191853371527785067876777627397677975985386630621790210255848903091355912958143233051238528912265781030659021170264859639601664985007419485864721080026826846961326410101957046930876617912378082178299467912831839098627490903281375897566207933765407624925232482609458918329162053146839088021175774894269315040979398427170600160673389385322457537056031147964292268203706822364376224874213160235846437881323381703891231141483262283826578185628317317649261853071380835820573507042786087940278272824903358369947024760134469833093813860815653933032224959094702741863441028871063854469540618866638718987720299347911833196504412071351794493019186614174769321412650751265103693377767626180936185565824824031582461144898216597356712753244972829090636113993607902174431317005043052539185458628696052980680870245804763371419446810370555186907932974296433149481579461004919874017242322111658344151168767109625356740347486666009548162572467173659947260188119540915098800829000734190451084877557716016732085648297346696630191798559600802101103004669201568802932367159937434612687542898209816560587759038704521793050364356443275129155289670456239592289009749207507262817350361209365377734071485230465733565172768184561612901266848483628658337726458717082861566856007236723800930561033649006407607020459154687499535863856839330004707572780713793954094840937261392584145583675580533865483471374218888692099659818555140352922486161528481380908091319531630450678364888991573417457806833790449246007589824094297222163836574585599832843647096134894603968910050203929227488884299487626961131358220733487575641356513963728145083127189193495614863636319213764117255353259594426566965475197481769263602219049573464722959573507033081000201789391745176698186952106373613127268137532512939877836373371848596407303334342415348323122315579742635072990059538707193533060203084789478646251562950713917205107553891142307301687192236223687479065939566422266397728217628200279055954920053858278325399465580259860338532282383569905279731060460189673856468184206027181244197374201596342140533964061235666674179895301404779282645863807931228319829775634003890582872334797812848067092886774006967013095079673028052597975175219024663752631450176973819798112708590818371988936314935123992733224503162523879785937061625544380522914673754606668211689365511786057325964758134637129591982337103795367667512429994211226562692097978920494492911252675162593222133704003982840338594058899058122090964351969075066676144341173308930146653229957158739315022569208740130177100296700402096901634022005477700679301482687243954383281444477531894578876920600815909164919104122613734100727056649121167026719136450052244351698900123911282)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [295005647204103774530083840,769333375756544065147834732980940873372857645177379841,422945697399938532905450929334250405996047468836633352004836137987,2416681425749963695530650541060,1881890118967272017599482240005,1911609143571648241102979341318,32174472685761461984263,281713808976379604833344521,2080014525801965732132583763304575209905163,461847149182795861154798605,696982703574088819461061451322750323268623,422944692671282138140756953240327102466115961940281572122483629072,3783433712218764044866278071313,769324606880693346927292759049096219950113890451987474,6302292205384856399928168884080996320569272824971747007507,253902993706008952314042989545632242709,280504588657422124186737686,769333741845827723288944906690654306097554191384452119,430393531643407235837729817,305894243703966059134753818,297424236695074984881855517,51628672075462578675404207685579474954084375581858390009846815,2337464144601003531920529038368,5709649635919088655512741982900857830319365154,1065605694123323202886403400936096342299163153603370022,93912810278460026352172010496179593364615970036777,6302292208673235083929347401374021878086936211620034386987,1911606725719918924455430036525,1842265156787323341012868406318,2505823989943959364494886542384,299849023337186274900974641,51628770125238331936415990237860274903708717617362220917333044,103776518815936970660737555431400543907329833081911,23041778062448813961316353404705848,304677201316954599441964090,310731571466865339440569403,2436525943521749829174854392892,2387025266911683102404143881277,276871169560024181851692094,305885389230764286928854080,301050276284162520556805185,295005647258153567937764418,160191284663678515975019082395018632260,37634727007558166060101,270826097595949486737202247,15254194488524990819308924599704650,307103760846097396469374028,769322778486972755984377293087046045205854780646890573,32322569069099636366414,31288920806856328879183,308312981777786339131890768,291385954105731089848114259,11463960643955231653953614696960187209757629526,31073909377149227682027411645865047,3464741530803383166502659553784433696925908852496854752239449919855706,6302367044865957313462090611617969595141844751429504998491,2416716484893934514337260674140,51628990870455866557932466560206559695272939392241106501114974,295006385055852323065338975,1053714924651991962367140609291533174364189976364358754,233349692479933945427303525,310731275958672187750227046,483584496656866072398339175,276871759909884336914472043,301050276284162521898818668,51629137972071414923828325259853310165855962899180826039819489,3842681952546502449131768650979,1911606725719864881259901590756,3763492480380958365525756189945,3763488853161210035821708483834,20040902579736923990031048924273915,1257898213499792219662293146918,51628377800389540299053739644622266297729342943012185270001079,2832589371556780382288448265656,170823972408967238670730724433920892394,769322778486972750002364494603101279410865375446441451,3464721778521565095447727037435314801328612587950324855822818052546029,28558900518836120726630940724338159,51628941815634243540267290064671044347968696348707601270840816,302259202175839142352952817,224886916450593578097122803,6302292201365280871476508976472705272762121746904268807669,279810363529517940705387412602158095863,3723878398533872686337485446649,3109815400085126236027799641595,24015403058946036005546125238115837,3783299521305122741461758975487]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 181624788190367380991698440978479827366497277358502990639017847122554450535421975031873570402855783593857415759566777930597499833209971601105868696254984010791732009079709107688077633907303635587602907079269714127426230719109357615801461343635769121083037748966852293234236572555937864014186771791269804871313277163607880648214086384479154923113066717024260149939111956379952673986530784928861570274842166290180411294775594934658715014846894570018428811528881912635992140361244571803846723356490423697288602811340294214012629665681951430358188789189320445341668487430104020019079381155807692434257706159484816066652378513450165238163482416774335516213806844747098239562583933301705821086314713278365269172399300645412816478357241721540321264534861995217266781876751129680824060887957090000413706795080191013534674913301627113663912389153767573901272887459114961763452695595746423422262519339296484070196316233496504670496613329788290090382078370930963427202050598737176703216641887161449723429017903145055114437575277398086807295287537991134812746340364192341910673463095832636195689026321296938014741405660279832113851143649016992136077937196999009130772154228062767540079496409381459069620610793932701118678345702679704324013293526197026813743603102906013968517053121161194056820997603541235192643996578132907162004915610502307561023839767324818590150266778100676432778248779469738539783705117437748185095574041142608792663673315612683484097152236530668100347962239225257098054624787039143457888172240093944149121787655430494989799716598812840039253252244249937901068005041915897571390552089002450528666391170102934995301252427938990858194425862085852895501623514351928570216737683060233474068270021923909471846566879393606101807496803185244692130324808474437677708551783872902476586053441577422799735249294736640121516021891488729303424874322517180880883396052138818137003608220563602230413384059058857295666614235112078736580913618031652207792895687868039339985956942047686276398329095639821686553871019213491630270755143156817872300135227786478524171098502809033119380934190352587487012008609192958372216597175948722742311192860907271254327660943956178622695257470418566188784002386367616116062607741392560093201555585857580227906308018313918891564014818296911316689154434235913314815489543963477862553248535757730503888171180826705732312820628982290793095564223450702072131182884115438376313532001940961278815305203869279939100589982908895056350224272236642953181600719248232694330482704218075460222429664284934652530126660473025457217806381115084219865633043182834286205441115671204824512287282714312437188614284289066414177153409024315506129258459296747046239771798295500946736890359222780068026742587475143217711768319732972799283548845053301850287175981879584757862537063640899221812204472409747897011289488113835757610337559808671805820964804353847251332646501764042294847770982497876096438559326467485953700024523526616768244473259364976943504758471280137122994188876615480352198709392117146130997498161717025992027735483221290023686429160875502789206540010800475059541767595786227744503762230193805563129264025961585839848079939254031428566317257443747460080518969639863447951300887434)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1306839162537352082585361711334026641808906,28383162626929560136810726424517168224730789204887457678357040709878029838,422939670695591825032473792450310067508962528863556873942810631697,128627310138254399668458335252754284172585120603666,2080014525801965701904715870424972638723605,51628623017646338847438605159182049007466250630531087632834071,3783299521305104727055732284955,22717170368644487329777069427564060,696982703330798934589404045295049543491102,284124281611710407660215840,422939670229683239190396366885062549396891098779048074175850880545,1176403965300683119397375544716013274770786280733285922,1185383431360444186926818984328230087645930449522007587,1164431343887668362691450958566409454276143000585903652,1224294450952742146221073889314460436758871878301523493,9710661069704758779304501119616864506396450742038349389351,9637101283743196114103300462442399057183813462794479509032,422939670229683239190396366887721329907019424654860929969130970665,6302292201365280735349601013825024637705054344093715865130,422939670229683239190396366887722303581534736802313422947844562475,1222349411472561641958195561862857022813772276193054929246484951976488707296302860090661281324,3464721778521565095447727617396268033232124868239504792624790530891309,2638439474725644838363698870982791784490579256131596773631764772705916279385628206,84415795567524424396280674721834376751,295009779797226828402892337,28558900526089675608294316799991347,165508845783010271029999256279255359029,3464721778521565095447727706599250155609017934570011769684819787849272,383170293290847659277627215255273276164900596281548378,56377825827973983313503,3723877189607782855722345995872,28383162620341314899989788891612948310932519844037728054572316262223453795,183777976978065778931408517,290168910709783553533025927,51628623005662389235453675714693616184947305746378132772363912,299840317266700586930937482,295005647258153567938289291,218841106670827722264288916,305886717522460378378935957,3367337155829698736953710190231,217629671805639133624311456,308312980876996044913450657,1536052951828072499243536197904234354631142633492192616841888817798237134519429290600689770158,5709682301696517112872505862614483629014392496,307102579966246305322770098,1881891329073611177763602407092,232516414338828424395693470259268267313676283398978083231693471966946653773511,10304662544863821337421197337337544,297429254335577019732664010,28383000809648661261907779891562259345472550146377318397038002592293265099,664292329748109851069134687919590429302477,2466271563903627561578576092878,31732093114755835895503,411052931922660649335398096,4040782583748739252703300099794,3464731657776039245253083018112815099698344408766747636698238057848532,769322778486972761966795828899582080997219452780682966,11463960651933114706875083446622231508345822935,304684728327017046973357801,304685909207077049893134058,3464741532009469524893361125530679612176054099350004484188155160436463,233350577779496883288153842,10385831803401509659648809564413685,3763492480381300654490329718518,233350725497602075847040760,2337507670653596743769121791737,2456330566888990515666221801213,31436566948994058133248,422941478795193620160473478258525274327115191593836795801150037765,1904750941246601896407437973660518477081480316945884487355727249849911930911923988,252580904543996712395385896879654739736,304674839809333012953571098,229721881895335532666101532,167502687241840722303115969454858444574,3763488853161210035821440048929,37635645818847963881250,217629671319171210910768932,33797912324418076843813,6302358062110136205864167415997844794847491352529091567434,3297028567968915281,51628672060496801730778800875359585417655565187128438564724562,22717170333583424789534391629160281,257527913670236370182446938,1188376586713697876103300130865626098609807548798345052,51227035491445810179175364119491906576620077609824733030522728,3773396000105017661556276895593,5709671416650406830660932685166198241970921323,4169488446050004713983294709612,270825949715664147240853358,299840169602647393511808883,1663987281216199845507476791160,203122561970316361427984250,6302385006355704700929554135924216872570929039449511305088,1350360741112993794545593676532181624463233,28485177951572433969048,51628377713585842490019436022790259790060980413425713493450651,680645826161727560357973508662190842191772,422939670229704202971443680126387147369626935586830763201281007517,3464764567867185669375022243708128211504332136143243510877432112095136,3464762922362628348167883962527283689357939080748194674715641681420193,2297859734160186512993977278370,3464762923568592070989413051469642440550518324340618064405502199734180,28383000809648661261907785372461030060135981814024450745094924969523224489,51628672069478095113606893815025370364624278677974477992239020,36749301304219057397677,301051014153925468938706863,307092691448566669349494705,15416453767772203485967539201744821,28042366043830079954870,93912185841260913882519003666497025662309866545088,303468423089315751056220097,1552349239638748387933683763385176083938768922301653279227039621150396052378195617217379508170,85080734143368687593267697174912049100,3464749758326169760560248915593809047409297508395489109698493562888142,3464757989264459855367847373792112421383164834830100557097523346022352,19879098861214357296182601432866769,3464749759532133501341075811716181981746478462453692995766595410862034,28383230030087237128040652554773365303020491065415164457068700093164167123,85080734143368687593267697176254226388,30992789678531565876379096182628309,745385576194847825272360970181831409308952672137322454,28383162636802588093751146627579646244115453483790952591655097797602582488,2069085621009909281963020679366527894298589,769322778486972751996693305728670763447763384193916894,2069085621009909318234927392527706673258463,277164646267918449668315247252447305699,855663428366973809105942554165680380674480029438917101077281988782542918704141320286315162765528857255913,11463922532330136479135142166734118534795370475,301050128710209930880229356,1339503611224888571765492506825836255485934,625343360748342959562082847319777619591279324938923196734240333809,252573441607734292372735902988023767029,28383162620341314875472854124085822723348244620379593676909279537872379903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6235896957761720184919104317600998116864609554747623934237573083892216327783961877565599453566730110198761579299209339018289129904466556647820509716471397142720827670208251271062729372666706104239983787925600922388236133551494002312515831662341576201161971484380656066652891501385196516751654873311483238977619687656373646134706181364487674270630729401202934686157013722293008220175621864435802598537973699428590284282064269868363722590462501838454326606882470828006274734643679662949579178761471430712756577707714313257775198082245228311748354129117370966772095103926550297323134297208741178809811014107503340144890363928927355388691795470914179992036600977615305403511337087463125033388539511292081569565298109867635723466303738055270485829079039860698073715657774440282611034979693208840179504822471957212550148484209866800630599373600476777980312083631106761269710415032056829205802466426397474222315308554645996155172008067330593829992979770302815280892298523931016934040954058735033678243934362602676625772846831952383741321473525711403955089327747922700746406786482381568073887873768247307281848797980093904190755110858860460672067085111067356096869183502320821161470386057745410724499084297411421191860758877705065612282573000310319143551404405747512742532263796942081475438840831000705554138431622095836533737550776051421655249110094031541752396906341951480986065963919716912053322215270073970243313566252786586476109925159094261673992957984679542640599954843449624989886574332658980659028693249406971545102745205368612824987909440389879507668412326809869235357502472534378156267391311435414129516421612226464049660494875319459229974836783817563746681500524056867940852987660959434532892069470926080438040818447518895247905325559829722702243662184125069369848769627086890781615117891593908483823605503042781604743584036722417657629818347488953344951412126763053573689197948498336667864856695800771018490337500684239423015523855564199893880141564788639531410993010239031193700367518357104949793579511773047939355381006998875608696725199585870666986156762238675229434235341984111360731930213523180100864841244097288976352495875806306719492445654566571952481186999120099237233232420993464246741606851271930689012898103371260420951445853624874905817385684680398621876084476598076320693932719544545731957269638200174768139694501559901008559703218468532652430993713706124416563233982897272679957368382283039493623151048872283107109814888364301160588868616607377509668614266566103767674893273501411238367370556594170155746387466820865711233207415484548610256866399093348525215508234523127417195036055993215985857850189676048674669393186731099303194280728304706028730965730057591333363918832860781166075867031095311368717717118270912356136850187900692390080951781472145772792816682843753918413504436551004788005505489460819267720129764187430659948557586646237815840584422015755735736750733260242284517474294506011539930596317413832019363735627833900781085883200984733186318639123282286138223966774199682259760181619882145203403352214854075407486515942823014331423788664384655916164577377726489548041995516599774776436348625542755726535025660334399676888386409831796180298537697518944575075690914785080865990437069818069893835367400244853341563093330208375645632309147768815540614863287292634826017067452668228289093643370550183256575389049055819872977552837345361288663625808864724158889469529250556843676858)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [252573441568105699873661650736127025153,307100807313386578793242626,287123632921345231827787419304745279494,1904770847761001685550076687597518854972756837560393281324486830351378090500431879,3464721778521565095447727438990303785232955068135595712419632936787976,263197366609162719122230830760536317965,422944893538474813156130644983902694116664138332374189884634177551,257528799204034895367741458,257528356446190115055902743,93911471983273041664327793636933095604789989482520,302259054529800367040471065,10304702164988673883398495185707046,297422760919513692418056232,20446778552776890976761374972977194,232516635329539234833920814922271030759376874089596353801563498947127822393393,10304702164988673883365509836873844,359171079613481566682452550852188286373288197348677909999674275451180444491895,189495756791839402823936006272604502433930656772125490490036153257919716355516143864324224,186766351242962945871931991230641742146,51628672045519696943962488695983472326518627780119544972583236,3464721778521565095447727037544221110615404112750734869043299456590149,6302361061478789494660204311102649617183069235385774776646,307100217017585012958994759,1383072381612993034736444949953690320281928,28052040561963615856241009523694231685713016044959883388469569277982974284,140910500516138316243015288225541136769,310729504440655802086072709,51628672045519696943957040854312551387681440533014317412688331,310729504440682190365532620,15603942074931385444066260237370729801134806208389915467020162656230060053184608739839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16199097381590978216839204264968760582695705153019887600549617619760231344653336256686214258949149480052402171791812684988451510158586638639918867464973813071095026743100652190255600986544632654038346499997926678860055904208548252157667935619296235635189839494366735747871974723610778877656475813446121888789960992995524676084095616123038973625740623372931956632019963815327121464990946667353964188654305205766697263709719462987260296993207137761736364769531617141557928033893432192886447816122026847305194759540838395098445885427169317846880110686058899691278795827913764956389722327009893835303722858498051238918478631022762498218435325427035050588585094044335308944507381188194349920704401233382957642379592834076903001761100778813931825727275793619204029488703722907205825957753487867849037742263971162685185569251432162241371797444985115719808419655326200039893438553471174320673266048930335224459005498684976048123190995370174952245288018256324246750223683330140541274617157032579716707962165088768245863537539410604474137864919086715617007186670081474304900258129678689114607543279791409892650311360670311407660527461212942100602375036519504994066333070164011999611414742002181364557206565084142264147344362630871301604139619813472442505041413389440929264658189722180754612652365159556320119941446746256281201414967086077772683081145674580195957438266768127943066916922144902618080492761147129227098694573178935849855294466446083199607533459303627826818388211967204465577560805357418860765637999456523402328740544721813628725622228009869287100427144238676055886887717535510139187860896137203969553917681031679096201477910536509953345749322274764920521586139826809513912177335433817987940299866343964838289192346161058872833188683012221324923696680252226606567326422554109162128818927300994366175353956191325537786903990994476822345656491497795747027804429066717913217275899430591020989925267755710048950619546978549350909999278852761953060498893762357588728367160695362793388390471196516952221458487600155423696987617071489157406865533960254861515447513344934115994986069068046130619762160823410021732224801739903397589920138207871935503161391716451313516623863142425327795910159291532057361287337957726606860301311779747092725429524303667674843544269279730939412849934152540017666961623762581400551501571567264706277404630562922922578000091601928314110322373986940096126394416706864582360065766845911866735272781644498649601805152803003320151106973209302974342136696801698311872006323267053109671488763185091130736041645345893269314772187953837575206508865216597925110392390001950048601383758787674663057979330151005287286105171841718623242032109419343147176597667033322915141691264918223028551868302450314608058500106524505571194505018444342450701085194249315459989713823253863300405805690663494873443367415655185208633933067451307393889341619872537481011316656920161961654127823102)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [224886768570308230012084800,3464771153300918425016915364337010424569252888531484393446332807029514,22798696196238291217357231226659604,9220546852599622759398538420189704391836503472924705727265,5910009272094356225628270548970660825883255775573027234611,6228783314757694775962271081833601498903868949548164359016,20446778557613037031151645507855259,11463868087151429119065378897111693707403994043,459410260377588336681722812,6302292211961613806036833452702771844035149142198505317311,31436512846421143692224,11463960643956205269035710682247169155566019522,11463960655256184696337373128881749159046685635,11463960647280816721627877891458906797364618180,11463960651268500708982625510170327978205651909,35126762546024131371974,93911472124837153579370715777804308509132345451463,28485141944798668760008,37339507038185021809609,37339525052583531094986,26714002272551601185739,37339687186570310460364,34831578539479455081421,287751354254497071139169230,499298908349729660140626895,259946208121448173377922000,461828407164722774384026577,285340291827831633759871954,2446402867910741228296811520979,6302385006356373892068887198552753299652298593270417204180,1881891329073755308344841184213,10304662521891426120934952484348886,10385831759876785952599403114963927,10142413177599551355144972179088344,6302367044866180489700777754573905201207143482397283722201,30994017786378045936772819428778970,20203696703488673520364641367892955,422942081544124697862959121768881788595709728924561094255341872092,422944692818431649290699835384477836981264443889235601360462423005,35049241881443711800614141754647518,22798626846204369433636498041349087,140908553385004486398664453036908520417,84416120135587216452368126997285970914,85080896432375420562882314983457563619,253908023169185266345754480522927449060,84415795567515961472821514555293180901,422940876193364165680307985609474499474895557710784623614482850790,422944692671219280782167758162769111950710033532727004098673124327,128627310138182612593645093906624390137673543361512,187506463846200256255314477283231732743057941510162190457954153312467069957669064269833193,104451102095577857556877753194052780844052737968617810190097899021306508630876626011513081392276481002,37339687182169042691052,6302319151091480555536765221630080047642748992718942905326,19797543378680824523145540501349360,83086648750891897923438366452066591730,1904750941246601896407437973666509538738891796898906758078008946978123179916207092,23131806249003833352531250765698791801016925875503599913334491364492098823436252685301,295005499630151183516181494,233349987663883286235849719,3464730012271481924047040863143636530275235509108021217739412310991864,308311063262366074879845370,37487819466751491220476,422943085733175021791936855807351468573474025739901074954631390206,82161009804942243117818161571955248030238878719908326104245247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 199910278782870177658737169908277484954587995126865028487276353965333749841474929131410889346776619648300073038360489720661992965939644040629004887414186199334582118775452129711824654726640345724371549229727346189692779457171909228348909901305676838217694744055710787917970703283522781990302348259387721817307108476394958137964614956607907557294526121170784575055478091307597550872177965544677946784036648211752981878768474409083410942477790652071553997634517504181158151104064515926162679076688380959271045909079420588595581139853896959620383720350503549371771232246459921287785855582978858265403576362383407834348931403652801881790582968790559286510696342600992392204540552901587958531944316016259813527773317388364986229182099916445514956213726559712256787101252481419638487818728524925542286282917037536065811999037247915102224895372977816139163188585845352259951260861492800681634861068476193238995936596494537549586452209706283448955903783348026756977402424249795772049530981745067287977626584369580971253495502593799615936668586702950808328100384331047489043701657046260570887213949035243239330783759206654054226265655833296325303193068752031191277495742568739676706458486063536901827690156635817945409557080903254569202490209421996284840128327955404280130353180583494200046245432597405738950176156168991070398518083833337496391124473399361735371770677544045320564117207032587318368463087885949851416307573034909099252327637966947964720351482564748956057231527832603601976340021275197445988096076970779576212322954382404546073494788260387892657471749034829964390711860823674405127851535243385146604461575899302084975789778003172544408820851019751371016534140599648401766620597169938219158859812410474049600996343254832576474776662245094736351095600322758946726340070404397432341916959976828107196142037565000848125916859154926622762674979938733363980485674689485215074682367198027371374444387778564522688657848036187233092156171385724208899725339050845975502929567172300583656872505917888503980042775571467282852674601956796963844277770195046882794432437016498615021917227826417329367216024760606812950280904584740201758031315563979144514765611718552935528147810934425776737449711572255338603584092435725104234455448003989038468269122318186585403464621669417395791027801845579892318312771556638736419360266791058879045520957731379984794816203334131074907090794231762487940072615377069628006871361970545511207157245840653242734160914342146110809653011344856771735989177693107386049268171806160061044548286728950265387473432855700662131672386424282750915490818002924216024950312911137336322610261547065006524552273096381425648417773818228587815240704818680069078781955656261004778315438806856972258590828850597132343123208747963879311648770165465098809915868778377520913088382548205033465093213301826907686255261401350537943699799920886547388411790025447029953272458922221812238172442068815400207806549906606837721381700113144291371989620608197046049310362206541499978169740364627496857401511662113019671054348743559034178525)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2545513032424336043826134099013,422943085733175021791936855807351955381015074322840376286241236074,51629064415277877963598143131352020256427478617507724661498988,419651272315817938743177701740788128242329129060209252018332378261,252571494337873805696006012978543305906,2823706817505350751041412447029617145629353257498592659269158438210507335299966132,307100217990371337154733238,252573928345897506019594799045074887866,51628770125238331936415990239077249195325497042095493535638717,307102579966246306396513470,37192960029470453769409,12668042985676991972851029986904853743411799235,270825064271948609182180550,422939670229698214833369455240871472245608003704010303062446580939,3464749758326169760560249004834903460631237657878222063306106761520336,4468072241212073170,301058835699517911549027539,127827189972884206616406961070597073203144293869881886679084267699765281798029844812539096,127827129160717136827520779798257073301204286482408229461922051335403929300268390773564644,264781763735840319162918172,307103760846097399959528736,299846662153944840078632225,37488252021224001938723,20447046011898444968406301624444208,299836627053095747364758860,32321992601750800541014,301051014171944261736048008,93911471983273041664228747552867106377236007757202,3773394791179468282695953196437,93911471983273042232274869366882081910155260863901,6302367047423585178791171042992971710821760554417537033655,696981374102704114470388257062384223167931,51628623005666408811123707439199555955107229242751473786955198,6302385006355704700929554135914310934405006767991968900597,93911471983273041664228747552867106377235202450943]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1824203908792878002232762144264694789975464921997944591813935689997905162245779947082871383842414140942485244335972641415620889970412531715333401619163396089592317183717642050898128540494790950982083749233144796765935605373697363639885978469483325295833432620601842339010602286226416395087221591972246568260979025311280655766287115828501451584839990400545702166469005845587856106841822111994430474475069226340622736892525354962102819392035448448631786023029776055564082615643968338907719622720322450596740903433708249111500093962343786540165734206650040752749554147855475466363342265238938431037943283699634214577544509185248720957784196482643905769154652312656414325835686724769443809294930598444746215752084282661615935878064195787005095331112975024580453304882141677132484747338126769815438617947023138675986228526911274206359166251148756358288463668821178005932735045562162212851879676680321252601720903157470882924620135581647071185696028978475289381886182847431887929912851051524609051100469335849197749641482763013784628697290913653716235690596104740737464199032663653972081090077893795554838563488513319941291043460501986546058322652470886912363958844947229650670835340770369028968828175731318131738796520041346810569006108818041424112484986393436379848969352788426933327291229999125367694414326657224230375832262261994552719238045787508689992726341167388170628540907207696326486842965073887117573528986908511616753773774948693586305833274234433224292678060420544011506424306112378127869464716026157509738404874242040249636598430163403083416900539903087883651749240724763154966327762310918868866769993507798647791967138394697612697081026290862276179528275963697872942882466308820727782148118787960750698474554779015441414145337490251365614458331680870180706228299196519705847578877850764420864539162878423933699922412019583328369770217965470341142041664039315201127876757181437739648045202062291636982760668813032544410280988669020821050836628018463428507492905857327167241687331160071832066083056869621111865584071941666449110612237967264459903768022153271180647007820622577661588644583428063933941080005996848588652436119779908599533813050996714461273197643297079440958931308939022204781775338629498888899959254988762557984543420929907383472095821570056924146955767154752136446317114565629226366751482170655251524992744418651767069811980126836672580075802181831923054541708294008003030644714369594813046049710839133577021646832361242761484808109329781902701344137155461140905081683537263295401459973317017498478792416344135480246431688876385200685174631893708701871857140693679424232015948211095933714648777636536661473865505116002740833568400197501078716149947560190060255019763185838170603463550617436520102381891301654700837751890054213019420858315946013288149923286307125367825205342819292080620539299590723878527960589173204701562676324421428546226199383130594611860004052188261675560965127789971779419629825341214831134203379292570784)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33060384707474399077889,30586745294861335454268602926540402,11463960643957259954335100569109214412632893116,696978713942792017952130642326770531477181,1399389981974259639743398838532967449110247,6302343096333369899294031113216393879866100094259799795438,299846663072683562106496752,299846662856510779992319730,249913362983719222503246424401524434677,14006403423132898435764934128416279280176998138,51628500406019120276675237165960491065901452490051310589716220,1911609144309572031849968477949,170825352048583646245404213752563345151,19311151792740029461037665420945154,232514426541520740199183148316392348285354558282202118141669567038492436473613,147561995675193791893482961208871528208,577178715886418113692707796806582042568465,422945697694222579929969595498036932994499869468670152773692172067,3464771155510948775143772986061653947690347946251126367538422258214692,158197361104602996551509834839517898533,34978125583383227967270,304684285605361614123312935,25385530366486105663273,20447016290455841378974566117943083,295005647204103772118820652,295005056854223827994552110,252573441568038000027763231499122255686,1222349411472561641958195561877668572600331095096455217003766614594565371402001428170009618250,36602375751213969745739,680645826161727560357973454610199220725580,2971186666981141018193452115789,232516303856975216162116667059517092088377145466827467341191695658304929408930,299839284158931855453136818,307103759549111285078337461,299849024039802788860700600,276875449258699078823487417,51628770164156659036900607369695058137982741705940025839593436,2456276161389608552295063922659,422944090486423183863349079372912624950068378934043942963285469170,422943085855873451611967396256050997858976478025152930725901248501,8632032662754470944419706298198819825343879895020700346361,30535354093817263712529572871501802762111158035601635391842298,164843095772086630362388716330688980987,164842851957266813945546993875103295484,299838988722587389249497085,368626770364443474473221255534230037367039029004020593364694738943]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 71395658873371326408801660413941809480686401022441398676215933778663432481691732579421797030759094259366279461346449161642554587330039253272763030257141299708553070514336324379742840726761189678991722787102915204003886055548003457422741417023361615618281553520069454494473720968374607285623717708131428060758078455326500675902354554189198848769335819327151977344853565843125166363903837499335819409661274584688085534115887110621425267137491966260084828793280587532198232700630427530303901991929640686906638235508287553108613647760202604463359274519842085668792780507833102579426120372548309510597746091781929199086669342181352959749626715374089487654838381186334791872000203342491626631844394848179948020613959213359369424070766652934643135003761196453585210092459042664687515256805104928172479978297069479285729388723031781336635901956387934493464403226119086927193393436276508313774928329775120088874923388404470776002570840724121281288193430769393547411229805682767955463838912348226445174640743776009862821013751163552231958492147661556625036258239585690869836593426860563977483919314897110353676344470052353763328171972176192451419488334883903434599678978713884799408359165021561664886260518469723026116675522777683387183499405336058125087913775443413356519568748955032045888943160626996404314993394372221837869929839195355806728255016998400994665759866562935588339329222278620918124120696684849969412747603121305846997195740420705051062819746127274113709775558731961983567739919058108387378394866227757125593863365270708853563639222695467826771635231516443660677266742739030285488995482399996837767237637427855723470745386257519813453267014611343883306484551363077690702273587827883283205854325149416736878935576260872781160820499536300284194221230048362664318999553812432850832047582514226392172644109721341404004863554651728224802345067927819438628606175360441439553267238545609930262972253833593161834537868262321808950494647144052507206722967631463515032702445862739973447325917665978177268197723825878654701437043353184936164873263888940291127180197627879752096995340846656420584333638742394044082341064300854246532439603246113619469330330501740472429005037626353014415553087008521537132211066260542745652297732577256946738874633916826956143671492364541188615477816785467242504195815408428034666379220067612394896319093699180003081893257100148609448245196306929947328174733669891283277999556348587339269450940241155184684844187384780812763271286011710895138938175368037321267580508875668574598614304079584211588934987091652362455959255737322358881236790197715979566974831601971210377346197494771998225529951207070754653593351945286108569612167372404295826813846051206763929854072894036077181357418450557351633974062806652417829601488124306895103467480857472511699405870143619278112092192144325497621591070801139300027415038023508729752516459846012641348521266173959224930609218423947090445150415591958548511785164325507393765079855389833621677264605271779192204064121798580798252142825342)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [232516193375105544245601113099314140871890771629397363095131421772055219677293,249913362983767581897664624177659521136,1633520199123306331118417711727943976364182,1633520203991243121339380123845104565627127,170825352048587274055880723568262097146,51628696565448350798222335383128851163157245545914051981879629,422943085855867453973285056841990810558763153358174267223515474272,259947093583189105867467106,28383378327897068744251871953341075054764992764066130906591563928445790599,232516856212360887240333364574100869550698389730090681812392026041887579679137,199398155171053882312919488188419680675,16994104410021586033726843290196558053991426473,422942282264152889739037311568894970643424259284170074063850056126,24339961226686310358480019850045889,1633520203991243121334066812901575324314052,11062411117433208151414344444596575514402466253,270821817014423907130976718,1137489657329565032019237045592181382148080804557662674,3464743176308406381318901928215228481635672815622606383817515159136731,173989272360851588255155064894180882573461125418968987222931137305703979382759582895316803506885698112115358653013299977446369791]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11227301413886295441996870364555532299696256193904937792852191398810086326582719541252045792455569647660899522828593956292159453627830444006245608829870192629854708944642747305219908572044161664335234025387315621156564885890342317227473281186667767461553656708680472233485169254365319372418082033488953143218249460389790959559147811997425645866986172091244179422029769222675106020911216906678436967613668691698444472348511959658009103353868942205855371129536929815837121075522328623958143329208518919105363310624241202803429973168086785633059618841439887250987309489909797129213137285223498258339085704530031964114369641154168913596456980620741694453830061864896632302388407692413767619658510857936786397220897172692500489163121540418416130507561985496068954803864828619846932570257004342636686174551388663799390974249716439991693196724424768605245664978470233670087620416233754654385494974133101853829178512886554135346684623966745441416355259087120313569314169585808420973709359856001279662089147062161345000193311798055687466092273857726353509332241576154835957277296167112753900544028836621482107390169519503938533707729796487063810529777512799547059775388232749743862699004634952586447186999635328957230241074748242500463324842960059955709770262317259413915088280141383597075639693624421813730527993814198829481573346975875505837299906427451723311408838607822081396784379650172274577749888089860332015681161718386429092746012618023749522602898632658798755542496558216633511672346065677425154764002296950794533796274758966844668060945472721623059489878494892615631854929144252845032820018400735054574897335955814331740950646604929977319884824307556659482474695931152855656518089323965982730927248199132603125993383418579295709448115273343625373873302122157415325086755984821144715616778704881247681560087194087023722260849581738097373555081208584975422329971426168428089236113418510107288595157894321662976306876184736909145416805405024982569593594045635426875573253001050699861682764087296901686952550789305072498951008524887501128238711678067241975112033506623812567339165512543658961271888293285904535373872717408022782660132430014192499937600577492024989722560497162797313936884454385370032420991677900365219526999354090457616661992048255544528530040712609832835352105195033898513862678765299759554564060296239755210684330315311140718528360070082940001690961309538859228920571044898686937301715586345610356719086599949695996464241874356020846021192308811694955820242789427857102618159190416568946841722506343247431786296269293524402297025042119727925825471306807646050456786005881021793945681743844725473520720695412724964897024720034118144672288952018846821720766344942353439040141113841912332469204071774743399622603318506230492984308325850491707489648968)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20122418451814796624212279523322430,742385843191913194916956916405652336014580864354069062,251482546468226288100485704,1383072381612913844063028620911969246718542,28383000809648661261907785372461057279402103151221054389116306700936358479,232516856023634676543180886436852762767529510428644084184309499231770636856008,199392962369014254456686341409119447754,222469359995307095705201356,2297839181240535336194228267727,70455412472758985807693058785398696656,24502408619624691962260516243974867,6302307178469130860481060580063511312089665280366819814105,769327529749994736881592025782741700722554056279206684,295006385127916516320357149,166168915966501173867060172761350679326,154206107413159216345323129476991822633,2069085621009077348776968584234575009327917,2416686261896018120989047171892,20365450848792587464519435612760886,769327529749994736883376907543263678578470178789141418,769327529749994736882322222243873791716424921722268590,769331914834894891454222743956976914204099582187154390,93912810196791595705488896880829558331449112406999,769328626456210896922656785666103302567305356338932700,232513543023577521607053031403161585248342339391642607145830201168734541458399,696981374102595161235098221051679571749857,166172485660683059953377648982088297442,422943086052041860307924223665214000824989506819979246682030877679,575683305048298637479817979372127178005604189483361771714495836385166414686418372754938429440060533910517,18214425630940952983656158075221535833978619439098284923531346588624108482017721494527]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 26323591490459050624570267965028130331024374887995313674511626493769716421938727388886663027070973052854660158122048007652581834021459200706786931261530742899153000768933556456202114886080113798242651348874531023095057914468185836515800316696268704746000322339436786366995662415993473170405276013768197000384562322794519292339679999113550650541114216955644964019530494232910731738164732227036006437776453011652249832436783235668987881143394356726989119689854168575593737339948687577058918595741468908354206774831593044028488896811756868235808077900711459905773023653075920568051347899103027070877297786037620439940873183973316051574837394711258532906648991433880566500479243676929043922679561047383879369408643504674327437215877275635288283482738180005094431363068804218021882266548442565111669394355014215386074469416030594277974008511611543073128859167613074961378549494495148708837979957582237631927471752246797586768593848064055324264599806120447010213503341222590264020587664038342043084856068582765416504599440478190074229271434859723081707584105199215785244620242194146657088027896025925095170742758100572086418850686829628311420072863716564188917707146819080884681513735267594932220425744271891276534062928488038562587341861924055717578355532163495947849741944041121159800244853749526845933690880872862667921913623199028320745910027660215616545199440467337204201840767745662818177694924810975757659935682068482990382967226220925503561006517084174758424308960819158009613609770647649473332673598662772886663387856077057279299128763330732510241025884860041432363334373696587652565989195790778761607208301155803814633197250856051193823257807178381102410125354393325250670288383442186326790389222563973395789683451730216356732710207172371755483111471710294369655734124186595500654579215784102848500886902540973484620409228454651309331709331348427144122642795670287425675348128787464955624359963247188489859818982330511321811861908018773186058551036760327315750486196566800070037089989233786876065312428441848951893750635084371607386342711839588405647950453636811861384751935065832699640257683240263386899407925965335837054582927590688580232815521063532701804833180032940234651156970272554507862449307386183810489466698929684988613385900849802322353126074626540690308776537921372271893297374475491712139068520256896252781188606687488217020554375653564216264746914222231489433288757427453414572491226452880990619275223895393432842633164203652164021036589859894143784098474008139559382864959839620432265896075731428297266629411091108997394212269228865705761693177629896342717706197103213270780164496679401390053812249165430779828512245595849886231627955031012564051126857402920808030125338052858336364072103221080514667583731136493791770179779622804306727423461324102865544253878159574904067597325178289928393055079546852506819601711604946216757)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [232515420433441181465394572164022149805275618163882306788169352779953841253443,93912051971434904404491214084807336513983112424523,3464771149885929881681483988170439532248073684305194219759069432523853,307098446670588099741789263,1383056425359871680457920214349379871255634,27451854001304628014164,15416493386689754300513593473182807,307090182313070274271423576,3119763660248212966100201548889,253908024268477234585381292860228676698,9342835202959331094460705424909822667859646305154168138847,296214868243694371239439456,211377979193870015078772825194078143194743800116374493391193510806106914030404218053143651,224886768011721136313642084,35273525725333334174821,257528946796050267701947496,3464721778521565095447727037457092873136140533957827004718100206726250,579274655210505811475173079123263804744314279277749439596038368386,51628990816576145545618454232139290340359410017689597304777882,89160208999414404017862446824713339685314492574875,301050276302181319259106485,165507384944386073441750008495074454714,1911609144309572045044108012744,165507384894864844945265952432606915788,769331914254906729590346636837239849571608624687918375,257528356446190116398083368,232515751609368441254738270918716052915400063703775724265350542536331516063028,232513542902257761604997772926171541288647310643900335417679741882510043917621,224884997610810762959039799,51628770137218260857617400129066754054150657924312766837337426,2386991415807944093889389047123,422943086027506954550398418895163960118764929091421702429930564968,51628475886090466110221286598672208610761454001853619722694080,11330128952835665101802556698125895544821591490,51628475886090466288643581740529398789293442164197236644687339,173989768223436576045469746587894259718360137629182867429349148657575772700751074492429641814916080926554240530960909012826271231]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 102186393446459465201087061335639984813134802142995067644584204416976652407453690696991264633870472164911155109473832281861167780985050505291795728273675206154838943201058830520765235978181002125300744202052839561185667195844634740216093567786289842483739831977232209359269638961004282537343414459463854347694077060213920141835441362786141788729944198126534245798209574101086115098720689178040682842937646213688595927207756000502003181612100925754907558114465065392426369177674717856198960948764687836437734438955899649129692631434380126742044236668464267027500843103065523730075409228828392997944922306597237527703119152320122150126172319493807704782512134454353553045518061838791296983779937468203210615154811920478599822820428102409005372331621412529699028132196709146219031483399210601397103980505080362212386952902682231012839902379634990831571267318963670300840468107359260493729571802494180275028955384607141806956119611888555827897295192851894230125190380422142925881688598867065777699619427576115995301129066833405154112175621183433408220517761719548706332647428108744725857973526455417887220546188292956731304840061363940942440765391731554567675890003187369912179935450437119285815157889603184990537582406797614400795519821356809537339490091022219087702248255121599339216615656072996738103302381246772779697191732310428138128133547855568838659540238732461563371903388297704084332202924275785914476249544434356796913843412626634519586848582689942482696091599725337391132166370483261346935872085805291849611113083140500731856788251503055318594706356161365278235642555178737563850765709180047485494775229922703553951374945919024713127168591660012962744318859441034583357479088483651547559517720169193817620098015545196308741338161989471528726019915523571629575092351373958533828023141677529377339811810640769516914805581605263281216514342016850947970283166618776020945956490129169492870697019962911582402161886493564107077006189108912246420370411106341146311994458716708097329788118153168407111100261961535719566497782482376299573823436720599596516766575433900899496548957523361369057775731645409914219424767021576503597722377835202241779907415124768871660121394508245954389481014192578817567458427623578188830916905677247529601845229311937801542639291623272705930468550814829533095551412650526637622125184122073116877855164325171697240833940032112974770674698746269702217466181774286611621364942422796447927493804405862709527812612938952018143229179869196902555892451489959034283142789068717574477788302574959619824424950176195706601335340051911108835030592959483514473385846805092525088031137027667931015264766996728341309127488492900225620784830587108892558036287111739036594382025124403306922937035575313804935167901372016874366117758381561639427944364456329803217027051236861336742706195285001601051788341373265625836005458078622466920693968942549920559061)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [275659882034625199570988568,769322778486972757977975897845545271894216507563356056,6302292201365280866029332162968285907199662016442379186161,579274655210505811475173079123263804744314279277749439595232931826,15603942080357814073882763456135464808536413406499309462015633021120837034490065465343]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 239938144655093917018433719145926225806948013961384616469654807091081419063557323173726276778314208406164288078077579897285932180406434960375166552717258423280827742798831049824574837894970159013264157959957559845970574923079331762325058741743786250946041723336041655984039739035788027767851658349735032725075625745548053847965470636918356972062884569099093981331538625225268972020078316544611510966624719781719947170855979792712535903260104022119515297734442972022222154201338597537784059976142895981381502740843428573417127626401435042276288670189161081209842432597699626253678694907323043876339448522483194748883889711785858246052443739407656987231844933684540309181381785777113973239451916473840873565790784662770286168502737249391370592164396845044857776497295856995756597821098623718180857814816071323840849510425686900490767903529106835382183812249413805267464467766538282103069859216921654969372917539056723775267812665717149725791427307634435085271942167611398283265024983877131976300649051641545681526740224428803671224475208126134445261528661534721916809857309261370584459226561628010692436418579513475194702998942989416849571587161917202943050067636602933248174089603209070178637945598805201766322563770112353078370337656153024142383124332468938050480492509888553456278452814385613009585486374688213104286120655549138792285961224120690554447968521862170570114839571759414439944962912214779000124649413767897281503493116694477338311508808765036425998578361847688015008649402732457598472657551033350375810525812965705677097216440694320182576413417357372876723494087879304838694656979890233840673665002028554329337823356380827344000739593018328290801142640286691926852850063620057208475979789684763275352292267782691309702045589064544867651439984172420926883213449762747862143743892004983291265292733323445310480595564830421921554847093107046043508300192351709816691977571205163500448953361726713622303707356879686227644588567667966044761347041497544578378722844388887454060459618385426707954669056927169840060459203556478017609679660788022229126338682148516718467051633365919782461027875942007018554997448446260549610266039441003275421273457224676870787253050348872387224628052558105516538011786259341369907718442006186569028197204807843084999638753221988849856117880618955808815016224662711113961708566968603206348233840078423456291257723126202900524025391295533074073921246648042344710257023537890907796857049503704737963510605157022263965663158784812422881450437594708443766725445189364152746409699314234338422891700120503550369941400606020106244568861373871722075967876611704527822085907007673058239803132576158896072964969061159657787075130971596707009735800816579055004884944135630238680877992059170761619737529044895114723508)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [270824178756166681798422541,232516193550364947052271680877480746593190886434440605813193517455259180085269,299841055046362931838890339,422945295861604856320835323515766196819601903447842312438675026282,6302292201365414692287900723820660059124436715034858107254,232516856104514512326077139685204962845866253347234649935514464558509731754363,6302307178469130855035212832196552743737630875825139495293,51628377713585842534631819443520441517727213240149830914421130,232515420487354486554360945114531553904740958136453527541086407660901476643234,11463802732333134830125011517058435549685756348,305894243776030252389773758,6302292201365280768019369939758892701106267102876503912895,5442013464301227563433993512403014267075604936,769333375756544063153749340482381831422831257317945801,93912587276452558916675596045677639600302932505035,23041778061239888141703923252998605,93912185775906095588230063299116882332159600898510,422945898561403266245181964093906075364616473431442486060952203730,51629064364378158611548341387226693336908011844970820060983773,422941679662461129174934281007944424776034565876070037349815955934,232516745676572963677056534742800682929864206000251889387458518627551640596991]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 8505032294397240350323753750432935173799335526212489350929987535247868858839847262618913036766354969489936717542267129724230614277767285563909742847301175618620314715225773469741964237124470926848896002703006842766702391884217689393237407411078416547685773576394847052400164572561862993597417828402375087277652208978413478587267948540478943894677530301889808766328677058432412823492960051690419695063550368674378698375858994055740440547484996353480021943142205766869960340138549388660170966657312479528016364745321837713176197876599835354284435047342548417753704896773663042338236632028922834655271514564729009604673767533527885852284366491095414747788509192886797682912216819751867976947682143669031891415954753934572516506371243289887578129122588317450864383148655396145012448382680952897981177686698254635938460398047507992286695603585684184299430287734320185799814342896480962496357159861797676541863894676675984736095358869795890663926358807235132474262877038457477676927220360438396526843507183727392319861458259036290016381778809555163725545453612363578618996523412845463727365418844742645619327020404687077785044477537034842513877371935336177694511794544514401731256682233800027101067615578518327945095553216834605074698719174101974508911206633874818879002936025328677961465132580130796191256382727307146939038089399935403612130132077260830820332644838913654611973722190226496404731701253637082564719709879220385205430884483507807426755621419376540042137507320821593481337263423294500563385472555147601838881391299583809701167624056946834472921675023601647080664741889474116042671273484409993285411944590205186878125636377970852644885215183872496778154748188998267890155974667749664377422362256572019539948028680592835521721651047805379064298909762921542447548396043613626062569878511819345146560857600229393788491931121020026009170069164807958862416868075445890406359148577720728428992527598426126386511370123759154228507271221297797018248028327790134481051273123515036387541937876804640447663698270458454692186158591585187667326443300539557369849569780534127511791354493382434565415653971754548971318656806634561564679558032042461900460097701648687974259758962466082414003548359475920646068394616510513747809468966687366335262114050655294368647865868691957064867564121787709532178051193623599125639564518147933360270766273715861858494873903867056786136499881079231837766799942826564583859253391030937461965151826082349567808342585732770838776495588688034761347470316936938612105308032095286292256342609676777403758325914119361704602660545354323993025998701713406737004109873527620515633383614080314809269114077989294145482849852871788080707609406569014972983810702254746374405071707317999923491570037558359041383740314794170688155377697183980834360027803277075134318051099378066999137763065440923192)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [304674101705382902470849034,769322778486972750002364494599474206641938327365235215,37634672962157171814929,422943085733175019599639771093358134873374467202724673313130033688,2387028896198043255503705387546,61149518437970387446862592061469241886,1399389981974259622817994569924820241887882,180782877922809766273437100696511197835,290168910637725959495103117,25475964284228668315058909844976270,2387025266911773189790659457679,187009140609790469613159095035084862872081105703028734182816342926106303215973629654413969,252573928345834637301749856926650249874,307104351142116666948203155,3723878398533872699523302994580,3464728366766924593861532648440604379969003940817940792551503700832923,37191987073785223623327,10304702164989264179208858186855072,249913362983714383258193103743329514146,167502525319324692124102191981284438693,280497946928776286155485864,297423793991242609478185641,658855789679516027588915246785390812213952,6302385004163452381056780837767895383969759353920701477684,11463971532990973084367945530732511433160536996,85080734143383199721626390246577943462,696981374102832860234769138515367879947176,2476164204180808097878546822057,3723878398533656460770491020202,22828264234593563185200084843150007674814409659874918537494978394630475285504719008689,10385831803403870842890248682517429,162184964348592895055781212849294816187,422944894028966175145426003724308197507473079865916796114812154813,299844891680778949317243838,23285474029140240721545706242749379,6302343098161629760963951514990510455742158360489580180422,308304569089632041884660679,696982703249649497591336151901919766655944,279289906697023172663292874,279290349526967332749226955,2287946543324916370087401501649,696982703249372176052945365776823225037779,301050276248127125394174932,3109856503562993133414639055830,4169564613099439279449142080471,10304702164989264791711600574510043,4103816290599479792122311665905450514641466335,259947536305046874896708576,276872497851709278186157025,422943085733175019599639787430899917972360176155494044879614784492,6302292201365325483861259502597299629593546644576880178160,2268149173217463502580470625266,279290349400862145136538612,6302307178470022939292985955042113761269182383761976079353,11348478276233793772418426609338717441794599864692363148311851158336378028750900132288265208411135]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 85028724426005681394160673980543655084981639911244797370692018583227658833767170972595904860762265275542246253598147934447673590065326379007893593121965222213079328564230026554413193350712961505434816004020444471018309531503944303556691593915404274850563857788449932464426719127762889275019142375677721482067332234632717227922030421538557596002400882547708597920013181616759198655891238003435491081651674515334219632841120215018054831638393011224339618745602776377255040215106457329382504139573439066195361521862636338761441725976055550563562561119529023377856569865519584199873828546820972571716812533940088985176427612710846082053464217176974237119700193278853641417669794048029829861951442370671582813538363939320107639183617822452860392499896448162459909695428569259185396069219289185945203062651738774583490191010958484115951691644806346317323971274122230452731992186269948608537685185837189815736998320826182174690005080621954770456551546757512316684878551163188740824328827745490779837094127282736478426711796417123434553156813355462540160550112908882836793149918997928652363068654780829699463666365019208593005059175996449932411270784803822891636908961788118182804698872332108479979204254779989041050712404048477374700521917435223919287695553679358720827024756231620547753747745096706977791447998935283958677189978452566485062820658278388201089446966068022896953851348657889062069829262834987452178520811424241905436578855838287166157702632799874690374328621338425088016255184760623650142714702106028150419509206228400605869609146384650749767127815691276751849348173518945157682863806828503247551030004250953859584121139866408389209062413292453795912031245107211087154038805507818200834330190878275902519186809374363807551869820758375856679284573962564984748543791553052520083661051520531888146766907882528636806960646887070911608913032607357491777389965822358622061391990600852168209322796967811912803891895103640641280433204627743619108301446434831177175219681199535924367148378945259269268151950460538211733463813272107696016997056262684766207135130607507622812477632767812245813393337549689235184403025939707091598044687824648348398103278555979522887258920499177722324819184762415242415692010698581472044127784638269853015518897829229149796554610064268374067423386026860958546712994576249661156225232785833730199356916809923714263342887502012076432669450814494177940801984188835890893692328672574147252105772929318858093129134361632651846408974458487655494089537925376149939855061547066812859989358610764733747682317224541003866806847688533228653952408018632859550208905159737902574790911422986851860005309995855877387516882501137781027126322897407995740628745632219279164897825543893550879985217407490737330470829122430653353795574189625852480031751806197123132063324325459582920736551788236340516205822114811185765906829318626225096884793231047428703392263804606392222775654576327394073325181529027970455680769776091636256172846815491332286513450270720439177877080469256886271133568888071898050022946246301)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [127825671869990197128148843563221369980953017754958983724076678569857160991202680420643857,23204572171692862585787721433166866,27585225986601521151314490605483027,696982703330798934589404045295049274864661,696982703006072392492839293779185393873948,295006385127916516319835175,16772011610451488073078474793501454906436498637,696981373615817339209939120385329359107279,7672305778163103107055169209068881611227542736,226096285172231957805479123,128620753207340805412839218417745091397708449592536,19960000754931576289883107172824284,1399389981974259638534030224914998170629341,85080734143383199721572292067951686878,6302385006355704700929554135924216872423355086859834897639,249914336420484756701012544137819108584,15659872394787220599561012016985327,379621450331966111025313011,93912185775906095912986331670741298294172155524410,93911472021391313710837346789237007397206124803395,422945295861604856320835323515101420493101929468947648790300079428,769328625876222735060565718778930313550602744320636241,274454203418564650863277404,93911471983273042232235255285624949732562395870598,822206614276554843688099780712669268030855,33502710378242754950536,256944621485904616724532526009290049676771720904399029479694817440041798251921,2693854246192123169167184016789,11463960647280816721627875382629567201791063449,37931063882811290400154,93911471983273040771773009594662162523692300744091,769322778486994542030741390372524659763418790357087656,3109858921119466405711731144106,51628672045519696943864473414089594745454020416133302109582824,19064661945593743480200273684233032993214871950242693532582572440914314469216629274101,316481786615326371199714520724237010618271559549039260859205963267195867404284925599959876766584233859562919702967801,127825671869991104735791410380185233176846504072677242186883479639263763537260192729380351]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 626970737427934975587838614524923863105959311292544274631831137524353066187173596242410343668513084050778291898926643419839157368333264974759316432788215924960505935116971116777716798474889445575461420088855428479647742398446898227213896580724648552293140331136269043096417450760354051850391044390961232983005202570307516805920651892111498143235583679213017225109400012897250596687529874556695803059270355274455083091403383927106252446552509672211329426721165099568894189216285373929405116028524862720298651218405688927079123412714489000416759014345826870007358492522709065468109758818765786983030361320183410481355476332034907963648202458442166030660552047637209474840750714781468577605727108564369107592553171838034707613799741335128909880131473598436677202720042637459752457914843396701546937779294618352625482343531099154948969843234407905929516001792467482849073981081026945327442898279261805374953765368590547046548329400525249566594838237274915077568768725177423766908185001946367050422145921176285283037748604406859891013663594142686243273242326268782727316478376452526136419519034631968764357917815833180332172324907166422665007677252165359744932557957417754498537690221971649477387094545619091043666552515284667611648724024630789676698651574937204174834663864778660784221338031408337506326688885351481868844895774386319749900305645899681269989629544048536437982485189678172491926095146964195865892852494984317145644024865089200248373298815449900063790305833630319953957747981104977461816460067212852881107671442443112062278214890494553290540422880884479684733107588161075731218561103793542043778317797922341169373622275266555555716518149522969013930591040797085051399362235143053164049303732089429525489712933636414844712734737122142953944336406647097372822331338796137626705286436862586315773272513126217426037288451988992789340832183749144082270611759531477485443072081670941435624824431154545664998049349983480968184890160409730078229405701461207687215518195101674096005830447111411173369917711010228341711493486074926425485555130809667403128917527526606769582654821628196771972117149476157804347596534277561148180732976404455322474765951091786276549282829154684965303888144757874260660630700400094800254517444228810342480905134972747337230709997783338513362335747354641696099340661887584044740595264459096358165683835101416724128414686574648538708540321161090354723624535073997243151472922156962687803569847780693553620011134760576229578662191692239405770438513135663894533057179972821993501827104066004492037969551827859289245510578645177760302550389773364007403843770560600161937173632839032059332394806134484661009984564417552024100064914529984341581593481952711895699291475269582380032834056055864053417014936539707996007747332517566738206696871653310364337490410852543884511478938176811379493071045341453082656896137566691595397330816737876689576628806036518987743335495734716058231239076728965892808417)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [696981374102832860234769138482382531114636,257528208872237526721672856,126291913823769722112944677404126492406,2426592200504716304403579647736,51628794645162966393531570777892792430184238255531476674819883,84415795379306757931569843254166239034,1399389981974259622817994569924818899449725,170823972408967238670730724433920767872,30830500685095894815816458561828737,769330087377860069286716230624003368360781484018513794,6302343097796254237288374645251725543500535782606720612242,127825671869996533042195028429098476221822936241133225470687000107783423616254364703209471]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18953506134313346642372644165260277685550778086804275783746566117966640878526234516358329071274501296756555537379549221722665388924330494314835199800954753194517669439499829321991919514666576079234895779419269646707784627070249600029137130201996857901119044297611392359102359578676782983057982332584342559231985761787205727353258031492339541717860809366596813687760758055425292185695849069343848384900628468289041658414759884577507751664257884269590923234272701962752610233288333439075150256776935832748011788102310463427882614761831947465472895061272056361918075141273498898363403914143921521114066403538043385775193741688437875751443749902795939928415061473916389982600134395531213289464106385958957487713030377813367058978486045367488771270199624284113723467012220348185206671290329196021687158952989945029356681516340234995101662478903040818865450678722373150610016286119561843420444527328209388739827238554815709996119869570342603048440855446957008970551447255347029318064908397919725813453136945105230516978479307253172359861669025693816428377034903368279136373788999419721828991165907793091814961994736377000707972262037386786566156152226527815202052557680761395919697143709254472206122701342954018796862399173542752201684179998934397680379391280646846082340192974394036065506067828913884720401520700057709929004542727507378276647272872624382510920220645965238037547251251390213578700525210620236242162584822694484442295461488863950517409767590118101222918510348033742756547627652370080002743769324920015609365230681391897374589965511813311196701141814535603213794931164563954750744983967807319308433444496580781589054331434381362786414316379221901397414253724230371598928102923384585791137808052208477672761212347181429125681553514685544000460949387108475563964410659869610189958710321916067110977671996160755443923521785523555300085719199036832482598743531563752500576096978011139295883812758547850204939287725959186476536558338537420321668208877906142214146472232067739760140442396834723947423407024597106035276617665031971546587828065349126779918139538776457092041194099546641405684870822448760403616688089214686786302189140074153085875108932900843364563064362678589908780675244324932348969378614101359007896195210027240880257813030640534390326004481132398784496505731778738097594679469541898054550207793582240758851636436953846425212464219502067297875007825679742210001180195867443715360836104752788954883006245960701498182065093066244661376428098964362222103031821862691375844145479819036028279321774783707821976319830075474903182634096786995457433924949599886766764556048464594925856324355965909667024191803976733369640150704201136459242946163961974668994446436842062290166898734369530603183141530869329524395285052755945384183517000300480470587122966615171240768788793405166600200)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769334107221155359000189713856727408930934175372556431,170823972408967238670730724441170000099,11463802732333621845670210436214187910835353828,93911471983273042313364900953786549096319133563109,93911471983273042313325275991606402311929403422950,30107896884559181428967,6302292201365503889819524271895250279055575675308401375464,275659882268902548737276137,217631442927400348351379690,34535439787401395222763,34535655960183509006572,304677201370999989695068397,93911471983273042313325284454677777698264012175598,93912230448195829788155010420585977592352804845807,93912230448203142083594957335413900751175444478192,11463802732333135008404093800590384431550052593,93911471983275700931675175990186336042987910740210,11463960655256184696337370620052409563473131763,149450006219817156521127183754206596284041977280759,34535493830598265846008,290175845820747581702453497,769327164374585406816265765934713484546512300981762298,51628794681092157537895875847132997663244795810466323406141691,769333011451826416890403897013585774627547002822899965,6302328130556603658083366538494357793179436848918547544319,93912765595281257384649636391332725379229940070656,304677201316954595143366914,6302307178469130882259796920449812677277417928414767495427,93912364181867683833433088748403817708722832423172,11463829975526333973967141962918575042658187525,145065501307824447766516129256057873365455022995718,769333741131953393219481169273768532589499521046952199,6302352075799429682152926266912841381116313434945750448392,93911471983273041339769615016326456149641964960009,34978377824552023931147,34977837320018503055628,165507384944386073441750008493996685583,165507384894864844945265943636241463568,15416493386689754300491601089575187,6958529483315170237498353892360519950415837460,51628868252850740513554055682232036097718572687556138239408407,6302343097796254237288374645251725540991706443011147053336,163510703383652418382148109888631781657,299844891680778949315311898,3763492480381300654498920675611,24339485793635942417332294083852573,3109777922941762106782305302814,5442040692207817740204392500713620205674477855,6302292201365280735349601013735868771932211454515727186208,51628377713584379783983931504848795152244063589033273669531937,143238624261160819118761523215163294284793444448546,145065501307824447766516129256058648059363360127267,146527002945155350684719814088774931079019292670245,144700125898491722036965208047879649370840581683494,142142498033162641930108759590626154086442699733287,1185383431360444186926818984328230530565972983991941416,1176403965300683119397375544731738166160133472364968233,51628377713584379783983931504848795123228810684408271567501610,51628377713584379783983940145317733783008528772571965882284331,1173410809947429430220894398189499515239389814146251052,2794064042660597805012978274870391677961616836639675355821162385404885486346582318,12750378673776593940048553856695896099127531490309791282970934938961931733487298274617541434063151,51628377713584379783983941474545749360457329931133530651736369,51628377713584379783983937486861702579747104098025069112080691,1221301295599488457044592742787946677227508406190487860,6302292201365280735349601013825024637704982277703584921909,51628377713584379783983931504848488114099067910100099000613174,2786653348949409568505869731829834921242015148744415256124978407008206651255077176,51628377713584379783983931503550582267774217767844560670701881,340167645135425972718001676248759145659423018394036864862406646040151162927419,1904750941246601896407437973666509538605109121724351819767706357252544025823164733,3464771155511046806958401027514523761955369219907275452868640447805892,249913362429097902845120813522861439433,93912542587829272402956596240757921142059487082954,2816296123794162514534303903992059025697053755215880486788849701774582251242043853,11463802732333459586393381665644799672928844249,301050276248127125393160666,696982702843813119293798148591810379397595,64475022336393367392896024818330778077,85080896363045947382709650666074061280,575683305281889619496315394420205730549139120613862684296787061173375009751147806346325601200731299920383]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 765637430747501115748810787001463021214752727929943246865008463688425516267291400502824467448721022996605968549937374691725995713507694009454898634843382527393550842609380359459545013605736350223013125540305953553792502968601534509634683355014904247564196502861734732831093306015237187964114337900272881754930677082129804698772259951075412937520999390953406041084227985895634517453367962747372244985081134535412435361007072007427507390053290455159841542029469573508227203622582417594261217335248252686176609074889946164481890832304472521710192170581178671238578521547134663023660597992723774973005615340208963487378761960850352599067150780388822029025068170440803008541232573086800774420643219175149117985155775559406157604961129638733224047403976375695851319223177133391160100956104381472671341693416581715671220156376798466545128850689326483975062325517470437359972343069502994975007965568399177165399184985063946843264214482484859532419436183977309995523069156587611971227535171213128701448530473474688533373539716718012272185996974211993234497027180079204453877655068314074563090768215243810041702144765012192175485588364167395919188296721413680409864531291834623307433221817300715010705134747184347410047399834004559019045625830454690257860229483255166048574004275707944721708022857354983587395004150631448545426953462179028020903912463450806309343135275241124772762366057757046861066017658788143298317748067742435421355295184193498861570047878345191064046311919245319168606140684181388407781800872212191986119236136887386521704875516180550485145572048263594692301416057803058415520285310880542702085544443533883928016263221554249708401833268443439838013673919343799819762990429069061953779485803138412979939289069457850112663928990406175764259701829162232314863375734134767018962956185603665930954086123860855291610425642848252445818899588320933175340531080400781043094653190184645470701495339141471040939258680287972339692870601462129111854367154121046823951888036510377177771122980048917398668965335851770284663539840855607957477078658187496943046016847855017002691265807245934915053857668480617392666545167633654139250438737185868972905222177704348505753380366799691932345952669220754879449994020203399691725385067123446353620759799661206537527373464099977863777943879307200148467089407600568058641454515478968123907632011037303314907400772000353340160113951921123175788112265805717214167788237213071200223768141152059758193835113426657323403972426473602535763970736946907319978499538380953124020308257633970689900636689036264417884748695902363669002682335888435659806691277986717004912500232713068431561833552324641525876298538261036507395631156773353457214791379884810614512746429362699221713602736731439855528338047750012124812373543727846327183450009957262447248759657669577525629139930604852231047804978963002494675443694324394234521927914097528890256904770261684060795580055325241182234696949328529754218214439174031817909098383210072222293083521693001454952548389449427498380549439821755190911056299624996876576574903635349707680935786618715383501605689835701852538578406796704935630199347020779941834046390928028676120795056772861113603069984562882180835738630456202287929537875467848)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422939670229701207988945623817253034181050245839385640319757990417,297424236713100378507426322,3733773453414660228882807437845,128258232478519064207173753679821393333320135883286,696982703330789031069384982272806398999063,310725224795960330580277785,298640247019289199914564122,3464721778521565104428656383034895886673589149582957238865336084249128,93912720993790860323393437710323700894015987956267,28383324408001122776238714386279302243923308438266928781933647519446350385,232516193550353427515788952490699840849498359425781143547998022727759128312370,769322778486994542032769849255073490459205797252872765,37930991825221014010431,252571818598902085585108033260087589441,208709403989753970337069328663927765571,279812878904908067903166835543838964294,77103905656923706592079835640368347721,310731422901973498258274890,4576211425201863245,270824178864266266725857871,3783299521305050683868794796624,93912720993790860323393448591098871429018664188497,93911739761016083249263579582004133545327378184786,93911739761016083249263579582004133514541052607059,93911739761016083249263579583037223282044267280980,93911739761016083249263579582004133554123471206997,769333010648912470810256169086098648213345090867444310,93911739761016083249263579582004133468357269273175,769331549147275139907337965401265931930316638841879128,93911739761016083249263579582004133468345457195609,36749337333016076434016,36749391376205698677345,33797732176031713475170,31879811257309774592611,34093060229597429742180,31436548934596890376805,284125610047548080298375782,280504588657459513487669863,379611415068972046080719464,2416692306967874087298039134825,769322778486989097514412286892777790779788372014152298,93912854885394941284192937573463135260849611618923,30831778362528642248748757804825196,20203538195173783657722684865165933,19148862833158561516751495092779630,5352066153488778571523018939080659842093113025258004635773375364119153,51628794660140070065092827692615344056554769352068977670109810,42076510451813798413297719463478264153340070676476870489531376184282888821,664311607286418147382338440656557207501430,15603905024177148306162683666452298721802024501123387568326886901581921399389493541495,696981374102783355931824569079836967975544,680641837260637130753822843051913214605945,291380788206617160766241403,769328991251632067784753648098218868287616207552133788,93911471983273040771802724992193986069920342489757,93911471983273040771802724992193986069920342489758,10304662521891426229021343541246626,1904750941246601896407437973666509538605109121724351819767706357558788800484358946,2545505771784517391316017494860,4326823742584786023537666192282773117016521556,2545505771784517391316017494869,28383000809649666358399036945421504997453346726298314149449248141609679723,422939670229683239190396437670443037449311286318330206154474306412,127827371935011448926501276339489374469765287097518661807718757999219023472197748183055239,10304662544862787635142154567596937,6302292201365280768019369939758878192963053654680250661788,128285918037106216363040850162427182005,93911471983273041258610266040776925371251952335840,2545510607487795849832716319713,85080734083962072670065058521260014567,422939670229701208354410372255019147536633727880695615114211638271]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 478509588542273373504717165028174241178262282196692113605951140966219959406266752253430793786528450924993217836723425389393075925289459562129059705883050083676602288522759102246830032616130283634117336937554361700066069264844572212015714025836170294725779956386529181495278663572521427847600294439485741133454211567650067871167926380898121318792492587898596384304848100385271745164233659918102607196306120045735226783062254307911575293001616210606143703541105465884755310877155688517500005977274576190572011556034777134990925124098125476858384748711406888592180663040449023653913566890460294378872253511563896334043528679494726603867041628748460330328567933905413382071216931541760497395764510009885564869343638338718812242209312589054894899970029733672079173998851205453065478410452592682106858001698512215917283663259672787719079047292656883573997144652144094666027644886606810718769150556802823331295117808810348810651838829054261219056673053909456297062376039867706471899947168377025948163675561941255188916401193778949847982687438283812196748737096247022850872001299486603361493848043537988955976338881617883397368234834873639099695068376528413364095084777141311756130484439388911233261257771048596035183243313877284671690260661386858717676580271479719628035781442631957398754858840964104146812300036365056090533008099563273655780972078216320933457694976323751699924605172050850994624172349840370312030205348525867158570803237862769570816542529834014047146224965008524204169268249276204623549014845060918251890782164121559146004119363518452339900508165138720537855645704051081229484967789829011065799780166022294156169695808585317402829179727911759110543503624988687760774219844759628140820108966096293742950070952253647645707855715324647577819638072147131152903273486481590206996035313962153625063360741866299764600853768629083009469029756462706129194330418663270382161129275597707002560027035650752495637171077736666819029226677656008958839580462638734576710594790875963487365129532127091275779183685132240335007545741310144825548555990787346469452235129951141788811790250938891366498260799847532289267774009355503032713929166361554562562643253990996503349794133374977240159297401056454628931748451175076746615354629506773880148092629240965066888786334453168469746104683372038052201780536093164099561118873651879983485401887211562232211308481473698304132671419756165169791121333469407331226625227693158259086610981767809051659006767889015154172504167824985889336064805710789408226275771599840295867631380877634784024565898174642599157753951980830151373798956272133353294463631801635024209014358874981009569096621873443672196697240213172244642894392992121347011383207712458142531294078296590136665504109972703556718929719651062746359138371551249224716002115439773116935635065928503456059454415021081761548064313870491111486615312716993046153304529712099286463981199227477463303566353406609616373970351410504142476858527176790516509023686012377176480158349469616276370483999965851896445584427046416633993105268953952279222024830180245654913351072337228707031805486731022127620422606132704072428788562469783786066406551196296797692054225281835466289940981521)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11463802732333134859835572460285908511192923185,6302310171624796373608329949132208861680598728203226987572,3783299521305122719464814525494,84415795418963151149918903067333934135,3464721778521565104428656383034899209743578611872639498382986785111096,422939670229683239190396366877086369937606391954182665209163463738,64474454428924465145944010310200114236,310731275328139652614470717,85080896363045946349223546603904482366,104510035373382395821664052612957919237990045498438,769322778486972762631085268613419410809711831467834443,769328991251632067786295269700138492621357658303773782,11463802732333134988597053614818303373267844186,3464734948785717914872990927997587054461010267152509961870354572524640,769322779379057020404532652546018248564104225579744354,299846663649194882280242276,168832077833656003422496531734076341351,252573928385564775880719306025218260092,34535655960184314313860,51629113476082522729278226628609911750824603946964413313727651,1383072381613052507856309792709126150503653,6302382013565726921910640578589974061676426856776846687683,30107896884560523607492,6302292206846848708106594687321771742886636798917605998024,51629113476088734646558218222589401248736846113151390819433976,280504588423245939216596474,7009782976277048527751048935119794239651682447657963293108982050755669164523536772906863288701823297258962431]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 27984355457320013452407748749135909983312165191946816441643166061537700142368125233737045629957646912375602970473823562569508839617077107602770475202581823417622161994305838334551463455552841547089147000592422595156356591540711227163663500010625602720440079025671163609694014977264478205580117873661556694621599494439353606600165855707125734177720191075106135931502337794823629812492439461076818787465684519304219484018266361347767159820133341570449466160871233694627028969987452357371368276308145029525705410609948712661969968559503451296423198509629476772896885387186196247123212263057233151172636865819021722592666588410192269844675077407316413880524301411740135985840600653882981698350897649458483881038800247870670715482800868318975910467893939467377147727020363663622645346229195274118201562593655580547171371915314011413001644068546596977834301098221337134067332668797133572063724307812902695871803947276228045917429058957440965167384623565392013232228109923924052808599716662227646011884479617340580190483883022014905304388815426922602630696169350334798642878793264435396194318227665547914332761560714270673174015570267784979669655433495633673450706803942633784961931692418507101258327273674745352203977190206269000865935202149237629829513849321054746100650400621115517035577228654814774002315224187633074377385765395437660684128297696824572409485788611407787586937332386009959087347575012390046502781015740177782924857954191595913540195990172616999062516417257927846591338928933358068296764079652845082557649749885178905243541168737959144699776664768424951711090013396969300998079377294165613660967159541896159539550874153710326791139981222854273902748564672027290562735326389704401858511745945308377730800419144350129612084335805171884225064004087682372825133767643378521365367339591557520737038897511576169203638050109102012722516641558865520798104916409039730701250792710080959829427425755085652185426746330664032695115149297565258001292610073762630454721100860254137616066154466137917371749898972563498546201200920280436421312337845391910499161145108193240373146001265735793951260102718729799373345204824361902870050703742714266208486257809409805716931763239185942409939800981161597557257926784304588139995304519777633735369133937732481462093370203614466458861474775096171489390986857109588071194225264723052631915813238380429973218382090119557878130517925156007317387045202237801860245726397447861468347174991260635364399276662607734276535223727660189316728536755749892734343792799891177202664573314739275258920094667310558710350984114017868326819725729041234162231652705863611230192542584457345093664379499674244599735052185793192245822880665617383247356820296217435967215526531448293995338116072630731131332307360611268506715820584105404418165152068864642018974427463905775462550271012668467431228430712082980826892089792357214977063236047594812298336487185964990597531041992)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2831169078525817446656023150972787147226262339340027363024829295594693310719376916,11463835420045908599763620554443863948772654615,2416724952392762755712671170080,6302361055266693825029940252392880843749260616238116781606,304684728399037254392528423,51628966332565355930435536127576000387813913902660182576086572,93911695159511727914738837841152359874143851265582,6302361055265489459556668103097356860596544519861633170994,93911471983273042313364900953786549171102030642739,1399405270611398341156145343755741841473077,93911472092170046436090271372809324334401764081206,51628941815631685689323714979193757951308654505200502420684352,423142632894703492829920833,2386991415660280067108142202436,23041778044314926414897535674629701,93911471983273042313325275991606636499110026690189,93911472092170046436090271372809324334401764081295,422939670229683239190396366885062549337445795720536325187665739408,340167645351163146951177858778779321153830651436478234247675093842998479077012,310731275958672187750235797,93912230448195830842840309810472839637609871720087,769322779156109461438793286869344894517034375039303320,769334107265756849396845252509675718267936976873864876,6302358062110136205864832841222789502653067271436351717063,271416092150769481685256403894003935515181271482396502076620522577566794366768,1399389981974259622817994569924818898796337,310731275328078079962398515,3773396000990839692658784976692,51628917244813909128104607161149813923971215700975910798376760,284080851911100940559709480384809984895483498216854893376957801361349659475769,696981374102783342633197795423546388791102,253228319048638126180440218127293562691,422944693210774458477207356730480979643113979674355835241831743303,6302352075799429682152926266912831709119352621162590256968,93912230426417759035381694492308671508057553518409,6302376029082611188488108787957320078972219839697745756001,769328625876222735060565659342091358621156911325593485,6302376029447986597820834517508241286708496591271624687514,6302376026889644939858701135568726439660791179378076663750,769328625876222735060565659344509801042585288137129944,2416692307115448039883957452762,6302340103178016672840073436556901527534325221249688518626,232516193536871808677607211658869495352159436349898004106466282514429021831167]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 421806806125154154017693112586650061620685067072386215192255320788597909383842172683262271301666592355569822524212181378576260168622023176612633647103099946664282233374521942185147463503878960149742688006463853387512708804956461599970176288513084403655746210395867861592365003206093978990181355336988269435125552354022896831694088907118938704353751020660943666796301351805022065649743052449856100360188578853677886544834273276553975187320535282578553697115894420825293395928650019370078632583339339283272922554079710067954066542365690704399099176001548642365345568281382008361452699125627091736718355600635783801619225307984811908941338544392879640443785119888372952550271968442954902133541807385552260341782272549431267747235870077813686387461565067775693048852464597198018870474762470450356083117052126539957631635767955388163729804084450604366141540331052607165421114341400551718274579057455675587276206770895844819843578438289311721057691765013958773989232205596907691037402904776717888728890553027772140159177935538814598575153989286309934995829939497875130481116126173447253097002967927610815861546580206739011902542652451094611158720159586292828122195525738885400757992197858075730849817533408968346838610220650123377624412585846536185442869792867494217677430386094074001214863704970203771616398354544836468627674505921047910978568751220037529873867227281311456329040146951558418466030104543391708418955702550564835908595701868244963680615715189013534203278231564089384853913455439909825986037277331700549513370619854357573847747942149972044943380369707599157587284993054129560117347224871322354444361293725596103318815331479005070041255066511275671101792250463382297361274949886125086841211697079969381336334876264490918200410852140716473612589230936010037881085670123590098077138096481701148878873055144945196522723984824438920140475168700299243969165608355233707835537171116876737512854857485643546497981709885081413958164975557157082497871811116371628314618246854448292269620152509358350828029135200446912032890361548160473948946976444986761751040038058308583924764401190269038682096661216012828000166691437658788850881375262615039306495433703632021455742686175655020295175191198078447872500778995183697927512890607739552339136060107987345066877490476425292105725808911210735946193255535751781060700583578393344243874759890253827763228335250161397688695547051291374268195028717510056101662926948478648170380194400253681925787451113114953904456115264825744042281630021399534844349385082895160916458540858864347577379412738806295053074122746402896520684003221542402770772718400622488479097318656301114800091873805276234404594870984643889982376189997093272190289281163579723621080321509729104045168891588542101457247180597813316292717728379661357194471835503136701509796395904074843900771090028892751062451685242452139374733976047119695381456912795161964056927494425444351719607261861944882930394034463983280201754170446303852430518346576545402162119637)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28558900526093807769041019041923115,466979008825040026675839761629004207055412113252696118,769330087377860068622183382191507776992033691365949656,85080734143383199721572292067683254489,1399406601137706025193267947708206835974388,93912185775906095588200347896566697633200812769707,6302292209038922758146013766743772361761423789195278303660,51628966332565355930435530145806590788888788833972998389023231]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 925610795703984656919010784788826893077447190117168305391024607798432391425204876958459596155609740331915183851137586875541134581472675615170181083440198586650184320718177447935413841040581562182995795236809974041556581563912105639953991608212699368643873017488510634502595416512152363572866108458884824466382722350957637126001438919061007248226252732627454145838602428935296974395777144834787362450663878069079740608586489360682845765836325261320483742684068832068777228234338125413360128714549113704537016865728289098754725774215336519393506135749346120599677932395313950691788460344051129844348876509631800676023054844257061409321749199998436561235062208404873419105146701328181604699501179398187481795607877522813537714666484972363550507406575462237608788709778072596346307860605303377535406283331147452358701284680780855287554846545597287641143272914011009035944193533417624599334318278861084641990430091816206362736560111733583782867953561792138712589714957738980986253164176765823663638236946367497367304107334955752053579208715686351026070114369502906025578861732480075680909124819394168650139863712183365547312800906940925128808537583517885798853907111934135822729824507455536206120758008535633591761936013519656668904733672128495829337665773140132865019372461151044772508691748226644780007927286597839630206821131761893113496298395311237104426265222236438732627152249295506550732986253341490110847821041654794717646196110382037929783424775329915900938548350564457380736734544872769115951266150915598493141883008006172976554915746434257604969898310526373706998927817020489221102467598092265381761620463086453366846323710564741157222732913955617576087799788006632365391520589549047736478241442091218354273085347090630880900405203478396325693746248796965356506461191318074773506680261685507574574416243736923217069970420808814010661312230677463104918856017593929686472381243945503959210316213829943685845592904386104369786828600583852635918021402268039295782307604582113890478733678446790985098510831367856239921178053139740941999328142943624356889827321169302216365910986000182413901614790519692560506753816322069789282498482211942668874241950373014427825239781776680411991714404072641262435594857542316011968726709088831498790438119864403653340953060381503425150399836844942159442510788865404913777646351121323844093699851255283092487558755814817564127365464945003779947191187756443766453212384659943273417600383920558350587362546542714122241488419621402372862356234509785901731642428229767165498985003760166907110778513197970676287360137403710426875360317300429682310845232130705832474424041147899626278373689359420102595280053283679457922499321015138942922891375926593803576850034136559964252387347505939430743506980891989469462863450937395054953108359887069346923880451597317189464726880641484320280221)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [345595399318425169378481566171041480564809896543222253773205536732736440123937,170825270790203095363177177017071845970,280499275220463577755435610,1399389981974259646996510962261398965076572,23042055352555132662802367977931357,5284768308103455886810965009452431315712677732177580708709884205253222,11463802745626226322073027591979041669659378284,256942080996104957257310030767917456253791954421457166901755804802390312764015,4868362669401098509501331524862582,769322779379057017081219066164332491941908500912423594,93911472092170046354960632958202642638612758938283,11463851756923402021319569021288718272831308460,2270613857345540795815612733941257085961006,422944491803963747312301727029328148407640438889568570810274562883,10385831768342660890769587916555079,93912810196771654445895903746142851529657137382292,51628500406019120009060845612937416229488641385857500592096151,4169488442508103744443887403928,93912810349238758671727222984196322263460421976985,167497819305048084817698669675062674336,1350391977565127659807159071888437884634019,217629670598575470194377636,160186253972428196825429833474640069543,310722420152270787837707176,33059411727627567547306,304674987437328797353296812,1383075040069301583723631942694558108369844,84416120086082918526285916394553656248,2436528365948307702699026629561,6302343096334217382069383353928289800752841969290454025159,670544265495728435113772520232539247614090418584339407,127827554238104788658374936218284732575319799669382434421084230357327712097836812089476082,3464761276858071006008657138009607530801350064531459031584245573010422,8578349727120477218039506796769383483694557462911589224174078667568873092204122515597223315260415]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1129477754383137923337133983940146785930200642308299390438051103498804453796433693505380684046629599457331691672672218033223865816339384208271309268552165040054747708875429048405735059407544674861521897428567156149830547874775981245063250734554871586937116113341665457048679347425510387855349104820810459555014229846173697353325994293413036071600244700261919751650235734853166612641210099515165998451119731644829520200654949799346976976049042891418021861067646927981826960686623481553399323359159219030466754685131428142437549909474800772869004097765159609186178694710867219235663388843734420063651913252561706970039300934321459107068722278614788584922284365951818760846897437636096682063026347958235166965042093414807094633561230354795242722932519127685415581601955652742001110597534073235872859342207673291785122136107163560127672010082445851262392877390443719304581143948959492547144787844432453223353779419286982969340897868916448439286003532814636009055087391313762887844898344622200946581713156596784228469204520109544031809672344880450824236858891110330925122523153918926354190970630514905992312338029489353733938554797113317457620954306087427490161714427143005693696189015493858279179884581930630082537147529141308547203431698979360332117473705600063951269415451767081234883402214270362037331079253102612589377593925594935810232921324471685146587941383773165685398937683767844618433696572935473794457813092459283466397709260875929526685221722509571278391910796000408858494010317655786833076781087385974558721538922885783252464487788316636297833757627740495510994938114143069218664746884921474123833287109244474708113411786011279654680402879378153091322383051099888022324176049216502367423852284791497098433040453477026777617940530405573609885035165312669009969330313448429332777768455790737959560031367026726960469494015112866133659720015417696007135582939017998209717700570605100410741748536295212049808122770662730044901885736444122209234172538522340626264164044124493116469554375685998063900299639066294688478604127840795378441521369427469452924021880021022622351632683491140367401334713723849249632873310957078984461861936986526980465773070301556334637447356823192522375255294294097876380047696858138638693598726900669733531284195234229435288542374827508171798871411546221204901665141551476272996417867219424518477724563352630887302111220421250030765208645024393287165436491970422652343663520452254992372283112040764539206274094653796689641752525306623502830652774403737563826539901274755763231231380787023740402273290223052519205403854158917809891821599141694552187705445345067394336948056291991069047136210668001327638484969152924142739976814993883008674110996257798684090623821443260472477102175198449782684756635320261981936707757342029977476921417606017177164892511699645832066195526579014370110138333521621205633716209507923050872445390967555325630346351008225965807562149369601843124760238279208)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [299838398499043535280292914,2060180081139954184440602870836,11463895309742324356319625452265101786940589411,93911472092170046030422249287638243645247131895140,11463802745626226361689530390171400037765629290,6302343096334261983559780496482479492141173227760125625827,38633489346175116009102426228117484826148105855297681950809241876630297285717613680509264209956870567943849428479]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 88911504534861706108264520930519835325770559621445140697588317478663013786459628485186026444833905530302781531276101395948483352591389706741915254032501454586387333300945267573161433900019921025069105197931622161417679135257303460524296033649065718049186186455246207955914866615874469146222395407384292224280538796634435296772784576013240062441276079840796401843892055907382043234281429600191387938984171757187883622459927412537388177366887194874380777572644307346587893683655924768680160265932022962551855508225907967551874834128973242356379011950275555211002403243905457538694040315832981501502328497521572754527826068594210937226811705707431713058559577997507553584958862812915165528772568486640301972723117445609705898461060277851487071543333811838614410540345909984288015454450167376115974766288903563324513376581170856697832673557821020151104020521003574658581592554199586128968089960663624850629629595374587777430493651385836542759626826607024425751075397859891571486123675228686189444202843352030003130151818972010165164417363230401122440200739741927784760544824103227803353244623731482879908004534652484264763085021269440759332826005565012977570055994496411761333780851900682146859593519251708563888537230601166836104541351229110732980660116814854241713138332381543932884350914819925092569378809546317683726486059861072955780181894410897155987863510388016501896402966637603333691662553134305785915872341272993795925676474028740198254534462323531920244665546482070963904833655745119289275210413585663845823634262299878735283131096123309956449072428941607453148802047730972742083563207883151277993315012107444874324808757796872200702687679596035402803735937274702785127825756385252128202168158791163594469980586270170151652415719077231384915838379898254034112649336747097377702383169461583743450313343970749892802557918583036981639702472355833329819512013724756060906733615524036893400579060090525154885471871554634643913903410000658945776447085417812735972110973166097530654542363624791121194028405718726791297436231011413942179284889511790604205241769018450725059501756411521284342229149268026389634126090405902158717822636277812008359452932306435463287142330189838232238265198554035278405050107395025626324133868183486139951908659301391046325435646832329466154369174032765264812212050232943098008420432369142144397735398468384058339230552379276042440153994176372279069390060109164302703222131775297707718591444848767396322467548423122743488326607922410400846842075314642380572347072013931047763298351131970484256783024555432123334961446914517409957256360958356214179042894468998521585671671221239832876846120775993614948612723549639667191102259728427155119903369585614016707813977749291235299796698593997873217806076074372486726272395238993800164083220541463740053720532)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1399389981974259619190626094562684988835363,11463895309740782794152126930843230545563502580,93912720993790860323393437710323700913823303747573,6302343085006419983207882976040868905810642817241750358010,310729504440708580255614971,85080896432399604540303491314758764543]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 473332501599757881488299479326671215980160950675819428581623330156270768781184220086280863673172689663489104340827512441516359485455681604731349467842664623748758061746334520834663831095862576620729158596041414101440539928910505186648208005992441091590166829732350165398136584218870696208569119188133450560435777809834297702546768762860685069484632051519022866512274745071318547708732782659456996622212792328673195287337652225461621080609436788462750763688260321390194336657516156119257036453967026361186575861082424137253632813215242675102794465946226893735358944337810790206618009807972417448245591372284530298906062374803220990664339990022088495946985971100187700511138940771585186339495293983170914645266185844957553186988837337404115995065909826545606727069368163293610677452887094931066595122923044545005821004244193986306986943429103981808313178574602618125199202076600669559221459423165921090635424561548325103905750176093428908372875800855862748357999426503521423101277802262987684343526670812183740207699817421208002468255789088290790397979718908788201471062066210844364017679006839424377184758841523918493805432493095623531703027847814876239447175005326446125472802759494521748750715435611943963774840042012519707631358745798560871842092723584425184097708839311809803115116127462373563598798520587494394334693647806860287102023805613960772005413019945405856879033488976966473182636170996939176962921312976989144197453509544684755950849057215122746982605866433319152263112859843846614177251766389833325673820258028928834316659777382852653400767134503638145703971938840478128932722191389582983932153077282329535766174602891463323700573436570014651392065260322587363019625955789955842278108954803716941585403957909272008580881309409296764993820853715990807534574028270592602680398047208101641600915674033824140176580966228287731603874119466369817281071243507368743726135598361984549992012858760772551736160924797121324760743850771626793453369197400775506334806416836714122594076462471341872121349357947658089022994887885602193640868675329483393275748885387743694574047551544530748536056677171572597333965967703065850252138105554322834065962902269972012267797146005378223909226298274740767210154693599218137836415848426283366585394561233103061172596313114441683392809397558911676326789297718236329730739963059058890212668486362841174881290446673636060201375385487288444960609903098886065776851908087066069003772708527911837366823023018052134619747659281342241356312805248206440906384071313006724068152148096126636003450543748802399758943868114888422663895644235119775379598330999646064359818332073391537040067760213600974815547345644474008903872554469425989957610796811384818129624825261130380477625530999659942432525421316303027351888078416651188705139002412136988233535448651241769283447588555253634)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [170826000956948826823312439118118144047,170826325475502485250039222274138720309,1399389981974259644580577856517380912072761,11463851753598466050173743385350197475012134971,170823972408967238670730753037330696261,170823972408967238670730753037330696262,3109858921414632362676747094093,170823972408967238670730755236353951826,6302292201365414686838730555100393810787344800600387143826,310727585979195169676216521,11463955199437360879291472748483548295313639633,310722420656673946104121554,51629064376362107955760973636823144223878530586652638482942347,1399389981974259625235846209224462099433869,1399389981974259619190626671223570421139854,11463840864562075513325034761060066748809234831,6302376021042255706221154900937884483148423328440752982416,9367382068550799675032231385683763772967629212181251901845,1399405270611329004420702597479365837736342,1399389981974338879994728505044315068320151,170823972408967238670730755236353952152,11463802732333134800409608966783664597813283227,11463802732333134800409611181347740761271716252,11463802732333134800409611181347815537726081437,11463802732333134800409608967468211742247405982,1143479256414892538456082932822724922206222378503653791,7700026920088712597138349820144215282929278930901065976225,939944692393641674455364968279323154654452994494024098,939944692393641674455364968261181445796604725789903267,170823972408967242212577732157230434726,175075022307414342630800857979541968094202872109779531227940320767891355937658474857056684,11463802732333134929160214659654538416106686910,51628524925947774130896970899026018880087488407124584276052440,3464721778521736818767983489968499000506643792661039260792498022173183]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 11955916371493672343782330721638963342298991052205220297345975318563397596035001467129698101504160832648508261785293311516009156247906547747363989178384737236049390205890708016628578087268248210514599927112211899665545923146883271575651018854305975443050703532108734523563600193800329759539536727552693789259423858819310306027177571742744287940555666640827824927186087696061483057281427390426163347576527206269832275841765931833174754516703851792273059594047293373159581096923720660551535590706472337251791474507419672415692675317461587598790093373873588372099645754701381620719818992304022555489283035421561489005071048221424627928136052653846226577074043162633589663649799814255521131842267262498114149264227221860877648589952276100025377677233908438440193964267861044172953817156736450594001284720789777197628365048997019709903234017371783660162586681995673816158561762907178863762930738604835867237065805180594578351703490963373642349209542177589093381550925417556512643754684315545201124823301908922593209047473480944124940430188078146550258680771097255065422610278166243217795538461194655532742937905873163721610796018217713627300016630261821926195134997247399353022468769003621800526339691423855728423656424304217093571761512318790741037952073245407761993095946839136010942629202611840450918233556305499130606302524687487655595676729526060377816983120867409491423323637816929006879429626358580890431371302771682377007244104735070318029728959600678256463936284395668627466675061268086581630328598689143710079437533025208414998099825898995048282990245593644277200960149348721696340079433826217164964504274198967016273751899900645203905868665592287821230180170823084716829600110576548170617923696997371481283257929438534071063860070554938894967703448144606923813382750704152944812317106639752108907729862960084810298724840204236186893746103265899218604837570936442182860766945086747692488991612942435018523906986407619363039933785121343967406445992719114876377846566057022683915014360417159945472045344922844442799904679732299881957969929573444568282943359666939686447568765500285295263211001869607044888934505566871920441228027425542439818410019205183890285207182373968538051729754294271805018054268763506284056834302748407628300295099931103860269262244213513998214313831420260906077530440632781439761363851068715820639595937138391415667876855593935632168998412113516787072778413000442086355584623577034325136743760759862114293645728456543569433692398151419738138833010092657355318927147939593341415376143587601702125479551465039878242386717019541284448440174030075058261512302866698403594261168761276306552946761381887438426403504534469448757781027513209971935767774712453624314179021098246441706402011578315015079197963095356473347553252162101533753952045959048694029017988248011021016057631647559545799235437010292595749760390340920061656597062222134270142119239588459770696164604483484833706776574557327225962178910449942588286717888570379287160202558693319077905039068791476279841294768226772916743345226741590312141972989691636456431701959580874619322466572760847346558449652265405468160761837)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20852535694454008626798184135019123]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 116 s29 18944 (Replay.Compact.unpack 116 18944 12490666990753224750795126009970446515145765504808157805257466287097016695863731198148968886892450123863428927698720250576804108791279265227722595696044466410421058638192335881876804482280019939540206160511080116872235641394895223224802962585904828358821663364182925176793330363813664177993677698631531607869089649616412975123235055248333451031570368750248823468558645770403835982031919986047051730753658762808566171051902614681523284074903749691204983656447706249433589523484069564463776882258701227237621255635480871011615457921759422100528020815196707736641128420429465720631376534073092237997269109692660962168163196399297239198789112500865817779720)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526859073247240172275202056091759629787879600002205390733312 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19059
  rw [show get s30 19059 = 231584178501592337526859073247240172275202056091759629787879600002205390733312 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526859073247240172275202056091759629787879600002205390733312 : Nat).testBit i → i=52 ∨ i=112 ∨ i=152 ∨ i=156 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526859073247240172275202056091759629787879600002205390733312 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526859073247240172275202056091759629787879600002205390733312 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526859073247240172275202056091759629787879600002205390733312 : Nat).testBit i.val → i.val=52 ∨ i.val=112 ∨ i.val=152 ∨ i.val=156 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
