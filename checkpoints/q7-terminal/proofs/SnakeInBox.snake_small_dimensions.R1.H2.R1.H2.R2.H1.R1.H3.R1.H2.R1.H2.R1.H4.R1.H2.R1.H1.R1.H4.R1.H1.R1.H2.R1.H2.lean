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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 79724190736521) (leaf 114908697059465)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190509573) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822230220957683957892) (.fork (leaf 1237015) (leaf 84023517546404981246148614)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (.fork (leaf 1253401) (leaf 88520954929301)) (.fork (leaf 84122774184073) (leaf 119307817394327))) (.fork (.fork (leaf 119307280490633) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651)))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 18143888236557)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 1302559)))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)) (.fork (leaf 122606218076311) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 87046201075363972919787536)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 25841275035683) (leaf 56628003282983)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 96218610196643) (leaf 100616656707747)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127004935774371) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727649128487)) (.fork (leaf 57728185999397) (leaf 57728186064937))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 92919941079177))))) (.fork (.fork (.fork (.fork (leaf 97318121824393) (leaf 128104447385737)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58826892337187))) (.fork (.fork (leaf 58827831877675) (leaf 90068884478223274941366282)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 33538393350181)))) (.fork (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130304007577765) (leaf 130304812884133))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 97318524510375)) (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 96218744414351)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 26941055115281)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (leaf 106114751766697))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (.fork (leaf 1466419) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))))) (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 94298575369917379513745432) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 34638576115755) (leaf 34638576115739))))) (.fork (.fork (.fork (.fork (leaf 34638576050203) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 105015911211163) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 139101174472891))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 106115557138605) (leaf 139101174472885)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 9298010295745849426076)) (.fork (leaf 1564735) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 106115691405495))))) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 1581121) (leaf 106115691421857)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197728441)) (.fork (leaf 106115557105825) (leaf 141300197728433))) (.fork (.fork (leaf 141300197728417) (leaf 7121298999747529801888)) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 7181279307))))) (.fork (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 44535388921925) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 130305886871749)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 53331750363153)) (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298454544))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 8265082710607389065360))) (.fork (.fork (leaf 8855446076609906966672) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 66526963769417))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 119311307448473) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 1794139)) (.fork (leaf 52232909905995) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 138003407790235)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976408625308))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 53332690051161) (.fork (leaf 53332690018337) (leaf 106390194929471084095537184)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100056611) (leaf 106993846205060452603936802)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930162520133) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 125909316706469))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 61029808365639)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66527500754985) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))) (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 61030211084363)) (.fork (leaf 61030076604459) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))) (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 141303419363565)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 136905641320677)) (.fork (leaf 136905641320629) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260759))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956185273) (leaf 9187586568371679461560)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 2089087) (leaf 70927023726687)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 9408965512754617893054) (leaf 2105473)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70926889590881))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002305)) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 9482770506747171700960))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3293443) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3358995)))) (.fork (.fork (.fork (leaf 3326231) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3244321)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522851) (leaf 3309863)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3244331) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3178809) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))))) (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3490125))) (.fork (.fork (leaf 3178833) (leaf 3244369)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3359067)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297)))) (.fork (.fork (.fork (leaf 3195235) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3359079) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3424627) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327)))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10469212167))))) (.fork (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511)))) (.fork (.fork (.fork (leaf 12080701492) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450)))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 86871082516496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (.fork (leaf 86871887822876) (leaf 92369446043676)) (.fork (leaf 94568469331996) (leaf 95667980976156))) (.fork (.fork (leaf 98966515908636) (leaf 102265050841116)) (.fork (leaf 10469629980) (leaf 13892812828)))) (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (leaf 131951865233436))) (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (.fork (leaf 92369580261406) (leaf 94568603549726)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))))) (.fork (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967589650476)) (.fork (leaf 102266124582956) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 102266258800686))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 13893009460))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12482895930)))) (.fork (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 14227767375)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.upC 19 0 [23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 0 [30, 24, 20] (by decide)),(m.upC 28 0 [30, 24, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [63, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 15 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 16 5 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 48 1 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,327691245096974,362875617185807,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,332092513292312,340888606314521,464033908625434,340889143185435,464034445496348,367281180872733,376077273894942,376077810765855,19596021792,23354118177,27649085474,55572729892,57720213541,62015180838,53959954471,57720410152,62015377449,62015639594,57718050859,62013018156,230917039886382,230919187501103,230921334984752,459649822396465,477242008440882,442056560644148,477244156055605,512428528144438,512430675628087,477242006474808,512426378563641,28725121082,28725579835,398961164933269543421546557,55572860990,58794086463,63089053760,55033827393,58794152002,63089119299,63089512516,63086891077,34536232497912903700551,178141555494984,169343313154121,239718501879882,459650896138315,459650894303308,521223547293773,521223545458766,21745864784,25503961170,29798928468,21206896726,56109797464,59867893850,64162861148,55570829406,208931102888031,490440443531360,477245765029985,490439904563298,208931639627875,490441517404260,486042931925093,490440980271206,490440978436199,552013629591656,427975384820241810414702697,34536448719079703908458,244119770468459,244119233466476,244119231500397,525629111111790,543221297156207,512434432610416,525628572143729,244120844341362,244120305373299,521231599505524,525629646016629,552017925083254,31947657335,33021399160,31410196601,31409672314,31408623739,33021464700,31947067517,31946543230,31945494655,33020809344,33020285057,33019236482,26577834115,26576785540,22281818245,66311590023,67385331848,65774129289,65773605002,65772556427,67385397388,66311000205,66310475918,66309427343,67384742032,67384217745,67383169170,60941766803,60940718228,56645750933,302267762492004626020765846,274910391472279,266113224183960,266113223659673,274909317206170,274909316681883,257312835670172,547622564827293,547622563254430,556418656276639,538822176313504,538822175264929,538817880297634,279308438048931,266113761120420,266113760596133,279307900129446,547623100190887,560817239724200,543220758712489,543216463745194,279309511921835,274910928015532,274910927491245,274910926442670,279308974002351,279308972953776,270508584964273,270504289996978,560818852565171,556420267086004,560818315169973,560818314645686,560818313597111,552017925607608,552013630640313,30507002302834934255472677865918652,379611858025047785011482814,3723878398533908715133967536320,290175846595386509626740930,33946116849130403926213,295012731564574974149791943,218841106616742743149580490,27451673835331179581645,295005647204103767823323344,311907879299243541086212306,23909610725211147210963,2416152789,4026765527,6174249176,10469216473,36780085467,38390698205,40538181855,44833149153,3490025699,7248122085,11543089383,37853958377,38390829291,41612054765,45907022063,129756063437040,129756062912753,402469848453362,411265941475571,398071264547060,398071264022773,411266478346486,402469311058167,402469310533880,411265404080377,411265403556090,31289353326164871090427,394124871286943072905269500,33945864629959086248189,191337842970878,200133935993087,186939257491712,472847183614209,481643276636418,468448598135043,472846644646148,481642737668357,226526510551302,235322603573511,222127925072136,235322064605449,508035851194634,516831944216843,503637265715468,110874169615,26714110299565811962129,257527913381994995692802323,2079965361398734984301899256085,276870726549865660946780439,111947911448,110876397849,114094936346,461828554846805744978694428,461828554846755158853521694,473913975381508598435877151,2297839181240535331792960917792,23041778044314926414897535674814754,158197117715687752731464747466059223333,295012731600610359648588071,2060145022143449308805405741352,116241895721,1911609144309572047241520648490,1911609144309427916660282003755,1911606725867492890238977347885,301056917940763964056211759,2416744296976998214624686018865,291385511383846930658562355,278084965896596592349352245,3268312835528038054057002471735,85080896402689045516132031130746425662,102286266688,113023684929,102284235074,233350577473036604347912516,297423793991242605182685510,28042366043830084112712,229723062631056051436032329,478750269027835068952154447,102285480273,3819501137640591699,308304126367774272855937369,2525627403204806843238224007514,113022505307,27747218134252147839325,3783299521305122794240196153694,1938474340153056681989179226570437772317027,67797605706495997883648211980384342375,3119739471842978618173023195498,2139382857244862184151906390379,102283776364,680645826161727554313344698854611398824302,233348806621753069284561264,28485214002356463538546,2416744297419774144189433155955,83086648552810605844948581005076337013,233350725533615477018628471,696981374102704108421036125896660724355449,27009186215327559356794,302266581756288517379789179,3723877189608053071708579172733,102823268734,461828407236833154376339840,2070078766931388276847719747969,3763492480381354750471275680132,10304702164991478401066422056653189,111948763526,301056475002715806500065673,10304702166201142054406405964435853,37192671763905632932239,111950074256,3525797111177821447951515521427,4169529558678970041954773569943,114095002008,37339687195366940021146,284125610047548079492993436,3723878399419406515654096589213,1881880445346907620353327534494,302259054529800367040696737,297430878405763610013012386,2436495720376259463441191571875,2466273982050450724810612576676,36749283289814641971623,302259202175839138057359785,308303240906033336071000490,37634654943360616010156,1822452069906183584195434549677,114094805422,295011697718145550341771696,3733781915305984538622387294641,691534197451538212190534726467527252087220,36602664210315653419446,24339961175909654795021939850645944,23204007592449161808782309384982970,30506001937269466253650626960069052,23041728504950476403144989771960766,85080896432399607344424866670119424448,3109780340941191454815375233473,2357267558304590876233798455746,308312391481982579375968707,70456386216624323759461067773664432583,2050262054748691116086126285259,115170382284,2436495720376259463445487063501,297423351269384840449135055,461828554846790351815905745,3367340786149004507199608328658,30992789678531565930422283925426643,3783298311641415349487571767764,252574171734845386261922925516495426007,30830520495764186554687255288386009,3773371812585659403319759999452,30551285319026145235422,2436528362258832773967503987168,479948568225676996370371042,250275687080299874030621156,297423793991242607867564518,479958604479581744309408232,400169500385016218778800617,70457359891139638563532955323616924140,30506001937269170763452083643093485,25475914766627096899847914417197550,696982703574227489305465605738508566008303,84567101937,308312981777792938081489394,302259497341767518455140851,250276129856216231750963703,24502240263406274219370601326875128,3733752895034952956850416652793,2416735828444972180940004954618,19797899912666431536179420566295035,295005647204108173386584572,3733780710070000138491606798845,2416716485631858351272060817919]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 40556336274423287586409260253877697202377553845181551775201215616710816057226200189843318591842682388210050270898972968900172757669848105171268116904786931607038130207464815431154951321266616599325521971823501307363162378981448464424166408179737525800144174886198239356457967385255879120453614404501487871338067823302368272634171171251272216108410384712811401429471976015311612689637532009885769462614390467665540070514319418985969893405102392007189728165483459369503928919520882574082124178913084760725568933484362618252233541020711050623070727305754153443079961539962729237477480014549615096406066797566693840089338929179420328704859779849281544483632288872262132286120084956282325852193437001303607415870843043260470144759991866297725669124471020087386098070073448716696747014127475002466505887854460251085901663323271334262091158407499187119208952976741227238101097851496579580802046187017026459260601358256468053912101533636216135043518167646496268334239699310904120831931081526430554390895334108737159784405798480579143330381154105995772089926248063252389016780061353394897005078228967893667448878699020259785690147237154738336493244701264887164050651991422986497461644933831459904064919899741563796631935864130103861638708384897493042200980619895573674535903953915211610181259745228017914461875561524333936089684245563160431856000067305486411868006295534323038552853467588297838488807709257551687541389989408909524748654534967423251963381737775008268595713450590071170459003170843291281283146738391804217822618398950789302266325610616306553676883644505930968875255077016881745417835587487955703168120408098843522906141646475854553523577489257885829010201257676705814524828071491329692697152454047052568826233490717179073776678715777065715308793287236878456512385672854123412330003385193263865944115042072881447511288394397271821033855603286720371717566377716655328683402815150431527011050591865519860779910257690244631553816632076564611219319198244987612632296238482061786468343707536936693818892142042129856909647316562395344651949557126990688566363140830955825545043457981097892046327272546078943653937884020283334664383942167931840425237701520782423748111818273312371358423777102724919000502308342947436321333458444263609324633675984577891924559507249890089781833317560959431418108119383201216146288002944290121328872339799274554768871251262374491511866414034261322269244562939786716149148956951849784715220113327939328523873123878550158585564810955516022843456530835630319290863259198897084280962975567566137530674454424954782989379651795885420211984492557599203788895130098813832194357381835497946531298883742624894877234455600782419993196541721867730563708314383224316923713252783566062729267424681398278662284891391359259781097186902161810703884060060904067002876012059648203739791949596721343941942053666927598162695452730349996445778673970513435770562568348789874107188598721581163722632082114052978937188132968763301929754371557524190048022077933172343188512395861754281181576445777623596149402947784058566086343644272254880023866494326465239474347936855002272402885626139720932462798195949137773375677058516676229606061667912646788596007545464245568261303213730391734410608825143992296172847527817970852872442321843168178509878875009098093018141355244105166967722207541135595941411819428794948436399543081396027911348157166971474647749404314273205953005476609809046777320239833627532405577990651125043048833755294994712192058157730185393223208753018797246412741300468119621904801253676626623932958544159398475653643214545784952631944694884521573931462072834424967098571681679896393455461690213134583165835367848214844373752134107640252696887993678746515466141959609882281684252049047237793408767530200474034003550228232212241970886901065153438065006008752772569650966016207364281823992802453600845310715729133492719040946980504943484951713461803791666262208906870549208542453446776316555554216853538360834611509533809381091541948286789987935710155791591859438796407811232866295944374069674615644432925694505194411579679913641094569904848449272970657186669727352732740804365436031729488031790904429179636447920313648607172832692157863399663266346942734980030384844516695902742240595708951715867411798598575859657309195565220691368214530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [257528946778035864895001089,115168154114,3119720129029576518541408604676,37635771961429442105862,253228318989209752806616308309103350286,30551285319059163255311,2416716485631858346873209000464,1257898213499594034883698889237,195868859424670205243167254,227305210955793596409877086,276871759909884336914338434,15659902110184014211015733945275013,1399389983110173629679538462107992965386886,3723878398533908723922275439256,30830530399284500837703066202313373,252571494288321144833046076759068283800,116242879390,25475914766626949163759140548285370,769322779111448074696823258338792452852299232214684604,252571494288321144833046076759068283865,17082595648913294917181791437585764797452026309888150455922273092827808566010935370492810174829204248720479622336050524007781058906559487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2509766042856733534564321423001349778472581194118950348684187052969494252541442285474688696022441835835646731686850950551415969755181589058591219310689930918696487136581096638156369843544101406489954341676859397801440810186119546317613317272074915594736448492253604945591716455064228575674089396940534133557790582496740220201227448961599296271559291710264098029185349025980881470743114538851780955896806154379291953001493391891495428359690933075075264447488204594155113302501732479430217141527715728098750449510394871323995293635039818268173066176457285587956808100529258811650083982782403442787805528289196655405464290536959924863407945268529629261682677805165435103759889413887983403050145426766667817150751445360480478041660585959676977130477544586628432655119164364748292817071739612482336116455754909652635190563576890468257279308917817744511092555175753566657479417341608165967680696811192212560936656409153406129618339821424119351810571586820961092354779802937104883242129512130077654352477553615353116492188339931635178642340898279641080713847724830941293451374621024754104507196512709370525854188695304776063401122454266951445475767364985103640061021981756537114149126077989331458232011476635929619179901229191850075823238140355548723527863939934705749781319572396162558110374283534975030954592568336829124679786882120987894499285053786728768855529749553924904188248761025906775755223656544826107139246241924177543860531685512556658511716228170456377370177279630230849336424710781611780135538916538240333780830713843888777599517457617547928348212206706991337356792403341251919643374801443966011749851181775728494188985017115361721047337149780131160392015616380081439599548371683502423918001700559757885953075996939158237125197707741537192160676890388879805305723481750660615748203845604887539327239356516249932973252915228077045130389404139881004612738464680459968009611550260314303381311427769657725414848756267701769236241886939566792798670510463526663647247621219618747035496978670862119081230013475797640505922376439950210368370375024125134278215667353627923806388206732384315975038437531264611521132188306718883859387172257026885746080344855664808014962496342511928739911839944346739251533001080121546408144813989836344570299405289293930150452285280371575726702721304714683125124984502535603327138840297824563874708585536937599319518850290124713974100483694516033054754840220520621247070997157571512459475221478971482713486241256903719901543663733365222409495864406919406029599399545379034417909360273641221258379449137277752265182507426938518758823064092930237667489868214727797505708559764403497236235118835403574808781196204431555544104517612116232069675797696635785497605105612781735657937124208093092383536033729277652728020670029347830565442288817448753669430276334815712830019003669694025676781680002699745212430600552634386894847965479234773369912874992647879258335771255737419616502408)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295006385145928715806053462,1911609144309554043844301952087,233350430349688099058619480,3733780710070000138483015849050,28558900489821458297999871284515931,2416692306967892101700038825052,3763492480676610742045980365917,102283252830,3773352469772257303688145933407,3119763659953011050723554497632,2436495720376259463445486867556,170823972547628616313458329205731890280,23041728506161468258095874416710761,30506011840789780536692826153063530,84566578283,85080734083956028483959120700346537069,2436488466673677724694029636718,3783299521305122734857977959535,36749283285420354081908,3763492480381408725488492254326,3109780340941191465814249510007,3763492480381300654490599134328,113021064313,36749337333016075900028,257527470516024240295744638,33650104151658132509824,305885979580639835958940801,305885979562621034839184514,114094019715,295005647186089369313842308,302259497341767517918794885,2476107384224474260752938898566,28558900526089675536221329599468679,461828554846790343225611400,2416716485041508486718147040393,249922448552422044946299815446302037133,1822468994867658184605565195406,37339633152170875229328,3723878399419406482655862363281,3109852876785534289526578058387,2416686261748444168401519416469,295005647150034184015811734,23041728506159402222755220095014039,51628917295706320526083536130393539036243314155462706446603418,34831632655246777521308,25475944477188039748974511996179613,2466271563903663596975080739998,3624823851101936661010415195295,287123632921345234632269049637967238306,2436545287220325404174139561123,3723878399124258614864468776107,32470161148251430589613,454574999821002989960434864,379620269776376397172642993,116241962388,299849025120701883803276693,138859426403806446360785379593646256199461228418455,250569863037254002317940862994978313629,3733767409819642805337719969184,84416120135592052156078966266611766689,93912141174415698527201668555813032819546163516855,2436495720376259463439580763576,19959772940113096557003625862895034,23909826915584906827196,297423793991242611088889277,35420667275173707650495,36601258895891119216065,11285538356791257764309948971861605870817875398,83086161844304760257265753474571834825,34684040540910610683339,33059484033738884519373,257528946796050265823352274,2476113429001218344082526770643,16772098722737419833344466591986353492928370132,4540129834176255446,23909772878986988361175,32321614270791040505305,3763491271455481050852513191387,3783299521305050712447506159068,696981373615698460698393135481845781009886,696982703574187872805471228394173193688543,304684727102000548824913377,15416493386690639906371913330038245,2436488466673677744489534002662,37191554706249824998888,34240472037204135482858,3793203037191682791817545258477,3763492480676610709047746139630,37486702611429177890288,27451565702741574981106,470287197922664710911759860,459410703171527897864082934,295012731564574974148908536,12667307891352947544290165751125940642894976506,680637185043761743939122031412482794526203,30506011840789780536690616122512892,1911609144309572045044376442365,1911606726310358863196350617086,298632719882923630394676735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 179554538688617801843806285706826858248888333599493391291329984016292511211210404928899245691857264798970478925246865268370630757412883346834729168172749441238683180154229982275005894432344480379335872077951527272052281443699489481979003501878968724885062243207703339185199526108798982446935905968775572802370248524825916959120004003565392281908996347404007332993551962652207942369606596885911289081676045568411354935268991187743340240549526039296910340946347160392114813010806758711405401992941398072627169766108454622086414176907776185223429452879596369157829153926952454767743371251304475680335193927116124474381343502743255437721181619229708661099558403051414552211973028807993017715936629866994428078207461757120615426994100930916888847935368003278791734055331789245614595476392984097639639671050108662010103647792617897840894033589839054575286447852017288102567375782104369809878413657265087606300188183983023743577413461250536580218194858149626037409855949440528591756187212142255006519056705810637287877442063943473311295772966623704289432733090372116586989122317562181629034352056160366954718330976652342149325834382877102577848705631489903157142898470403682583933130030582159061791769108711613494119814109889823002246715837202036222716694949366811292305152964723989865373452426289605447337475536644631979918105025745591414966227349927584881572347848531420551855234350319477208806410653928638223296440886041648862252563529501597051808027152174747247356509729985865208861534064099405677286847804561927886246522959971942066265503155491834610532403970950932332467976918672809451466814104815438310489905073234931162799376819318384942230909505540475354408885254531732801644448788768633002527219132733876126141929651237168207737794085066964943489286417934688404563356717165103134183915201403776232792184491079223317074523942529774635207590284154150731119254612263937527779393561539084985458199531220656153808027422337067220833909030733570796468619507588503877066869746315570720532000292787388692222293099100812922113381702445437258655475145409071915410069874295966434975438791571496842563265809005014404636025116690852971547685995740619778072686405233620108015678060000259368780480684552304348784296487429224698966184574532621290302607182185153415142699792429104941973539277184304650399892005987735655556427971834293418046056355036699284086715557176594087540298996608663873792214868566480505455745761458699613685353705542750462332088460001659760393930490351373330027784001322168932646005320337537445175700064363030101965166704430772714348898727726946166927040953942972360426024540198818884963220182110758667080149508188888802667969891519458298929017276912128464848638039460065647630257221062868678884618960763352597900124457872088793829072202918192080046127981339970458061565627311131392818490375997931887078157858369102266419736737345641192851794286051171829350900252813566684629234526141551617065024448248633060317481027867576630503891382235290742813397146532254158373425404734856421492464126198695950922605395750178791771506995832814890445003374932567848681839428808657435859330374803572575839688239440737945143050218230054730960971624364164762033017663864440922831466919496456253874768970877)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93912587222007382156535828059460582346040050062851,28558900523671824005096054224492036,93912810196791595380970343222698051515464529090054,769333741801199005649744915231592275194137907109172744,769328626545468347489531202334677768203569111345272329,93911739761016083249263579582004151531138585335306,93911472146631842602857373374505439377215178020363,93912810196791595705696882900672267145837259920909,93912185775916731116255501665114071785864257213967,93911739761018078145942556345700369286986072725008,769328991653214282017846841280992637012070271419029011,3763492480381408751883483223573,32174472690159777060374,30108185147923100735000,32173968282603196323353,32174472685761461818906,27451601799733551109659,34535655966782998517276,33945143970446965806621,34535439789602838222366,34535655962384952006175,29517817253581004346912,31436639013189729228321,406215605132538870822868514,360275537912893099765470755,336094070185619924984600101,355439244482730615270086182,423138205676134613663028775,285340291935918021595534888,233350725623694065024931369,253902021312832249476519466,406215605402765843581376043,295005647186089374683272748,308303240906033340366493229,279289906697023172663088686,297423793973223807016080944,1257898213499540007081870235185,1257898213499503969488221247026,3763491271455481050856539723315,3723878398533908730530352502324,3109856503562975099229216085557,30911660032861337989466484223645238,35049271596843900279592537636476471,236630168396478300677392952305434891832,84415795567524424396280674722102875705,454574852247050402700891707,10385831787687244639828752843970114,493257378863210619048629827,4090253029095270880087980480069,4090301392622498481251604567623,4090296559280619463344416560713,115168220746,4248740792394188442878695839308,113023030861,4288342778194333823703454946895,475112864947218479671547473,475123491568991181428037203,475123491785212348228245077,489619974782594029768021591,109799249496,93911918166980330274758835357922903185885675263577,93911918166980330274758835357922867143894516766298,93911918166980330274758835357922867113108191188571,93911918166980330274758835358955938868411919636060,93911918166980330274758835357922867066912595351133,93911918166980330274758835357922867130700377232990,93911918166980330274758835357922867135098423744095,93911918166980330274758835360136530489129330939488,93911918166980330274758835357922867066912595220065,93911918166980330274758835357922867117506237699682,769326433623902865610824408995306510451449628297139814,93911918166980330274758835361464696062436418655847,30255578934535570724458,34682797512225863112299,11463802732333134978680234673743579497386088046,11463802732333134820221491350691687696334198385,11463802732333134978677816379220362883422099060,2416677798529620899475105158776,295012731564541987458782841,769324972122167526074667434404123048964020362557396602,769322778486972757978219286762001117172331803426887294,93911739761016083249263579583627519094601996179075,769322779334455526682616297326633979537290403419657862,2060145022143449308805405611655,4576066273292424845,769326433623826635049393334392390610994512620341040782,308312981777792936201655951,34240327906621554661009,30831778316589461103425851427264148,422941679662419220980413059331073226409106699715167606726631888533,3773396000105323926129932506774,51628623005672986683605183002366298185228999612366608456619672,279812878904908069674180437794372589212,2416739461273719753907621893791,27156778182317086840481,162184639830051325739460439622682810022,769322778486972756648991290977085244268524743146477223,93912854945284638754763550821886860175996150748841,308312391481982578569746090,769322778486972762631896634322207824929672129842386604,2436525944407211570107343935149,264782796933714012697237168,34978161647371867461297,295012731564508993519982258,2436488466673677744489534297781,94767060662,411048357058066173695497912,217629671319171209031489215,304675872664733015638185664,27585226001110549700297291700278980,3763492480676610673863373526725,28883389355890008650011861386041031,10170294133399294109311005329425288599973435082,102285612747,24339961177118137820708011818653390,10304702164988674459872449950357199,10304702164988673919436088834692816,71783180135054858235495241966531974868,203120789155166516396070613,3763492480381300674281539540696,2436545287220307378776486647513,93911471983275700931724703263164326229412354332383,11463802732333135038126744001653715715957069538,36306615475246240863975,84415795567524424396280668124764608233,10304672454428764718536550725424874,299847992103104139846981355,27451601799733551273708,2060175245436513613930310276846,307100218566825491315857136,3109858921414632362678089488113,2268127411667122595333709862642,769326068471533658623765448779041458264844067506099956,2297837972314715717163786213109,229723062631056049825224438,93911472146631840899035901241181601025151844620023,51628721085377004964665391597763690344069241020877153156863737,696982703249649489134464017534816590239482,295012731672674566862411516,51628868222919187873188537964240184566448764267964852736759549,275662538654002191240337151,6302361059651600210320601412976590590626669609565113947905,1361255759516408360197053730528824851633925,6302292201365459288319821722173220864542587033456842774281,27452052210267646138123,36455018197933184128781,256315593253331624262571791,11463927976848575210751142656065099958345930513,34831632655242214119187,2436495720228595419067758450452,6302361059651600210320601412976596636436413388405369083671,286547741313379242513241885,422942081519589792104496653032720568455880747719387671975035541280,3109856503562993133419739551521,28042438110221288937251,227305653569584767202826021,422944893955445311531342194752600565141393998329835136237845485353,168822178809387606603971444087015479083,422942081593167550153343994847274537568401527316819519406455002924,11463802742968094948094475267385946738758653742,37192905966481298560816,210376412107980105617119026,270825064307981805053515572,2357271185524969736273956116277,2416720116099134423836301367094,259947093583189105867265848,2297859734160186512993977931577,290175256083412164899936059,123626479682905264308842688850356737853,290175846667452899757823807,19311171596153290128352630305920834,51628573965812754856740896798203232113742500217027780113209157,2287990063768852693607158781767,290175255597023407560464200,24339961175909212001093382643947337,229723062631075845329590090,93912810196791595949085798144492312233204275353419,93911471983273042232165927016204679673309690468172,3892234614885201898028365322062,102820190031,273244834714925284021344080,3423140386208716627,304685908990807507532912468,304682365954746121257391958,3763488853161210035830299432792,2416735832577565334785567102809,10323273131373531958878941419881065943535282471914682128224,73112570400034631188710815706995169122,1911609144161998110052523808623,17525824341162468728607610947966834,261155133526676654541412212,222466703393909317098968950,769331914656488945817525242328031878933820173704632183,2386999880797222384549306308473,233349840089919731243095930,20365421138231644363140675460994940,769333741845827721294615828161571494497975164403849085,74445774203715787254945616538280204158,51628524925953620271250765701152405724110571563293673736771458,23909772878988867475331,696982703330798934589699265315005591984004,276870726549892051369924486,24339485793635942417321298967959431,24339485792427016597706669793253256,308304569143664240955299723,15416493386689754228425211498796942,10142413177601617588666006243121042,299849025120701883803277205,577178715886279451109385750502753301632919,83086161844304760256977487909752543132,24352620850743750104989,19797493857452180447155474391046048,28485195987994196285345,276872497851704879334332328,24339485793635942417332290862618538,36749337333015270102955,696981374102783336583550101968689448753068,11463802732333134948967255731681253459595237303,36749391391605303515064,93912810196791595380970343222402885595886666782649,769322778486972750002364524318497925412345302111360955,308303093296051953671116732,93911471983273040771773010803587982138321476130749,2387032521352044518912463148990,2416735833167915194939288623039,297423351251352848142473152,51628990870460251152080114481062040304998470525513192483461058,422944693210777451632560501525311550746154043370562625564250347460,262366568391698090033551302,297423794045288006176937927,2099763938661282206735015778250,2476144861367676229619079419851,4090308651047897043032960767948,769331914656488943823683248650658069578109583284115406,2436525943521749829172438276047,2387033729982914386746694342611,35049241881443712377145271124760532,275661653210286653181663190,493671858133208324219337674613453370904007656660679965088390715355,305893063778893483495561181,256318840042486368486103006,296215310875440560202356705,295005647204103770776639458,295010370201167567222085603,166172485720110228386743467371007907814,6302292210500112130580347085005312810772469509941209208808,74445774203715786664649797383481399274,36749301299813494134764,257528356446190115056556013,67797524626382444011397843746247809007,3367337155682124784364033808369,170826406476395135771203488068862089213,422943688629288529507556942045648980705157069495991799060734023678,2436545286334863663240038782975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 278590160906050765114980159917870688079273209296037996406432420862259611726392657801773404712736756689119485174144072310277233424139640239116138603788630631248481426928693769891647650243188570776491779385228131125063262812745899678627022401790514681134833555948622831104858450428165050313876752494043899915979697968142619942915258116675923222112649231097010989238443780071675104249061107192722813201883670142689210560916844603053629072163344381093195156028656857484741510608162971966230301832196359744236684937859000291143137522752583900201679853925324408696952121602970360066974617423450643629586659252598246998582375142577302885478968523703008277507521178495165233142005687980102842198883719135531005797683385221806944813408605322107052359184166502876773913154739799983623429666659922927162174165809021151848525515079128186009449043654653216085318182823757144091763250952339425262339364260504239336336156284768302685804606770332541984396755808146866343804878153451704069243226255890831910845316674810892430334146671859451281928053610909198898820105711767440016692564667812289625375144824243608334913958937050035012978870171571070943758096981086957000567543336394689277321773818982883276227766765022414819672398596150756032415649702820260623433486464775069297583009989045744645111545208934492663875506934646999327897470949005830391607882689233431474629474753732699657312289358358542063686163171551545925361708696154109284674209294137440625707536403832805947150547502677410308537159044160784402431954634347755333913467548148775689498087545325042301353332003495643787833817629342239357498926406572211367730654186485482399916988052976209596120752182342002022317362206877173719419144149674759577608916025948865594304907586680306145806560507120252542801921291519523699169524349751593625374611362528926224900426492404216345089985870382852003763230820263666101119927303019433430033568414729993808323338285005621721568832983898236558246104244238151401434967475378740502793346360329901043175619165518857686113882208052455029471164553403506733398453493640124599543326955525467087912079046261599575516846549819220676275541520135612995820980569885107009901570945167285369182788967664756784669720535945698947132122484033678774601415857743250913637339953000144131521225566774378823833442647290406517558157392570637798765546282942440293591208004417834764185594158590848107310044686532835939977864112071970574007323238666714029485982054474504371181533620498606664483704115650004802193289167601427905165708724863216380032608501928660536118860742348390759231910255600597617359779068825060121470127810838856614640593881046896072219857564179577304238888740908277608558532258644014645184921664628188113426867258873613995966186630100964253078881887644110550976693740783190453398224632283480503972528979343767477946520449057444987867988003211343204928889391598074818979358994783316362765197125414425023680793845608680482891852780906581972421498880656716430387172562563991483207277829597933046753552862210865583498448202594447541005302422387752233681753950173804989237545630619589984801485958154295284752148252316809102320832439351135594365106490879352246137232937259310024023490326577831165177991826362974775039665703336430907165477049972881866428868233287354454507907843300234072515134566862797123636616274678696656036922838317556965776669544442702917100847567108484338894423370556934725097807618739163204950898654292830378842009549988510726632912543526491857444235680824996776023098918002634889811531005191792161365159742452218700484794811615474666034056498782995180635293485465301701207462362750284745801099089808766931804952554078787886879329136830114541640000797134143258078144327245756491082452839845416090688783704776086931852559197471481464457489406236509776507354029695835927502602829449426866093387307410137273371782899868254535755284291047746034199154168414701244431677609985482768679860376081710452350930625630307017)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34978125583382422362112,307088411101201899805120514,20852832821825578097031150231492624,2416692306082340262380816701457,33059375901157869918228,33060384775652712028183,4169525931606219190899060119576,1260165177169609706096111527340017896493736958324054041,1990830052235756898354532096030,243021246520722781740603424,4090301392622498481252409874472,1822468997523502718130885728299,253908023169185270478725872963636598830,1911609144309572031850236909615,33797912333214169733169,33797822254624552359999,276871759909884328860096576,273244834714931881091110977,299847400960540079474612291,37634654943364911503428,362693684952237913229596742,15416473566350498960768513977292873,3882326258719940343936451811404,32616690140372225661009,37192960029470452226131,35422018535405181605973,33945143977044304173145,307104350061043847020550235,3297028587833333853,11463802732333459586390963371229625469556627550,1399389981974259646996510980275797474547807,93911471983273042313295565430811415368306242754660,37340461887071689807973,769322778486972750002364504502994078239195551120365670,6302358068323525454844181656334194039768092807900534806632,442483380261466868974721129,459410703171512495842433130,295004614078322860752017515,769331184039501978798901539653067826462046621338835052,276871021877967608932833389,233350725605710460357810286,287752830210208947914610799,276872497851709278186281073,297424236767143568129857650,259946208121428378947197046,279289021235282238562310263,233347625940143951204358264,264782796915679820830972025,251485055405562098671163514,411053227052551430178740349,3525804362961725590651708676223,3367328694677325181649181907072,769331184039501978798901539659113636205825461593970817,1911606726310196707220949702790,2971128636475674098945734383751,51628868204948928000798262375611381544595154531834151105599624,769322778799237646571883267480480239931305107897587851,4090256657200985369275139725453,20608176124192823071773857920718990,6302316157936127301848254003686917982634582546017991399567,15091123008167146522075523541244048,9087618921352024811390322480584849,20040932297552012376965537136318610,85080896432395979681468193672747456659,85080734083947566003203784101304637588,51628990870456231888740295596351507659442632247383127095908501,70456386216586847059251190246918002838,249922448552422045979533735536020297879,2047375332365407684828060050250197219023000,1328590646215161207247715620122427906005145,28485141944798668986532,299849172784620909687478438,696982703574217560389443564147258583029932,19797493857452180447151076344535220,226095842306254599969642677,422943688629288528776315408982513521185679267557947694724404615353,769333375756544065147834732980940873372859844200634554,422945697399938532905450929334250405996047468836651366403345619132,101210036413,28485195987986680092862,2416681425749963695530650540223,1911609143571648241102979340480,281713808976379604833343684,1743228743095197694121862142150,2080014525801965732132583763304575209904327,422944692671282138140756953240327102466115962087855524712160041160,430393531643407235837728971,305894243703966059134752972,297424236695074984881854671,1822460533715320677875035838672,51628672075462578675404207685579474954084375581860589033101522,2337464144601003531920529037523,93912810278460026352172010496179593366814993291478,51628868222919187917806371219509606390177552868863944429279449,1822466577016127052733388953819,51628377785423763265176352709807267960535037596184651249621214,308304569071606643158718687,268410017024282097609382114,2505823989943959364494886541540,23041778062448813961316353404704997,304677201316954599441963239,310731571466865339440568552,2030464684493664487332731295978,10304702164988674333771660383983851,276871169560024181851691244,24339485790008722218605243905120493,305885389230764286928853231,295005647258153567937763568,160191284663678515975019082395018631410,6302292209038922758146013685416036943025202075710330116341,37634727007558166059254,2386996251363792715008245799159,769322778486972755984377293087046192779807370323302648,275666375576769522827925754,32322569069099636365563,31288920806856328878332,308312981777786339131889918,291385954105731089848113409,17663899846303076964073697593491385225784400131,11463960643955231653953614696960189408780884230,6302367044865957313462090611617969595289418704019181410567,1822452069906183584195434158344,295006385055852323065338121,310730685662861829044574474,299847992103141523242326283,1911600680795672954926296701196,257529684737870812538509581,276871759909884336914471185,301050276284162521898817810,233350430349677100989061397,51629137972071414923828325259853310165855962899183025063074141,2476107384224474260752938998110,6302385006355704837045824055448413523004988401803427715429,93912810196791595948877812124649621433214637316454,1911609144309427916661892880744,2525699947904559663630645041513,379630895064931853268752767,85080734133479678078673314406352656807,1399389981974259639742956062544025853729193,3723878398533368230394339826090,3763488853161210035821708482987,4278471909355921905637561997741,4209054166732307195291261737390,769324606746720078400772966816761014694003835352226240,1399389981974299265913471390859114372766165,1257898213499792219662293146071,11463802732333134800410817892657331224782936564,1399389981974259619190773668535071779691003,141577711217124884795423260471042873855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12252924182481987912875488324977661540531528771380099507368831307678838065799492577694736837214217889651045495429274759796637120570843745495232873069633231210278771126090318963093473697280185092051748050007400787409967126834273478957063052309853905013537523042294488560483624749932512820876409405671935284422704075860595964799490113808003709381932267648044322184111423315894723292897671392981334845738476660107898135072156403971202514098179393270247546659283408214626610294815244655903815213087222019106116473561377709782065151256649002102007027896245713839525885092075009579409369607164588225978002366216303611673832546390539803319592991213274147174943412913116245491944100205402501419779007907355223319033914984694840523439646098463570119480945099501180571881135612400083275069261033551294015609133580130864145014088581635658359781398254202869596915977719065173054092656328547690351268787769578618912842083808069137538985222108494401228123273903213851416388726154225563117427070214980234234175780942517557878681534893753506984975846256320301679301856430885944716185518848915783581258838776958721056703465868592398757270506195599889818946688608028671511525992616440117257158561317631594173662000188115070135450614136692840802294284244505050041792439293301662061629245800764090396642118671331500700776304267792336571132280929832317609538956248390781817318874935658719013382539511941757479822411641695472621545401131685434722912671076007269286178922920054369092571715301080752934915610566140400332459108616428211755931894838698101442821744607151608028562375915808010242019776158744842594579305025674286824375162507223488143771028496841759228501065632955933804938434192625720809473460823791845353119663831995134983039127734248174524654346861810663219519826851509908716051318955515736137754780212062000546911792166687666257938778875302722403665654878168896087573360031204689676016762958340284013885617522828186531318790244016682216358185895668936173532629458369306774433326035767621833936534173433350854263808777390585047413697186420907154346237471658500982264686517350816714060121538763030438005618464612152756732646804373396439763111106696732764432485744018374064001805802760150243944224052853817869137996281133557063600834219474062294373694555535791595092563283488734789765911010159854405711824603892038379084774876390220226903242113426886893310603629967608187469186692620388347595630224378581541569137463533557267057459877496233058301392829143223544972696810667882544436783848259941675296516559611802462186807466510578072187532332839735535945212692754682816437354988673535901885913824402741418500798953718379002665952589984227831268405778589137440438490688567729784121659256120825490008022466145961035588370260145961624761734229426333006897143905684846852183032524517660045302596121140504885490625984487150362889962979853198904405113877422496642473735267802071877022602001346732835704329073840735156985128760476051081441317078595218689351098183213600250704563310358318148115061324151083328454730504480276990281769978957456802362758381114839589318134996759715766397104926736476695770688739661500328205559797385514400375086620149162663761347727544408142823393223275915374346157552695717271692800257022719949492786343353811378263961675063702750976507818874592937894583116607459042713272625704419832013262925689004830629680822998866203859978068472274390139365655609630138797566330160999340902612440919176086050235379014753461718426570800783840391156851639561961740477137984951424668126781151343411574261694814628725151842)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [460619481345123548574423652,51628377800389540299053739644622266297729490516964774946413218,28558900518836120726630940724337441,51628941815634243540267290064671044347968696366721999780322082,17039707665120274088873382851348301961787218725,302259202175839142352952102,494463352555136346871110439,253902021709162212166834984,291385953727318742602652458,307093872184388361979370284,301050571432061099081243437,3723878398533872686337485445935,3464721778521565095448092412953545860895781352940551437195628872145717,3783299521305122741461758974775,19959772941322317524549829649603384,1306839162537352082585361711334026641808188,422939670695591825032473797894827938243977944277550592851102014271,3723878398533530359980925164352,23204007592449162097017086804532033,2080014525801965701904715870424972638722884,379630897064532291407911749,1257893375287558382342231792455,297424236767143569740569416,233349692191672781339007819,3783299521305104727055732284237,2436499347153718307328715692878,1911606725719918937649300937551,2436495720228649482054496197457,284124281611710407660215123,422939670229683239190440968375459610643174170215593370898862840660,1176403965300683119397375554619533589053828479926278997,1221301295599488457044592752680585773420036846891178839,1185383431360444186926818994231750401928972648715000664,1176403965300683119397375554619541559056206599170956121,380875801507919947671600853659031163062812516159425784421138049325748657003356,9637101283743196114103300543572037471790495158583484652381,422939670229683239190440968378118391153302496091406226692142930782,6302292201365280735350265627822917095641506247623856036703,422939670229683239190440968378119364827817808238858719670856522592,1222349411472561641958195575342830356389092173526562472756300288795060918566589100642466405218,3464721778521565095448092992805600758961675789447683863379704514026339,43733697987831425037317615055196863726863405057161046486277243187015621476,84415795567524424396280674721834376037,295009779797226828402891623,3464721778521565095448093082008582881338568855778190840439733770984297,20852822896543123141268934416276340,295006385145924310243318645,290168910709783553533025143,51628623005662389235453675714774745823361912428073921777507192,295005647258153567938288505,305886717522460378378935162,3367337155829698736953710189436,227304768017763045266856829,27009276309283224034174,308312980876996044913449855,1536052951828072499243536211384207688206462530825700160351704154616809345789715531152494893966,297423351251339651318586255,5709682305686148469051613874128356606055816080,1911606726310214734813867056017,232516414338828424395693470259268267313676283398978083231693489981345163254680,10304662544863821337421197337336729,51629113404245697277517035122389882304016320028437399794752411,297429254335577019732663196,769331915147105324234219613118465636933312341792660386,1822460534305670535827316448163,664292329748109851069134687919590429301668,2386991416988733892787251747750,1822468994720084232015351913384,28558900518836120564490359022721962,769322779379057017081137936525918032834165301583682475,3464731657776039245253083018112815099698344408766747654712636567329709,769322778486972761966795828899582081015233851290164143,6302343096334306585050177152031062560970251995878841260977,2129479336930903436314551294899,307601120037430792755122339703835939994558989703352704749780079800017249049526,883074740681821580102223193954044721876804194820823991,304685909207077049893133241,6302328132384863487068898129142118500791613863143543544763,31436620943808122166209,233350577779496883288153026,3763492480381300654490329717699,1208826539343171935518875293334841816456133,51628377713584746363764211267833728327651502717917299690052551,31436566948994058132426,3763488853161210035821440048075,232515972627070463549356167739867317099644597208889510501363756017312845142990,2525687849347781221550558682063,37635645818847963880400,217629671319171210910768081,33797912324418076842962,3297028567968914390,51628672060496801730778800875359585417655565205142837074205655,257527913670236370182446041,1188376586713697876103300140769146412892849747991337947,3773381491076774974134491945951,270825949715664147240852449,422939670229704201143451470971609700738513652988868265591527054310,6302385006355704700929554135924216872570929041648534559724,2525687849347781221550558682097,28485177951572433968115,296214868171627981108354036,3464764567867185669375022243708128211504332136143391084830021788507125,3464762922362628348167883962527283689357939080748194692730040190901238,51628990870452941904217526515131783325690491066310237028490239]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 375291104291352312068387728045367063099514731202276597901147537972043253968015118378503730179210471021880588695418476943667552486185198450839733636751017325663077319586921966134096469422709160663992102397270944620153749433428252096664087368497051001624611485949882439778720972454914349715745557169234420841254456315123611178161573009440878959219031091504075584966866636329884523461874754855726316934803467192510304622183902185974574818430097632642293006003086490852036562629973807646295129016602507323086919643824689697093269924185263824201505531382537066028718911479089495802248311378211547798532583420792310915701430123723157561590139801638371810348864944577727639436891691947885122507268182669273346945959255701242241395307676873487536130588308671895898327461715423158323009383326334459685709944645166728594218014547117293118741679390474535298869767036817138723521505702776158312709459132423110644678784373526071388813585289692570146668710223972603509148746805038425479377434785282174243070035045762564118626021920544979870821796879312932693424943161417699094177553146805069982347661907569270062508195546519032515004905517994808414932598367054843400905930844442922619913171293440007914926946908456459192773923766816896492150779360495392045515635751736063451447505397229036737469111735692861979460688902186950402308408530439129093527975278359450549986410488196734850467553417831914188897935219751314131451401983997625153149261701673734842102642849188865124334298725138849062309767377880791548130377227850637942965096244390319616015876458262857382302271765779034577051966696641338084288984744483244855599050287868900522197770594997048413888214107601238634777427434638226582260395128388724160943085352611993826334681019667369987053082068813640282569111465785445436030087316257918362989596681864142027248784355046482885869113070657352916734471067313418655520956268413959137823778131497791919866760234870234347911134073623489757155179313527066542068929176498833970187902929128478051290388473257583865061511738313776309981515207835148567431522903197388850564105676675687284367115496699996201579997632972546410996044705748737340803796242256361982260452317139382341100928146007445410323154318439633392731810073751845062898347768707958529033210297733448376270669483669348059107182343404668356170819336739080839999184370806527472319479601307317322767313711663714110922668140891042440732107196364917175720723242303482229976975534735341083024950092423526760008671510584847806060759916284614676882154740102952647115993046515809384324510789433835930064437598474995007862358681659244820261034382026998908074074786863179490999291557617905207740360228759343373739092911641926527549734778211912411553773918224157156541326121167906298381451318498699877513144230885488098810364052722446017447986134077287955330409817924047106850937766527770648051289753868329794518197461231899014148559647383393593819842685236817045035447936913023465787339734528008677905933939064966078199742791606986786382158215282674783226489805713182007796685571529561437080297313260079785518000342116637904302202832267443545113079242041663961370826001018607326527017326382610480002325169842043854430143695546510711943043501317409155688434176160492942616574195819758092944)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [769331914254906729591157992650974858355412073874856961,15659882301934312215355111972314120,36749301304219057396759,301051014153925468938705945,93911471983273041745447528531668288189136031587364,307092691448566669349493798,2307781390870665064049204206645,31436548934595548847160,30992789678531565876379096182627387,2069085621009909281963020679366527894297666,769322778486972751996693305729879689267378013368622147,2069085621009909318234927392527706673257540,33650104057087244508229,301050128710209930880228422,625343360748342959562082847319777700720917739545604892523245476937,2386991415807854006503679073354,3783299521305122723869572930636,3464721778521565095448092814399637177118085895031948443627182025284692,3464721778521565095448092814399636510962505989343774783174546919922773,168829156730813002631898220388966603864,257528356446190115055901787,93911471983273041664327793636933113619188498963548,302259054529800367040470109,31560687224565371868449197105814622,297423793973223808626891871,297422760919513692418055265,20446778552776890976761374972976243,6302361061478789494660204311102649617183087249784284257482,3464731657776529652807818459404151023939356439220770546401056755686626,233350430385732287898361108,224886768570308230012083478,11463868087151429119065378897111695906427248003,459410260377588336681721220,256315297474860923352915333,31436512846421143690630,93911472124837153579370715777804308511331368705416,28485141944798668758409,31731696813386354171274,37339507038185021808011,37339525052583531093388,27747164064665387048333,37339687186570310458766,28485069849815329578383,34831578539479455079824,461828407164722774384024978,769327164597761656136340103655043762303661596990905747,259946060457416992473521556,769325702873062414776316994837918204887894732584918421,2446402867910741228296811519382,6302352077993064931372848049256543748800970806982830857623,6302385006356373892068887198552753299652298595469440458136,6302310171625376192979503979949470354137816557319177772441,1881891329073755308344841182618,10385831759876785952599403114962331,6302367044866180489700777754573905201207143484596306976156,140908553385004486398664453036908518814,84416120135587216452368126997285969311,253908023169185266345754480522927447456,84415795567515961472821514555293179297,422944692671219280782167758162769111950710033532745018497182604707,37548964848319188568740519983199950236434767633230208615743252281860234660,187506463846200256255314478928736290064263983665131373015304658295202935591248927618440613,37339687182169042689447,51628623005671524557487094849602432439373964531210953453870505,19797543378680824523145540501347755,295005499630151183516179884,3464730012271481924047040863143636530275235509108021217741611334245805,37487819466751491218863,422943085733175021791936855807351468573474025739901077153654644145,2545513032424336043826134097330,232516856117994485659480802119375081916769932413468235845566392737665329536462,15603942074930059890873693567370808381307050713868679743688236417179446271086067064319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 583492346983499664447521695448344553000336992701914900318273208097115347366279312614731402666345711500844051843834337752954472256943386998849043047622216547762957984607369810706906038612491416987756505536798283825423840141941169590180274357713573298095121649282882893813258507006111093189693210533168199892410666147611059179857718011201483563147779550594937460494996880518376932301654214544084235380674783263479385703447633198572915683499796317385183283471758263116297464347169611591546959423974651453833729052506423718262934533679062809550830378670019682019261506289108706526325287785518449398219314095450970523562843861840805575073931038751905115416161692099150551298350173911409441745465971535185342367585794442528856545025645357419773105921336266255747020832090627079891989187758188710090468883944945268897263328362482373522875529596147600171867639877123591894714032816091167203115177720366814748979769932670977189296123907143984587615483479073366204708836784676625710194359414229948737946397198418958859447739425058120713432333711067556416132434782645478548556888856747191131439475561947571233851157459015293337728925176305621979242536487121832807324247270490556932807210910039702016885612135835668274567572062164227207105662519857563128642325499097520091832976190250460603423129795658355504151359879734522220276014835673332596405341619828968106892990933441703594839329253684916330045503460903237934320826586792641007357649534174596854131897480197185699196111059538545032711401509130616471419656755310764635607275921374965082928605975157234088764109847348032257505785863747370786110928381249650580354859827468827129552262005457526963478011612353577602367683575940964712452097941896983557890960497334578881066348141428437149861649885031063519956619152648144714474156845845132104153363799846132670552675270983168471549924454870087106398147027961089246507239435477913618323380899706546469979394524135441337319286925000207388325792979630032283375610844492890206572461944993941714236463411136146240186220689453716451184862643740144407198398674102711245994244411091661679618360585929210831919342802456404211229562801704776730294857185143225510065020384430141275168973997512819449112377490347815068226988511642172079580260416787971579781529325361808193558722113767910755793814705345056136741905996829515432213012331415458978153180694598182825406681493256921828835333368108780203978226818038143184837572320880195664808667131512790307675487218367404211149037086211912472130125089050597628505130041990528993581683708593536186797788729782374858513618293367927910854348916103096118303141925038100269538560667901364239266189754224871447717578989472760242330156867715075689638280181469015877101253972727718969316834386953826675984983083659826974281326953590545148272626567820578741654647497907081583442618809433660002625096505055814393610767811752691584495745700563470077080275815275861015634235242110496952594611245353028270929867994200527925818159565255062388291540991685195421781806129973327446196504754271002404334957565922701916844184077925868040087823104320015793830822823845825802935397871318848193225863348274595272065768)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [307102579966246306396511773,4468072241212071461,301058835699517911549025830,34156845569445014835367112732188200,127827189972884206616406961070597073203144293869881886679084267699765429371982434488950317,37488252021224001936947,301051014171944261736046143,6302385006355704700929554135914310934405006770190992154245,769322778486999986550640584282578605443076536418311824,3109852884902137712962876284561,159522613688678429739258135161049980568,1399389981974259639743398838535166472363683,299846663072683562106494629,232514868320699967910767987259611905337944596576056622307249944509587870326447,3464741532411204035950435677015711703757036555394927904847635196550834,1911609144309572031849968475829,422939670229686242211956418706093902460121110708116602404661239482,307100955878227854523047612,276871759909884330202275518,25385530366486105661120,295005647204103772118818497,295005056854223827994549955,36602375751213969743556,1990830050464581201713596866245,2545496100378284687272273649351,276875449258699078823485132,1633520203991243121339380123845104565624593,259947093583189105867464466,24339961226686310358480019850043157,1633520203991243121334066812901575324311320,20852704107493563295112960751705883,251482546468226288100482845,199392962369014254456686341409119444773,51628377713584379783989376022394655058253745982144892171853607,139587367328578212189268112829181446684471898349353,222469359995307095705198378,2297839181240535336194228264749,70455412472758985807693058785398693678,24502408619624691962260516243971889,6302307178469130860481060580063511312089665282565843066679,295006385127916516320354181,1911605516498951404646633873286,166168915966501173867060172761350676359,6302376025793518711861188723291988854188166267545260269454,2416686261896018120989047168925,2297893584083135722607916261338,422945295861607854227451577399793285163073154796871780387379617774,275661653282441019546443760,93912051971434904404491214084954910466572788834293,422941277927938087786421426570880877505497585644542183424491397112,3464721778521736815774096672185175763390011237814987434126220017147897,3464771149885929881681483988170439532248073685514120039373698607226875,151546921076557315087465407751392010236,422945697007496942651089895659844540919384352893601236497244758014,301051014153918868110483455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 126964896936124639263547946692451138477317367755568784264767167583483835060021750899275544315214209559228531172030780832599480389119559481275810920082975274745348147589198708618136548270002291804856147421766662464904341782102166873941501003656052879929689352422971026878072035907885756349231877143682122148262515158897766399965520233593493158253419759045444874452551614227793832197492614412003362417918615427733484701876646734223043421697503926153837769727754188175547857640777194057534133322281766887482431993155994764452568086062694575876255401245581015632129656357852350997112560215454656641677585663566528903625297083401700477153989177883251261340247687007891131680642240356120212745275535300295896295265781304058589837024338834007492664429563744200826370918860548959923460828475569472262059113158782926789553492353980512406299936354305222719313808814048112995086608687605511149418018937997589976426610550046366573355629283603874469845003366145850320164499316150785708300109391547849461915515369753835881076801214814999691333867726461302031056990901261677484691757248494353971551942216925757609566172850536887704637420726905002819082427335309805993171399859828047167378605305583388225220702570921998990947497552654517879349587560971889491538905852158840649817769960553013906382916179033643384800164984365937144483234033096580350472290016680391133257560141199529547783745423137448643018462347804214990691633494632861549296322098415096812089504782454793476283134291934431006233202784753446537907866331049591881913396547681514900947834427877400214878305497673125183111489561872818195466930208401040146821516320055259773304484379736477632088872376646555807676844662832923170033281974201157816579311170634327133783148669906149552874755790610110105255453658216138220501132609532068797416233412504365438141749743294150965160924378459940217494577824117393498271272361037762799273106372446121060860246170780291366014023854875548770010588102458822264416723537130070960574395082799217508553698046833148232636143305209604760414053185949613552049531159529704442045880833249850240028306889496191883525797004970968567116840079220558395457508950072732396321721613436860211293678859598522459006460567815216031962226401582383371351695278876837950802961785105360026224754077357553152719223054964778287610514326234737178122435069714595589598356218272988595356048042361296459899386248513334303107307806959307320046168419778535938634863872312750567948450115246662848406473821946057532781501103157776916968132730783968813790191488945948523703024519457649226852087530226603185988262031889521484009611506250146001567879718698179814557087528353347506422417736912665687860664224820789923810681994956280073656834314229637514796090768566857185834051260305986566392426819014704162141153192614013172502447802812170855681123906450986010330590949139636271618724986796062577017769834221271804346667206774449733125990742684137251596437570707011022690247867464727846078969791592676731414344005837701641676654891063074828502017884972895962317845001964438421304171576110534258978016396171866976039350849158457734382269102942865199124084920682685)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93912810196791595624359258466222930683253682216961,307098446670588099741786115,6302328132384863378176546953676836660483226334183330291727,27451854001304628011144,15416493386689754300513593473179787,307090182313070274271420556,3119763660248212966100201545883,9342835202959331094460705424909822667859646305154168135841,273244834823031467629715620,51628794645170639544736500400175141758265974387214479257116838,15416473547005324375427447540621655,11463802732333134830125011664632388139362165106,3464721778521565095448092412866425598865691455166006075473014189859188,51628990816576145545618454232139290340359410017691796328030591,165507384944386073441750008495074451847,165507384894864844945265952432606912906,2386991415807944093889389044107,1050918240884522394712243288145301529108877,232516856104514512326077139685204962845866253347234651144440284173138906456466,305894243776030252389769620,2297839181092961383599183143319,2080014525801965701908995551081076813111706,5442013464301227563433993512403014267075600803,769333375756544063153749340482381831422833456341197220,20122061928712178426980449050698154,19473024821395324973414137009283504,6302382017950231768565147281542927028918969962275672826298,422941679662461129174934281007944424776034565876088051748325433802,217629670166245306378133963,769322778486978208479157654124437263751243102445773284,11463889865222912059110115148835975591871783403,51629088944181246614586194061611412548109200636534897620951534,328834907061401578908131824,769322778486972750002364504502994520924980526558224881,37634672962157171810803,1904750941246601896407638816384149575777157872224240006616154273022740988445270521,4715997637963532735344475606351715307032846475683529662919639400514695678662837509169520402937796995682279935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2368120815124547951824031514864531183869495664689213437606042400946212080789419348100006173159480330873902083327233933029197675843500608045062179982352694429853323505948190229839583055917288173920933971087444919121226170720045620194868207285470530882267081647023938251424572570945824079909008249005446291864147224315146944524630075189756460116020182254088897164372387134646055806595318192248396234229482512536113398734091512189187339562066962536066818536877023561104772505355786970506373891311232446018442010330655339602840565812347861990022335991809867237790781631340259432234537092228677665906443355547316106381024908680269576702739685888950950762234094601530045882036279446163764774997579248255636339439033847655737491044670810597989316372397944870158653635676467015215219222301177303888153079696491370524780616265113196273297870321549359884100104896014290668160421514883816932255073395852217543391822847551946652114353051808361544662966041622941092671570030412063410702108057926700749601459991230780785606879240071975852759525648406213432908888193872204308464364474772593541911401659068289832182761454280196201921534759730732445069399945573780176624723768243200265411272400659324416068474722073969054709575043791214546120969231707725431146961082641659356586647762262607121546989974760104863635511735355440128208442058288749174708268710747184571859387379115725344167012646533490615263204340254233708283878855599346212945834197924593107962429213098643646842441916479808062363287451061508867723057880317829901648841370968931879732039157773733049250540018657541081672577895879456548650780258539310918175303626658006202971912248495334254559450469715041739075804709814883656691169776282917761142810126658259162079742048698287014159413460581644166138222044981090003205747626965570937975832922316504203453631495118000633306893221365796305389491619831850758016141888933099148842090320483263512860604488009405745006427209659289560264366115498240862477618340704789012543251402369096606395945839815666514633012867076978762294550072552073346173344150465613161150704761374399105732422785663185690441222155884859430023443588322392529651989418794698395668387387796989897700645175501658667586255850523976336550609270969937161725793223422718722439811142413753755062567040677351784675248677715222549942778798145126616397775124071345470650950073896244066501305520933084621415922471596983249673724723898305528062670692327849322802693423790133210923186920844503392199045664193016037746130224128547681772415308387450301429701599485909166104820638425168390421428499957348276137304469629139914865177843411963711529107856372542760150889995678523979837567557610347494918025687386657560932460168180452046553433707098546026427700758589575125607340332860977333325089607553215628760784880490689991267866417258321312522149634495205402855315026949256826798483854768193330089050625197727984861130140763612937650133218700589086149441672049529112983149233096)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1399389981974259622817994587939218751365688,1241493646080764595533048503130544547865147,11463966067869581636855844085402312734783709756,307093872112330767941444158,10385831803403281015463050269532737,290168910637725959495098947,25475964284228668315058909844972100,19797929608717460338546900405559880,307104351142116666948198985,3723878398533872699523302990410,2981110748332759654290761327179,270830672082138219718517324,37191987073785223619152,295006385019786137281602130,10304702164989264179208858186850899,303468865865216715614102102,280497946928776286155481689,297423793991242609478181466,31731822944967077962351,379619974628471217819820656,49820670418668881638143401525608998435285326770154361905619753,11463971532990973084367945530732513632183788429,696981374102832860234769138515367879943055,10385831803403870842890248682513299,19797969280834093634738913020617620,422944894028966175145426003724308197507473079865916798313835406230,2357267558304716979222925648792,252571494337873805696006026174830355354,23285474029140240721545706242745246,6302343098161629760963951514990510455742176374888089658273,295006385127909914686825378,598938176717083698697919056325898242925476,696982703249649497591336151901919766651813,769333375756544060495049851044075255845301086928118695,2139393737577238715814478750632,769322778799237646571964446629242863110524117819466669,279289906697023172663288751,279290349526967332749222832,3109856503562993133414639051698,30830530399284500837738257286865844,3119683857122899386158574674869,51628917244806235798439264789009756224751997411413096222041016,259947536305046874896704441,18580598795206545850349860677395387,6302292201365325483861259502597299629593564658975389656001,279290349400862145136534467,3464721778521736824754659794881769040349124788120216876375931465900997,769324606746720078400772966809507459776316060305073098,276872497725597485986128845,127825671869990197128162323536554945300850351262502493539413497142068431277443232225764325,257527913670269359289574374,51628868204948928000792816528269202405480310215619388932236265,310730685032311701722506218,93912810196771654932673753570692412709584918979572,295006385127916516319831029,5983500204156334810741781784820449576607038548600391967743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 62747489713214915601798621729849382076429648383164927528313614430816283866685743806776459282552782988835093581892712469774632843420780450992629628399729222712631144894083980530563678062996568577079339800752519859868775819438122196570225079097789246310915491377260137200881080273163204151772560490991742616648216945668409326130672621063722643849105375131734842723855819559599743540900996773681908006095546703464162803371418684926099186095068664145178438375509893027622025376878271019321280477009244447114491979176221445476391428117307138258917234106746207904645752397384355971098216387924694456701229091905504683528382879173556660357869711992282486629619826227789428241364221862846609335915906143447471352314006816654104907313293857122015728161480508153050029676527671721426465919130620830674313530674726597703132137332669868371516098682430402342838634134786659384959342798290476191351761850092761089225708550347020028127349477187990361746031131338140610691977052749314207087978422191585464311003959867367759468003761076793796241637990285668936744389695284242779882207564400822648354518018997736966354851318721884845530001840485570333945261132971036977694393089061590484690253157124363675237176393268658938200926260511212013957681113393887216208507797699086093267147562217734712354783335614248649997111490378325826052243323435161379408447123459106859670863672318877838692006444272948771034103593116915335734614887316594618807699653411265098001429668783186230578585614554506061852308178446891031269262259705454389750918100821690172212754198037736042822179420745389723888270604502380948588449630807185637877620587719984096200069017185073774466298815802481597895146127228487835114691151977919434935694313910796433310681919986232413061431686651757556027493231656455055379831165772681742434999945492054458947671402855449217168834737235035413405584333791291912314798734866615671383453646669719222607124803977384389813649659675548096788093107423855798011666275389256502581404037010063176639800548638698690554762239102181525855396940007249277603522058654231095732644228466325792035126530172511605100451633959388328888765899169691787391922826594793104504883459537605543077991348589145445143372591239174906680118670222864646937852536230858501357201683517575748942241801236693737780658662156825350051976935650207385557323903923064824834012241478727073706548852820364374539300877593375094685941408898988310646391884856603029569236386841558908306125754510922715706871539828886411660262492207372104578162738066489388139829883273899259832340109173775242712972727722829317319195971214459736680002572377382999251279364012997105421043837659324230564825503224098696763294999675881749289074988165732788744207082563744462944853688429806035272043262844485241319830097662853156995737518544769857982605677775827510415112055968610279799249863749887738461684463033933304376291643460261177129294154738951751410228158330262999807604779631363196570701122064088563515103036549920785448593092388245842145800928399062588222764)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85080734143412216007620734373381940326,7672305778163103107055169209068881611227538537,6302385006355704700929554135924216872423355089058858148978,769334106507362729270065839038437964409653049329067123,226096285172231957805474932,1399389981974259638534030242929396680107125,769334107221155359000189713856724014730026811838309494,15659872394787220599561012016981117,379621450331966111025308801,696982703574049205384822085774369082188936,93912185775906095912986331670741298296371178775735,1990840932863155212413169181882,93911472021391313710837346789237007399405148054723,769328625876222735060565718778930313550604943343887568,93911471983273042232235255285624967746960905348463,6302352077627689451248095529563561008825187578252717860239,51628377713586938660859803662435756403976530025346136895268245,236623192436021264718125644604373083544,37931063882811290396060,93911471983273040771773010803587982138321475446173,769322778486994542030741400276044974046460989550077354,3109858921119466405711731140012,51628672045519696943864474078703592637911956868036832249751018,19064661945593743480200273684233032993214871950242693613712210855520996165005634414071,5983548104142148925833048489671565010164988145619634988539,575681117363636286728990228190983788037716801682870226676359177838844515976748704908906649412239775376895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 36326478396324677552959267064040949269525030716540957065460172531828041065197524521681217042262934476282057689031589785779207877770452314314211919608987723830721063750140822460763709653549085604832334992044728139145941712006377899169598814314732132141218425882135182132586397603524708737800489725721722346772053504968998318836330524470737155768025212132071811382519386917317404130059543477008972102221435178037429227676738073812689832325123152632429369408247397347557046983608775265373552652403908271261065221327260468866496824213623080579396619066674706985450647314124126449044352222631407609701563643787430456325385905762946584965936220428563150205211823327624861028890451907784541994814923024663544235428907880473114180548143227889844624191816286615159232695996092312462063109322367084451850857633003644626382171983304218295759636999064541585729587612366467808989923091385982462523123508587532671285318207324771300208049788788049752963432052199261815628645872067318849960236100568350964211898653189222491055840303463862033989988980029632196528873253818594343501951917386806852567503493612587739936873204928660272909774227636745897199319136847476338554105853092345588774447900007595781175453366629817148606979439371579225436457237547594299241546248554202973766836694568580919561540538890976919669545687331870333690452213782130061541520152103609174850210768740872796694713547851703800055430087124190910451674981180849639298325250032850883840874749828550862213154233623270715317025159884591378797455974913204374928716237119910354742090893436607507118193548162977149198602029957789621288440925074857198038967889716056476661935134677916590040268588322147690087148361651039151998737667071843535637182183526038435030804578060304741320969402042358102574979025517022837408442092117800700801652747763507245073349345547241131471786278411576003252369575004185804113049526216319747482070299068043638097853900542492377019061252127680814601784342680152902757946779117936525576333043191779710069595623254486704365901860711531326110581813284820234947876602671114814835084803441215539752067636927158943639070864480901927446895366055107253830091219111950407888686967971195417061784405710196875141352948742636288473274740990784756076730147503397791008019605984887945097200191246021182378034381372349205791805199570360530561508600437152333773452648000465920431736374462865811654573570818109714099351223395095133487959025747084945041232284829970447889686409402984551414950067727983146267362108852147435666463936290872123130871637116653387813696982783676537907519339406698782328961010175691574866701111344395370011317266313322897209407005916328889534679610070551490615811773531934845178750133189511874332028235262483753331397772336726776355361328173168774246990337566534863714914669114096492047078288277225186410397205966187790404136965192304697660676188747316600405287968329759538949886496496953566084077718056)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15659872394787220599589610325223065,696981374102832860234769138482382531110554,6302292201365325483857935945800286619478726728825844410053,93912854798262051912849833866996785791945129207596,2426592200504716304403579643739,3109858920971676286937010710383,1399389981974259622817994587939217408927657,277154422952923298767151708064971564972,170823972408967238670748738832430245807,6302343097796254237288374645251725543500535784805743863743,51628794657146914711866365093902115841688983160319340818606034,249910523060150713654589324798586234837,317620548951850291002245111369495652505758845566593598207155447783,422944090069452682930242055337404009649178609122316644480525674495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1158159389316917767786444046466185139213099687104921734132931340787369421827045544501616235501453950054254045682712095168743436025592019174938783794849686857282584320890272279238557823916906685571155274861955219694816841808293288467158540027973079807679306898543803501372659294893630070360307755266808803913895817328084169006950250055534846239718584101103826950181655650480051850387883438018639491584547677617288227739727129622220501592780507780501115944220896408548316852526235275559797308633538834366530924140059517408421955443235567359174106735990255666125405204865793428760867702529432873367648016145191850455252637933332272931811049009183083147928710560740716906060969364282268231517788829735897803232302141636240003974386984553251747573350043103647317467632179196245275768188787821281092961889340663442785244567596799221256731235724565437148196792841609800631810218150273227169486599982705861282158172316326759735768056025975480244635418596875142323592822408145541415646296466152212095678544880918487062053692881084031687645585019379693779965427560694903146374486558591013525128447745213234967897146025245312904391562804456598224383662682190431950379640385767381637150685789056803376577551440180410722397839499199506960072975469576143389457384797735316988362014344126925100946918874453914257360083895509386277324019553521959534565222236091068776021052094658524508848427155574925784498463418064331188138134026503860418913219973659149846146600706698836044879260949289400833231917840856267692113264376596364947340218184331694829525630973838881626136270443823791586982995473922332997941481784978868836183974254274696379996728106462173367491694409622562957934614158240985499686544418679066104963839815180901439743135990567009105169782401192956036678511586818078156526234096015387062672363541175735312672123413396016580626733468420400545399196892221473782251205770276785880768646056678387532922521619515283225363645376970161276352838435825008727800405154011439652042828901029935348692619262544239806218840143368465946403521583095177703684737546090269299878785145596634256876426028590442219879537191956927487351979663135480217482256441779695158374379586001728965168898371506463883315678138429816832250647037272787274867924926747320745094858260182247341270426465240140396794197280610662923407286161817956824537481005293048088382066633554959441139709707948708792031507583207997787139163949973980369466223141366663124521724783651667287125505750016737845292452166428969470570973808563211461313037440273827549272515960903839599559497995793848198438816745057544296210956980956993663885473112608929616815039005256254037281532253284173232355874951930293248052232782157534727017147399672227028773307996789205655858985106387797042422328298996973780112152913283110845173002078225635807235932868)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769334107221155359000189713856727408930936374395807835,170823972408967238670748738839679477886,11463802732333621845670210436232202309344831615,93911471983273042313364900953786567110717643040896,93911471983273042313325275991753976264519079831681,6302292201365503889819524271895250279203149627898077784195,6302328130556603658083367106401826695573782672031259961476,275659882268902548737271941,34535439787401395218566,304677201370999989695064199,93911471983273042313325284454677795712662521653384,93911471983273041339769623479397615363194459924617,93912230448199154399607602587795207344393112922250,11463895309740782794147291227582757823965440139,93912230377396492649654625452837067664155534043276,11463802732333135008388377322087435693683255437,93912230448195829788155010420585995606751314323598,93912230448203142083594957335413918765573953955983,11463802732333621885286709545003600364466219152,11463802732333135008404093800608398830059530385,93911471983275700931675175990186354057386420218002,93911471983275700931635552237522664971556250593427,1399409258295316359168321326884142756276372,93911471983273041339769615016473795915051018102933,51628377713584379783989376022394972002340596950145675158497430,1173410809947429430220894408082138021064083295505623191,1188376586713697876103300140769152759185360044745697432,290175845820747581702449306,46493628113759759237255963581424702522315980976492405324845953286834563227,769327895125404072267724867767457993229103341426321564,37192905966481294403741,422939670229683239190440968378118391153273480838717831656692426910,51628377713584379783989376022719649026833228544782558553581727,51628794681092157537895878505751307931027788127577017245116576,6302292201365280844245278910628557859381124110008611907746,422939670229683239190441039160839936396688939141562971603967846563,93912364181867683833433088748403835723121341900965,769333375756544061159826197337791679290288212767287462,769332279630316065641418074519205053013880695881607335,6302382007352962197264624292863383604689655161859794675880,422939670229683239190440968378118391222629559685125907860794550441,769327164597761656136340103634491580288020966207269034,11463802732333621845639986847281256528515836075,769328625876222735060565619728010249441243072929605804,11463829975526333973967141962936589441167665325,145065501307824447766516130464983692980084197697710,769333741131953393219481169274977458409114150221654191,6302352075799429682152926266912841381116331449344259926192,93911471983273041339769615016474030102231641368753,232514868320699967910767987259611905337944596576017004597887133790224898238642,51628770125234312583911327441401485450348044225558174972127411,34977837320018503051444,51628377713584379783989376023125336847494628920797048985823413,422939670229683239190440968378117417409445619587159680406379735222,165507384944386073441750008493996681399,165507384894864844945265943636241459384,422939670229683239190440968367483593611534601460694101009889372345,15416493386689754300491601089571002,6958529483315170237498353892360519950415833275,6302343097796254237288374645251725540991724457409656531132,163510703383652418382148109888631777469,769324972122238304807068356927425580285021543990962367,3763492480381300654498920671426,15659694097567212688447393966237896,23131806276148678357083472933327843732377538307357556234472180870123181790187460569318,93911471983276365870270862358764769219098489530658,769333741131953395879397741927910743771204784162777413,19797454239743702809986264134232391,24339485793635942417332294083848521,3109777922941762106782305298762,769333741131953393220779372242633233870831506203224453,769333741131953397208625737712826616675011844443122085,2515771032325744423467642464686,769333742024151987862299440421964927193846582275910098,769333741131953393220779243489614559769489859537185265,5442040692207817740204392500713620205674473970,459429740211396564099705331,287726349854232115315506727921451746116101819138314008825305564927024730694202627898676298001808549620373216662924334973542443519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3205203925153832144727295777547128973521224379825537276917081940364160979832353408771994858355901959302350063220599030368637300231155579650731860653559806095816549376052270922146012697798664034909332587602047741959510627190279398400803194641453734205822985973394203961217429049637417493927976792283001718231914403689861016598461866097704909082746859350435328665333858818434736458427215118620881078386587671842501229800442277967895370326178439706227020475852822112188580861902678340741591686185465911815047310682984518478599548373911598763653979642934537325590537795891813261802032227397659779789155926902695065325345015440884588217461718511316931592627855603110724168031174149630265786172419727693708103269785921854027956729837133888798154173074795196998468978082864015015702487857648384527738006589227918727562393316169735855986611640851423674863602467859927958559379795903834663872564907714588496275142306140393778901576957154082455876232350677734479935327744181214301455432050674852216373538301419690025285534080180159288935403481972825899701531280329045261199496726822882592778077380073173631963982882958224691017174773242242082715689283672721610020160672054510011845992393035944181385577612706638964692783966054825727112547904589688655967963352866416730840374920328490451835308061789088073963533193499300915661796496658450449468169204136642701435265874437922261242037692553518785098687591800282991088321296372232654480126186568261935455981086967078256959325351031186281639862174684748201352638948793820779672361214697476601926692426016257476973831827454706224758895467195698428898244520807253884353574887598880332196417766168976846669868462434049060288012161977896065814818746892306669058313899600033891744709746558221361431305135079162182303339184818563794081203558002860397343637630973235772186131503614949352525731013669846790228502348938245601315327570685788138792963471314086624656413427817224376623275702862193858999004867535885209996654174168714147652730097629827788653117696393731750380095265328929002895521789037500080419449590421350300076029711644325961906831718723914310539369746217873042944822690941272521668909398143388997779022531594813488362306489250944106437389774171768258625710522367589391998746376593997240107073997637854498126376107449840563261607385264522681530120691340669703833569378942418692407782762275930804895683191903673282213555454075760918119450882251235315320745857707301545195481679668191393060787751378230730195603569464430621294396241675819005455392386277325736204829942389662250337640082296220236979717307528016115352348297658575237945700349888313859939034371791821609159419222163563147516808907858911524786532649170940274180969916858828984712454664205100656595284250039026226574121673665050796722566093840460743936493647656915999975372571433087534767694491845769867367408994027182921396721448880834977828859051287829105004801978715595784148973305027052044564383474274467523685879682066037743990223464395252140878667140282249292149092989701929818361306619654142315543213253969544710703914402292344736650447697352022735228037882481800808607615285676159554418131463348443407962490146)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [295009336624980509334481472,11463966088473102349352527312779592950884215470,6302292201365280735350265627733761229868663358045867354799,143238624261160819118761524424089113899422619151024,145065501307824447766516130464984467673992534829745,144700125898491722036965209256805468985469756385971,143603999670493544848312445632268256720727806978740,1176403965300683119397375554635258480443175671557958325,51628377713584379783989376022719530138644224678127179858881206,6302292201365280735350265627773394656595853089446406269623,51628377713584379783989384663188468798423942766290874173663928,5338586180155203251625685431542585904158110673758139927430645418994361,51628377713584379783989376022719530178543351842210393832991418,559523177866923638712473511445521566814702266949865293182375963324,2794064042660597805012978299390320331815838570373227790226109323304711441284213438,51628377713584379783989385992416484375872743924852438943115968,51628377713584379783989382004732437595162518091743977403460290,6302292201365280735350265627822917095641434181233725090499,51628377713584379783989376022719223129514481903819007291992772,51628377713584379783989376021421317283189631761563468962081477,1904750941246601896407638840922041912389551866985894465093021632626766874927573703,11463802732333459586393381665644801871952095944,422939670229683239190440968378118391232530658901142741836913781449,422939670229701207988945623817917648178942703775837543849898158829,297424236713100378507422446,310730685374631452892343023,3109834742898240070094595468018,310725224795960330580273908,93912720993790860323393437710323718908414497434388,680645826161727554313344698854611398044437,23042055367062242984571076682066710,769322778486994542032769849255073490477220195762350881,37930991825221014006563,295012731564574978445978404,4576211425201859367,11240936858418666293953748052032969633069509417,143572851384055723412567124454508997420,270824178864266266725853998,6302352075799429687597444137647855587604505553623376603951,2436561008569273250905637694257,93912720993790860323393448591098871431217687440178,93911739761016083249263579582004151559725887662915,93911739761016083249263579582004151528939562085188,93911739761016083249263579583037223284243290532677,93911739761016083249263579582004151568521980685126,30256281531265033841481,34093528557769791253322,32322316867520503622475,36749337333016076430156,36749391376205698673485,33797732176031713471310,31879811257309774588751,34093060229597429738320,276876482852898336198142801,379611415068972046080715602,2416692306967874087298039130963,93911471983276365545732485943673821361364811787092,2377078224825045939800417774421,2456306387339310277393961986902,93911471983273042313424325702892500198940942674775,2337507670063300966395765467992,3763492480381408760679576808281,93912854885394941284192937573463135263048634870618,769327164597761642843816756900313062553365605592476507,20203538195173783657722684865162076,664311607286418147382338440656557207497566,15603905024177148306162683666452298721802024501123387568326886901729495351979169950559,3367314185648776187850554518369,769328991251632067784753648098219015861568797228542848,93911471983273040771802724992341560022510018898817,73112570400034631041100810131044084611,2545510607487795849832716315524,769328991653214282017846841280992637012107654814378886,6302343096334306585050177152031062560970252033262236609415,769322778486972750002364504502992749677153729455467464,6302292201365280871478503224243321692763850917462400183241,6302325137401250415283891548610874443008911674540413299658,3464738239794464698488140783980483069024552262823400523465201194511309,625343360748342959562350570601023281079551451492028912013544139727,232516856212354298994679692877562539623230370983388325061267698653537598385151]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6174254836440804534587067621631924664830052960059005761045938261217614218651387612318797138691806508230743553690287780478510244557830045784835639402839007883695607497364495540599560978147042788837073456360774999985483043397347894118406307757894718488073056339399984651816480285345928167104473517634921955687918906895960870579515653206394200356277754958099955814435752071925189974306485397095756272665322957091884562202848282060702017177804796330567809928837846593747541362945361809616717093504153813689666033275076589876702520579192351759041866521072167183062430262990309401340045527911319484310815807271694087672380629615262737498822721736418520729399686862506031789181421010655303754568547703604045106477924771048805558284899211028612015601873797131061774459563264776766444680662664476661644382173666405423399350609669288720085443983282027389434479043702478410566196768105504931702344221952728706253644946475113159362427168621958910604142446317234465733515635370204917494492287885483938495452555589705057509361766601055435439539525039804741551115552474674512328136685195774131909613047303908617077816917161639337282463335546333090078249222432469580972804729646906387437228348155909764131251450027700927981085543160758787455295452493292683704184234399358579101572800427907030764833526050807209478615554594931142485305570560715374272964406809244366282764975041865916662753954518693137334776900068286570580814290286939705935189970090130295589016524859705213443603219976452697440489267635014382088391051411531764384627401680034668653260548202194246188596702758514786945196704133844352694507351461314156900682373238012464526576811851334517198063742609991740544065308009813416327028901611381315846286861985957837328499313322394873745278383905067564714905634354237828803996986417593754530927540811638010006026911866465693456608920625534016303791625491501257597186526990408348275571632670074778057597087263335271452116587132573747802439556678242999670327460901026653012420361255667840637943121120244156877622683119622273049633251894119800925384756338661499090891105000265548522805819522115885550002035978854174876053233409767146766126698710158838603907575147073525329348348436585425503602258315117386944833863939035106267745620154987606949473519037484380489657784092153432203428980806791863447029494207877216287973260925808085407299420647892789519651294856131353163676848139053386463622875893534651938476475269576848999418946719803158554596310850033324391476970361206940220846488622080340014123168565764126201203315226662162936597389765110394285892236612800149537534059338193575411842031896859860848792352316747959978919485094158527045119471313781934569349874412684275639808817474903017017384597176590799042605084250805540216877654415106095574819935293563560211318649511837203530452978750622531381493039640216160227082233447504495818612179357267219590882531125246651267173976850761770306119519257565463164993535461694872371928022813361103803192867241851730136580749584146465642871474813696845993839815289953918437583345243940550258038357431063000246783950341409948319787842456984432620886324)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2545505771784517391316017491025,2129490217410944005755097623635,422939670229683239190441039160840098695594357754875502877486263433,11463802732333134859835572607859861100869332188,310731275328139652614466781,85745509786488281267997203489847028964,188757596781148724917920911364494765287,11463802732333134988597053614818305572291095801,299838398282800382275398907,51628672060496801819981783664135506715154453364475034567585023,11463802732333135048025429055434246542497295616,11463835420045908599763620554443866147795905795,304684728399037254392524051,93911695159511727914738837841152377888542360743191,6302361055265489459556668103097356860596544522060656422170,93911471983273042313364900953786567185500540120347,1399405270611398341156145343757940864724253,298638475717465376836857119,93912810322016169318052119310758340159276607745458,93911471983273042313325275991754210451699703098805,310731275958672187750231483,93912230448195830842840309810472857652008381197757,769326433846942994009573722716676120961275669281123774,3773396000990839692658784972223,297428516934256602317958593,769328991251632067785889562080898501640649208665615810,6302292201365325483857935945780479578850430932988974476741,6302343096333369904751178029243979323109929047625672830406,769328991251632067786295279603658364128496693915823560,51628794645162966259721651745362631389963007307965557527686602,51628868255843895866802299010640777340034252996728991646363084,271416092150769481685256406887159288768890386464609455259488566336266405752270,2327229241405257032713767771141484836317639354371093408171056285127118615340821970,71783180135056067456534819369097539028,51628917244813909128104607161149813923971215700978109821627861,284080851911100940559709483377965338149172674698001430779905425616699507486166,232513542632641833057573100698491444399821111103392220448225022416803290820056,253228319048638126180440218127293558237,310727585979192969310383582,6302352075799429682152926266912831709266926573752266665439,3367343201196612523255367609826,93912364181867684239101102371094161179052231765475,93912230426417759035381694492308671510256576769508,28383230039961872292849316513684315171310065846454339303158514262914543091,93912230448199154399855202688895030398957536292341,769322778486978208479157683824117431447875500243561975,769328625876222735060565659342091506195109501002001914,2080058390325826637983610346104367606574587,28558900526093807769041019041918460,691534861984168728547976749431140664356351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8196700292239898179053911122560300326188105349096177813290816932183125549935193158665097789538713048872150831552662026037412573266756227818748581301063137642974674034679790475318868704351244231969242464448906636726758091209667612378831576170468723003611099000810373295404635146091920415831544911765763844798706608049185045163322428395963467318176515418070648525222438116016540903850130037453975924024113782384509743060742208212045897439001303667621792399969926819260034234482826798210659046782286004183643451760221533664720165719631129401773724929561880473307262209172887159560919513970222664409554504512219211854364800216504430871749761629543412782836413185835249522766020164703956784500314534604720187846602237842865200139586776445042282232036170360173060221957570248004273808404657188826026736172570349673357923637695900815524700834053813689672833684512245545135989874648886574491893083838423130509872207453128796099812475320243900779493808009561672819088722753093583624862524846855873426215608937613703901088121099316245725534478691257122990269046821672029295322491193661933362280795639648881728366802084019922647594249597283963682872684911941950180421587889919820935127452190455524376733222703689113905106573782887274899161222050380761745911424112496410526777471230225707640900794635001807567496656845044851859397903789773336633071935388227749725407532786736804616443560740206686229771000644465176324881403077742472740992410846185734259382428622732116861286315026889116397695031995374060090046014491440163953833167260115641663398785331871601612888039395652153567612713694951646201235108066397630757015172709970224918611982628770269553028169060375655691900729709494494833467841839562784542202195128210316311605687639759943847102320970332314892980066804953069537428763781300004639865033743639730014743887831633260202935367224294035964728925726269790085185305937585624634054442388759815424145143348668875834614895273794984576704871701110247051089774031058909794930283410844223182516401652377553686930839652428282595283605033534615131292888663446382152123777047643427688159627299730311125871275664698050504812242927145941242931668847173080188528847502484754394879704062050652026672017465391464103760887083518985139581705062504480108822365750898244658656196440143928526191053550480410365705817078833518799486543890592221046689046853183737618538068814260428756549068838250166610177128689781106985447676769673818470799334037446063453748286277944682707967740193455694363463991994431118365262820738582969363517499896350218308817659314604332253819706262092430833658622719497671979440749212264501743073424534203542021905649442086029726429037109405027396546024706534277874817871826019968034520752473810137358484532173824339936232862973366058481065797115883265153650945062227476179981893687142579819679008114012334059717353268008430725392306858811923440736477197176821467945551309148323736054810881970370026170456295732909714268391837728682964728106811077758972883700413259830392513337163980832223574561821621708980022495480032237809077062088)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [297423793991242603572080224,156672423411142340278623901330227941218298986244800196535590453018705989238806819296423556,6302292209038922758146013766743772361761423791394301554360,11463802745626226322050058001424459493816282842,15416493386689754228425211498802907,170825270790203095363177179216095096579,1399389981974259646996510980275797474553605,276876482798848541182439174,340167645135425972718001679241914320490819711960693275231445138168622409199367,769322779379057017081219224636374146493472606340656904,6302370034731549209734496866491061325266593045265402703625,93911695175865885372194730589344526575982524116749,11463802745626226322073027591997056068168855315,321258459658803450081233640039439797595926,5122812806428851244225923307589232862089638296033765519821598272433948,11463851756923402021319569021288720471854559006,4583613873085838448332583005810719982647242724348788813249471301955359,93912497986352834345135691186312283618487832293154,1350381342929864996334109636976813078949668,93911695159511728320416762239482791430740711714600,11151712112845665367448994356736367393067904812,51628377713584379783989376022719649026833081060901961424580397,6302343099257979050871257391878721002321853536370347880238,11463802745626226361689530390171402236788879155,1904750941246601896407638840922041912567985051164061032771286695746579414633066304,10170359506165330506178588286799057626336309063,83315585074506388480140939614575817447301956218701,51628794669119536124859341069725471451971496840464286487031631,2387028893689268060276178300753,85080896432379053391773967959612075860,30506843781227763893624137462001542,6302292201365503895268695333041542714843679101917679202284,93911471983275701012884054657746141991149715992559,769322778486972747343908512907770609980398025541890032,170826000956948826823312441317141393393,8073730097389692941428952192187513821182504949,12550309141857295571048359751823398971825355420241731565519898529112701508496026981688282891333629,19064343275811401848991170298213503891425564781799798723846051180823580717535763804159]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 33783961856741265157722888456522932560905113370085853346426139881690782601779788945947512547636052054535094509406419519947939300542988202110715799859948848512869515037409891868034947674593377647474001854084279348144175760869357636416101795297041636457194450013709357257890815320089346519889321264588716641774647233556040420530134547283886149421381085710685698563411441087655308398072250469420702524278312103808488967418998952864126588773575274385231085338893668846770406513327591607092315353293675242549903846849505089451435942357299431409091994772127476007760844223024525537271057929508380648058854865243265702989031743841685394453483206243913151616589365493033749586568134675135240639738727839012231641381204881296451238656687636007269613874902556133471843888589881448128907073541591309603239882974240269191548134374749804698271059929335421093878921046191950676869997944936300697686791466733005928059867010245655677534584879651923709175476317410249443039762648777050319357973116773796829314356277547758946384825871922236957346515742769651738741352649473294637047913037213476413811120631322314562654568727257353553159896229914936806736710820204845734348652623677362762505768553573273756236248086361831889113721898993502400283415125239904133866799316269817764938361868303826387410439725808836143415240592793549089087625831465300676938930969500008187679833755085405711115825002849510477961785451785576506542492386256657996069434049141057989974109278861788024667010905627394902317309334372111983107451772079923241384352989151621480700248041774825845798176144862716125889907948354413347855323264746014807940334342608832028478551561561951706072431964716331152951871623161416607579632772701608511145531405904252935591260327750499134592301413145923518692356341522446775512834023078086194893357965279327632763396652124844560835279430304301812456145498919152665777847957952417575046814657829285283521019631799432190456354432547724787811647123033708696485425869822161703115379009965215330813149107574307690074955330927808873967463344390169059873413089082390333078148837875445936905180540589686216736198767426740178597066379256880721115194853935443452546206369684279967487024449940129236946295928470662328947810265094704235209992718185156016377974300185404485017451783246666079128050358363541111827735518111189764348331931677703244158985790986617631879103151301377750483651388137477936101880224436184565264985089011929187933451336983081769970921458433978462027069218201265608010963191987806171350359710389576696037124152429612203184685681439444734097943132874156036315068145080669489318698192843111930381220096043388126653932749804840716091866291301737950841464081790642867821677577353162188221939488926290530845529904082669421668247912167061041958266701431646886368411228794690239750842804441609352102504249356004046165311760635348896394298356538882064361528881943156815155326374051969801031858901741974786772333082149512308981744753629814039912159295611629)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3464721778521565095448093082079368261583172880353065722159916886438047,51628966284663543328476755380449455667386100818880210236551678,170826000956948826823312441317141393919]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12884359037476608888550592110351228361879263709876643568404064189758356059792176152242746055268325910284119915685957877703173068629301832048139681392219167707994703848732470082144704460282450625216436651300930571768595314416918981143800631664372731131586391831599517655286122347055948349464489774336491493940823190021942414539540107951401727299930281525480728553636469146595370384871288190007097178604874306828345830466432039800654584776687875828615441163512599599263149114178709518558739459023562574407426499128183153325306038149147838437408400887083274238824191217525254382291694385686746067882643001893251834808155981739122897116446208872788150724433596767145812156564281626089132327444433818718392257163278879842425674280609052670299076031302007905119511293943101006771117971040535904279921234211081480671757677680764471911888258076185316474499050344147735411047713807649465859651176879933935597888620549336177526285817232919805145773454309511843751867836964527325372454754218434717719826428117164058119337353743714208312004234030311529687871252513346011539800840777594052761983867773233493280351103475549808460559206458419318396618165529018970631037936211814264331473289784886041567771153860559738805446072662578155842103085736415028993119253034771330757346641814060149498595820984934229299198213432329107815425713791950599763241759401013314608233512596372635817946040404846654468083924497405927830340541124351250918173384633767899490279740312690824506989886402943189145596259695169204873603553013887789031087335071925986347297642711135039053538904750165013266740471746856390702563462239675285528414298894732828892668468571505488110941167297956869265361786513854372389922293716003717224921983928603231340469771487709746501867317354125160931613179882605161708456234855987189702182530550551363865058365877913977835733566358656901433798864533516110552952822579691951698442702007097320346638060942291424129940748301891672008345363138369276555392973822333019490917806128288426260473472681066796765846743023805086490775694236404412988699412596400579908796050628786102224341590505179958656633931686593012842746401885555901132747820741484153621140792157612076906769898517243993247577672365959226282896142719292860539892860982326658477478485709120891294415752442169351015813573576653755167101345547794843640016095762972963064360142790639733626381455993009021073139762502154250110472058667186039210682620101646575302651733016756635621911893509949339014519420368101021267423184726139301440965330056045989681781818177616192867336654434561782875794892307994291399495196872618765400402810023705136362359671552299878669768656861313328907519941890516746625257911971451050445353638761608637818471528046990144705258330229646350347250785788094348817073104)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911695159511728239287123824876109734951706571268,170826487734779314463402616051172258318,170826000956948826823312441317141393935,93911605956530934116784644486592776234159593370134,6302292201365503911602913721612705434173326276349478187544,51628377713584379783989376023125297232206364574512476908368691,1911609144309518004045992211253,170826325475502485250039224473161970486,769327895660834317822164830042835241968082672189846327,11463873534994884961381228758748079067638412088,1399389981974259644578659341002542553641785,11463802732333135008404093800608398830059533114,1399389981974259644581463300235117993800507,1399389981974259644580577856519579935322941,6302328130556603658086026130409804153023349520076413219647,769331549281079597140248178189290546043490851162960704,769327164597772552484458321558752182933813291443172161,11463802732333135038098938264576285332295267138,769324241371310745675367954252625113457272588252623683,11463873531671328194088451436398386682906686276,6302292201365325483859265741733263088242529908616695788357,93911471983273042313434230431689826950406706180934,769322778843839132981260506601764904992707125416964935,11463851753599520735473133272212244931102257994,93911471983273041907716706462901519402514267910990,11463851756923402229305586945464089202124272465,6302307178470156852663175346770075304060345065519124722518,310727585979201765403407197,499305107032317927720137569,3109858921414632362676747088738,769322778486999989209258845018252031137852564115436388,33832327020620519869034866661995365,11463955199437360879293891190940987860850783078,11463802732333135048009712577003346602575410023,6302292201365503895268695333021728420217347327189077865321,11463802732333459586386129586466639993667990381,769330818128716849686908404233005457831501644867187566,6302292201365414692287900723820658850198635042220319093631,51628524925955081772888096604800885107906495828309251309843328,1399409922909314251626257778818475328418689,51628377773456622884736783852907949840674072292787726132589452,769322778486972754655392745639704951384868309291119501,170823972408967238670748769634863428494,11463802732333134929172304508885217348991464342,3783443383625320961893233275799,422941278050567669917937553479039293081624246827651418799937598361,430395450176852902573912990,6302292201365414686838730068213624599837769157460438201251,769322778486972759308015190015819089454200782161621924,30993978218240397690968363106186149,11463960643955231614337113817301360277542548390,2297893583640413864838887125928,43843357516592182742881017330310357424322772929113110567387554954733335470,769324606746856208629939295406780493877675621625770927,310727585979195169676211121,93912498051697018896548368100528893249391351706547,24340525677776051972138759445066676,1399389981974299265913914166850254991406011,11463955199437360879291472896057500884990047164,310722420656673946104116157,422939670229683240286701224082690458689157124790569106058475647964,769330087645637808339237757317453956487385507052532707,1399389981974259634907695560076649773544443,11463802732333134830125011664632388138019599359]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9742162718082660000824978586346255246671204144002585651645596352544320526057253184267623714978061318729542543749618085063069328076725849850394208022671915698975134894714646142234785981279248386975508478017277447069095566066237109759838182432789690419912489205954351900770909341877014596038683939603647420145297613902779402427752373426590107525954426490357755448497897048305489612061400056899352755882727810751618473391652418520047659112253238331369218880255160289033978136139693694862801876774733585774391872544859862010643398790145614359735173025525055249753396192173431086437874815524624212190366339296578498635485786365149551392215241486569225262685744487895060136988777486890526395517924693228052203257147320876321550152664066472649916027735588509657887635393936089723282890222714699556836640912224556279704766748615340784060599578438917652649380541771025872080937723775277681878941690816367890202569903102755926382247012806491957930694967798685215870961009945388079777380574334004146839548082694534541072232173320097831884486479795216772240044912347085815466387905542630553679000376639520380735886223459628941101104534837051658738910292608781052922536715168694951195507343445085914468491118370788510152494947325651154282895283787038870614699400127157568344578128885674853761612689335564859187711692565669954975508077222272702020734373229637024582976167761973947994199182284819651475951683996508984251907682737835709535304638459198000413192390323228660016632489315859499522655120502210237958819360290074365477516484973423451719588848880145589539203078510204100219462727591689315436099652437892836195064007027334561536563236368344920973170871294476316200158034585562333054265912928942074131634663830787996422553889486597620344325437205303738874112965900280198908890595101074922561876015607068413879849789597435963387278400765836089710921478097093791945084230610333673384910077534892674873297133553799281889069597848071985250642897864085752661398718393142644646169895567069641283386014274091824911503576095697826108545681074598414710031179309501844802819885580004835622201240704226937777791676994294669361485931640445787162366253349045249022293758122881828191493966335388332744147417719949154232495251920611776375722450641470671925228349320451207755317960155195468528439893681733517293722393664466620220517532640474794254560488464463898334896883517720366941450327537327758230545267255428637766711880504872165814981452417718339958720112669809013402713899475577056336656247054854687711768648617909762237926370332792098059440693460285710064196490055790265990227420769222177633352942636889930798024342694644751600614279278275130328130983750222603145036179509611599154970437200175625934162347802852041751571340495305678382260556009480372827429981247286848420267391153514880868222429061516178918880457594395381688914308839298831090400248791783533845908562653738540370380606861418666404606885755031710085541509624686532324719241676891719417639172016901206696073262259598331107414260879871813712277889170941334929107220002988007414195732478675799385928586928611036677051149207711479994264891483232336943522745640530283114842105)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93911695159524356392015005073371976374224741348393,7493834480366323919150116568642600785157207088,51629064376362107955760973636823144225087456406267267657643065,2592644653519338402812093773435289027026903607435257936120809888874856090700419501852829857619058663438430792777195893832,11463802748949296341248296068781048547876942921,1399389981974259640951881882226840856835146,11463802732333378456724743323122882401298691148,93911471983273041745328671776063897065434077869133,93911471983273041745328671776063896992863356859470,93911471983276365870270855105800147341682146948175,93911471983275700931734600738849511154469102335056,93911471983273041258550841288423806888498070565969,3464764572287515915215705413749119300294939729858009615595420702618707,769322778486989098179675381325763724597599515736192085,769322778486989097514493416527565177154609131025773654,1143479257485497094687876147901605191909232620973470807,170823972408967238670748738832431002716,769322778486999986550640534750469038604569088162673758,11463829975526334013583644761110935609787692127,11463927976849629896050532542927143016389555296,31436639010990706177121,11463802732333134929168677731426373461467346019,93911472021391314278804253737888176180787741865060,93911650558021331178030927558029321530882605331557,93911471983273041339680479705687360200239931110502,93911739761015418067259180602744973574477893481575,30911660040112826115123107255891049,6302292208673904160734470603901131308412529830322832553066,1399405270611329004420702615493764347212907,1399389981974338879994728523058713577796716,170823972408967238670748769634863428717,11463802732333459586393381222868894310324647023,259947536287028077535212656,11463802732333459586393382403514564820334163057,11463802732333134800410820107167355388567204979,11463802732333134800410817892675352220363371636,11463802732333134800410817892603279226987983989,11463802732333134800410820107167355390446417014,11463802732333134800410820107167430166900782199,11463802732333134800410817893287826371422106744,7013468917780794388593810432961940618190788564043803604089,7013468917780794388593810432961940618190788564043803866234,7013468917780794388593810432961940618190788564042729862267,11463802732333134800410817892477167439083713661,11463802732333134800410820107167425766706787454,11463802732333134800410817893179739979291407487,11463802732333134800410817892477127859349599360,422939670229683239190441050055857771854272923372260153765168952449,51628377713584379783989385993471268737063764710092048811603075,51628377713584379783989385993471268737063765124427614724437125,6302292201365280735350266844866535771734753819987919123590,1143479256414892538456082942726245236489264577696642183,422939670229683239190441050055857771854272923372260153765168854152,7700026920088712597138349901254046657202560477265394250889,57655204629992641415803240329665263960791225851468615978497162,3464721778521565095448093126680859323988623461640535958742678400578700,7700026920088712597138349901273853697388260562316517356685,939944692393641674455364978164701760079646924982891663,422939670229683239190440968379445185071739072982749043401008526482,28383054780554646248390750357859386947903950996587045143855691944986850454,232513542632641833057573100698491444405271612690925419039463707976877369898135,6302292211231888946891706934816812896509253693068036158625,769322778486994542697546175769556497722776431615423657,93911695159525022466445426616994055884283370419373,60668213462978248182444419251506701205588374703145378374005939,232513542632641833057573100698491444399821111103412028698812750071722280924460,373638795930587686060891480755364343423527252650726977380736078355730759857495,20852535694453565418496679768372569,1399389981974259634907252784085509155992964,769322778487010878909938910731824512453522243978671495,93911471983273041339769615016474030102231641372040,60668213462978248182444419251506225824523293015175181818705290,1399389981974328976476332755502749334517188,11463933421365877939258825902997634071676990918,11463802732333135038098938264612303120239310279,11463802732333134929160214807372738137401767395,11463802732333134929160214807444795731439695352,3464721778521638736056923939621562467063326337294998612421941763945983]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 543465991212727970409044116080566397604425349420369720184283109038740121337920932713624527681779696172072148635243743470929969616770850625155483056845831295769160469321123451407261252470812041275030276648324082452960032227828399134996455063316273844384549836566482755592229907480407367554204211893686173545398957947568517132288163867358540342033899322437662132362565715910110216328315921380132858856008419948947439075126005467032742329924976576607098922564614237730101597765931837586279067661425450147441442360303006244069908401719167519342807108594522097518752061165691851215486102419853251598509536128388512298626185506947024161214313628368999077315175735453964436795004032866949120372437368122001137223208734039064424639431051624442044335767060870781182551265908935395642092464506200869584706464817451336586339133691973447192333737694899963394869878372414388723925524561346819008539186624894731278902281026635522065773828924337342443714194672970854083420685832595614265908759739444309257529722977488100650819463241024051254176552317161684078329306406854517442027825607443983884044070130128910675269270773046218608631452471338337044668256077713337760607380108868982802388901556512007530868877635353620699330263131509939605870265271823348349426946041748397360986399570626258119733943665858613398269824556872716310930806445192352262228945560161720732697429824474524315380593509825652537692188967330662485436597676892078278966516572008858232542003705026282329717566516676540154328012094971846841643804999884249523125603288401923324350012986289511897574674224751181631679440975982088897775297116682514894974965436220696330738360460025072168241658339658333032068173994100879172168218136672680474828453137647031485625087220365800815952381844053486579119985068905029668528820877312805403674234467266549265719943451746171450478567004156838875238236931498344250352569313453421588880281906447199060241798973642036319839829170175898382681195685941028714217480741335607717331943908308086002945345584450590795550358204993247916631574456168130022967896946122031813343949147911732382981308800594736282417859395631920967385656004507372023677768718258969555497731094640741921811003764237830476663013241346346607305370482411888300266724802056535938147946071466209932976187129205592575028869560323395919880219691948401434192431836233313336294627502590553556980243460539995173915687889474799802835681051311365401641478618607423041951219173240307431004078857097539402053833003716411591072717702582226624112166220102692105051495919893393646866676667378110499058968787860644802305182197563254617853879877814336773992666219418920509714810617940551068428506970441379783476028665823398465688405566409571540296952574256531686524611402080242013666611385554317847749460855665341594280844564895922105786974703485360741436670152358668914272409948303364954941648131985922344932584353400141944482867576873547489333328123809530579573709747057723388980271491668686953507350007015429755012336667429694014638035978453043805934520306561363297832394406512037107178259859318492104378986578101143742597164739996717110061849642933319076305661017685981238084774063065215666218520563260391823558220398866031334237230267354637143773)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11463802732333459586393381222868810731334546957,170823972408967238670748738832430970823,170823972408967238670748738844242884552,1399389981974259619190773668515278692333566,170823972408967238670748738844242884607]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 490432297879666224089742250270685386765116164035498477849826930386269325315345668808457311818851673718188269902303582890906570879060170663426093280018468576121012099673736193728953109289047115755119511341321264051698458957423629425900401459347824604766781673600583800626017911878808917303985776977499505296692575651324410122304761707333810544326535759237997624409710023673631524475507643247050933897712173052014213123887787370940300856094571902102240753328688636987063687712703777889112500028056772914124646720984602085189399962254493367597082332613259227909638770131448652687873877931492827226480116404149022954340038191453561840988754139188392731598100393882648576622131550855930569002506367062338537141876464740642356874606492443932465950490870322128429238000961994510123435224005622413213158245693110086374663671328507158370233906288731354263009180032468622400248443939689546704552354639146522285285435828313653150593823917999598941226265155065754256732037122532116122023115531158634366188522956019975799846711894299578467033174951871556544307201780937988867794017351419807576668686797532638233386860524823170552436069468485961091173342162097195426344479495174173239714010437566361451538057900181369645549714700035331505754377885020507253515352796580633314121988449060243371687501945859314386451394220470295953264220604797440091071043588575742396539838395642547162914321081797666710668917392210897181729176257939731333382203807698959185318699803421238669949839281305938060726753403709691002920823560890696854759210417225252731075623328652930704034297917828599360159467908572062752664389930852587208455142718337429517473941046126521625051746549547871173850311684401487335842961973443651547417910686764674697471071501765636782544729368260109179517600885514751749574440721617482653839138346624896194028934078878461640536208651266931628482910149475101679582719755968075387806258257073662639668520525754624576320794139520436880682809910614043923030978348453532033605436880866788345316468434137507382901721342721353741723450168999300404343070792289820591093052603141924580607277962121794702686258585904264080405538411243761286741751130902549479123888293700984528445187781537949502802342303930882983834380274869606899318428400888280134497384113851015289051107931715253900097066103665186635872563814311799657855837061125453570305182886222658100138070095012784198648446349988763255383306221495002875553154403659414368709816883177238385321969969659165190868418178621472008699680923744795863138602736218095763893202722821720224361486476978529513281615470510148955784005629673172087098583556646593648756253459881411003252559738779410473698210447593213739688862929542930488623669733924883075230717239891204529994111225874421845229685492416628)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20852535694454008626800383158270094]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 143 s20 14336 (Replay.Compact.unpack 143 14336 570431259936317181686126624555541767527550826378626242633349897045217254745265101385974574466022569270603009852907721920951787974687919545440652810070965869546685643207578568053893299281620259094678880627906946119106780342978965128462477257759032248412071382133392859933225722920954398038448940872173161758712846458527710125974249098658273439734510930170168150791477268241397501010924527904645042219339219027452448144480908005113462131519032857949293456366445154007621604872096276420981839183978426017681333641237111560453793891349668546992466287079007774964620281733786171464297830055150020405769177225865188991008217293789740356183523687555358164073132919420432813691780933419486553076950616422896473369521384700919766342634463672057266019836454984179667636048052334275813476791077216904154324488907559579738384173498782)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526859073247245881265972879931283862931757397982750921719808 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14478
  rw [show get s21 14478 = 231584178501592337526859073247245881265972879931283862931757397982750921719808 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have bit7 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526859073247245881265972879931283862931757397982750921719808 : Nat).testBit i → i=52 ∨ i=112 ∨ i=153 ∨ i=156 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526859073247245881265972879931283862931757397982750921719808 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526859073247245881265972879931283862931757397982750921719808 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526859073247245881265972879931283862931757397982750921719808 : Nat).testBit i.val → i.val=52 ∨ i.val=112 ∨ i.val=153 ∨ i.val=156 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
