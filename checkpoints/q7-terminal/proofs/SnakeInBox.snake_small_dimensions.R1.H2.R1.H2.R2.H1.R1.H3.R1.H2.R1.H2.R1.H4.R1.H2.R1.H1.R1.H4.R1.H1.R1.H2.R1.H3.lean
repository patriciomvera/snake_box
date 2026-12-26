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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 92918464454789)) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892)) (.fork (leaf 7379454317793297612932) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 24740957888517))) (.fork (.fork (leaf 42334217674757) (leaf 86321394720901)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (leaf 25840603766799))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 6493974569610265067656)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 46731190542357))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 47830836371475) (leaf 84023517546408279781031942)) (.fork (leaf 100615985488019) (leaf 118209782145171))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 1269787) (leaf 32437673615379)))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120409073885339))))) (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))) (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52228882915351) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 88521357615255) (leaf 88521357582479))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218043535))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 53328528777241) (leaf 53328528744465)) (.fork (leaf 88521357631633) (leaf 106113677910173))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1335331) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528357404677))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 25841275035683) (leaf 56627600613411)) (.fork (leaf 56628003282983) (leaf 96218610196643))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 1384489))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 32438613270563) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 96218878664867))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 33538393350181))) (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130304812884139))) (.fork (.fork (leaf 130304007577765) (leaf 103915460010125)) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 97318524510375) (leaf 131403384971431))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 26941189333009))) (.fork (.fork (leaf 26941055115281) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 1466419) (leaf 63225878437923))))) (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (.fork (leaf 1515577) (leaf 66524279021593)) (.fork (leaf 94300641436780481776877608) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (.fork (leaf 1531963) (leaf 33539064422427)) (.fork (leaf 32439015923739) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 68723570860077) (leaf 95507501207548606221221916)) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 103916399665325) (leaf 103916399665309))) (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021037) (leaf 139100906021021))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472861) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 106115691405495) (leaf 106115691405487))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 141300197744829)) (.fork (leaf 141300197744817) (leaf 141300197744801))) (.fork (.fork (leaf 141300197728433) (leaf 141300197695665)) (.fork (leaf 141300197695649) (leaf 141300197630113)))) (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (.fork (leaf 55531042021381) (leaf 125908377215173)) (.fork (leaf 125908377247941) (leaf 125908377182341))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670172895966150788) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 114912455614601)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 59928820162635)) (.fork (leaf 59929625469003) (leaf 121509793849541))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 131405532717255)))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395921) (leaf 53331750363153))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132505178579089) (leaf 132505178546321))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906933904) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 51132995625029)))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))) (.fork (.fork (leaf 9150593986187708924056) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 140202699612319))) (.fork (.fork (leaf 9371954918371161194702) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100089443) (leaf 133606166798563))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 1876069) (leaf 59930162520133))) (.fork (.fork (leaf 59930430971973) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904)) (.fork (leaf 9150666052578913616040) (leaf 61030211084363))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821)))) (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 132507192090855)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363537)) (.fork (leaf 141303419347177) (leaf 141303419347153))) (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 141303419314353) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 136905775538359)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852565098911132447113276) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 141304358887647))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841377))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70926889590881)) (.fork (leaf 141304359002305) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3358995)))) (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3277083))))) (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3522847)) (.fork (leaf 3424547) (leaf 3457315))) (.fork (.fork (leaf 3408169) (leaf 3457321)) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3457327)) (.fork (leaf 3178809) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (leaf 3195197))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3178833))))) (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490135) (leaf 3359067))) (.fork (.fork (leaf 3490139) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3375457)))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3359079))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3391851) (leaf 3457387))) (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3285391) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 9663807495))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))))) (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 98965710602256)) (.fork (leaf 9664323600) (leaf 13892714512)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 98966650126366))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 102265856147496)) (.fork (leaf 11274936360) (leaf 13892911144))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996)))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266661453876))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))))) (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 2 (by decide)),(m.bitC 16 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 29 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,50583172648982,59379802542103,332092513292312,340888606314521,340889143185434,367281180872731,376077273894940,499222576205853,376077810765854,27651248159,19596021792,23354118177,27649085474,55572729892,57720213541,62015180838,53959954471,57720410152,62015377449,62015639594,57718050859,62013018156,230921334984750,477242008440879,442056560644145,459649820430386,477242006474803,512426378563636,398961164933269543421546550,55572860983,63089053752,55033827385,63089119290,63089512507,63086891068,34536232497912903700542,178141555494975,239715280654400,239718501879873,486039175204930,450852653797443,521227842523204,486039173369925,521223545458758,21745864776,25503961162,29798928460,21206896718,56109797456,64162861138,55570829396,477245765029973,472846644777046,490439904563287,543216462696536,208931637792858,490441517404251,244119770468444,230925091967069,244119231500382,525629111111775,543221297156192,512434432610401,525628572143714,244120844341347,521231599505508,525629646016613,516831405510758,552017925083239,31947657320,33021399145,31410196586,31409672299,31947067502,31946543215,31945494640,33020809329,33020285042,33019236467,26577834100,26576785525,22281818230,66311590007,67385331832,65774129273,65773604986,65772556411,67385397372,66311000189,66310475902,66309427327,67384742016,67384217729,67383169154,60941766787,60940718212,56645750917,302267762492004626020765830,274910391472263,266113224183944,266113223659657,274909317206154,274909316681867,257312835670156,547622563254414,556418656276623,538822176313488,538822175264913,538817880297618,279308438048915,266113761120404,266113760596117,279307900653718,279307900129431,547623100190872,560817239724185,543220758712474,543216463745179,279309511921820,274910927491229,274910926442654,279308974526623,279308972953760,556420267085985,560818314645666,560818313597091,552017925607588,552013630640293,218839483159155665702949032,4107749085576597674,379611858025047785011482796,2317670402008590994683928187055,3723878398533908715133967536305,290175846595386509626740915,33946116849130403926198,295012731564574974149791928,2525699939344351588941450088634,218841106616742743149580477,2476109802223759500190707257534,2476109802223759511185823535296,27451673835331179581635,30506011840789485172599468301488324,311907879299243541086212294,23909610725211147210951,2416152777,4026765515,6174249164,10469216461,36780085455,38390698193,40538181843,44833149141,3490025687,7248122073,11543089371,37853958365,38390829279,41612054753,45907022051,129756063437028,129756062912741,402469848453350,411265941475559,398071264547048,398071264022761,411266478346474,402469311058155,402469310533868,411265404080365,411265403556078,33650536567599693697263,33650680691583862575344,394124871286943072905269489,33945864629959086248178,191337842970867,200133935993076,186939257491701,472847183614198,481643276636407,468448598135032,226526510551289,235322603573498,222127925072123,235323140444412,508035851194621,503637265715454,2337514919485463383937099796738,110874169604,379619974628471217820340486,257527913381994995692802312,276870726549865660946780426,111947911435,110876397836,114094936333,473913975381508598435877134,494455678061052546466844944,158197117715687752731464747466059223315,295012731600610359648588053,2060145022143449308805405741334,2337464144601039569515252420887,2416744296976998214624686018841,291385511383846930658562331,2387025268239992790898769662237,102823137569,85080896402689045516132031130746425638,2416750342639168027681126224168,102286266665,113023684906,2436495720376259463441191375148,297423793991242605182685485,28042366043830084112687,83086161844304760700203810415336296757,478750269027835068952154422,484784271504135513069195576,102285480250,28485177916405778813244,28485177916386451001665,28485177916386449789250,28485177916388061876550,308304126367774272855937351,2525627403204806843238224007496,113022505289,27747218134252147839307,3783299521305122794240196153676,470287788290532664729211216,1938474340153056681989179226570437772317011,67797605706495997883648211980384342359,4139789973480088190715560038744,102283776345,680645826161727554313344698854611398824283,233348806621753069284561245,28485214002356463538530,302266581756288517379789155,3723877189608053071708579172709,70456386216624327301416111297609929062,102823268711,461828407236833154376339817,10304702164991478401066422056653164,111948763501,37192869928888724754799,10304702166201142054406405964435828,111950074229,3793203041324257920268678074743,3114405128039840069431222103349167366799976366314042495365,3525797111177821447951515521414,1911609144309572040648746340743,301050276302176920407773578,114095001995,37339687195366940021133,284125610047548079492993423,3723878399419406515654096589200,308304126367774272855413137,2079960525695456527984223687058,302259054529800367040696723,34536232493505190302101,297430878405763610013012374,302259202175839138057359768,114094805401,101209903514,3733752895034952956849879781787,295011697718145550341771676,3733781915305984538622387294621,691534197451538212190534726467527252087200,36602664210315653419426,85080896432399607344424866670119424420,308312391481982579375968678,301058836456195225305223591,70456386216624323759461067773664432555,115170382252,2436495720376259463445487063469,297423351269384840449135023,461828554846790351815905713,3367340786149004507199608328626,30992789678531565930422283925426611,3783298311641415349487571767732,479948568225676996370370998,250273620792726850219020730,297423793991242607867564476,31289407204406810546621,479958604479581744309408191,70457359891139638563532955323616924098,115168022979,30506001937269170763452083643093444,2832560357779561272978568679880,25475914766627096899847914417197513,696982703574227489305465605738508566008266,308312981777792938081489355,1911609144309572047243131654604,302259497341767518455140813,250276129856216231750963665,3733752895034952956850416652754,2416735828444972180940004954579,19797899912666431536179420566294996,295005647204108173386584533,3733780710070000138491606798806,37635771961429442105816,201914964208226052352381401,253228318989209752806616308309103350240,30551285376239678165474,1257898213499594034883698889189,195868859424670205243167206,206750667648838345966162409,162182611202807725444885243874862666234,15603942084883814427673219824313645472774015180456051625601027322781302999711785128447]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1215101593910016855703524025266291716161794943953614131266878092857787200570886401806639832087445695994443841322951748105007320187603004139045211715917270887849463537690654152624567006780828351048226356112101193885984430486527470108960751109882801954088237000851906716221940236800565875776019138553149085947327995953285697019144471052908081841037138793088151480674381849347939629793863973271576594243608516544375818880985721486667855408289874642264782401992713903748025915353214847512847524590437575855980172060274506980866187782255258395931120218790583159464485984343851977707926236965042283629280991025367687626879458128390700641023039729083634318299658674373592381940262415791942870524184462424860261707454335220893478846024462571369866959313835102025274591865988355703058402544955755343499455202098889713301627230090683752865260921254897852874528305593236049118345734513347590590172991954638723595237941177454246245820960687581702811724235734574965144584463152134903547943799014675038521789558599743499724927299645696404878242556740176212425310245964411246371278534838820490163653907803834433001008678694480002455703773874989724835364029922275732054703298194285956374540099513723826690324203432105358493322930965157479367409263355875767546665842968991604186912627200930622069709508778044910121574851558872036237879053885689446507065893418846986491310512592415500510816215171131996724638864705349905568996458352448180560919544964766385020436771235018537743941895313443610285307707275321027674749015180620994486604822218811803096283494646807285848916838339866077422406390489652045399573115277961732406948934485404124508641794135391530377183870115777545985968442050282477511930661507060042495907388610087995786053881540412450007120813636792023436082115311981052265504605232081100639891423914733148617368979221584506152795160736580989933070232773119300070062024145174030724758319214542555649060441263747651992787845874121057715342268079824393203476896588728607956694902907818177163330354190627677047655078870012119383500034349994532877958440727859950559210536504912039397755984652066870526902243759597722379371829010599991427637783647736948567825803387064269532200192406720006243938932028255945563089459225032083860886209223390375919966339752541664117209158056506418283581224812516386951125645665747485392598541567935602650111103862784027862037163210411228743247128573338919352325445219332915708479962167589781858797916193239021654229559286229810962389354095254841016452935218423665582145125232701685196138251940970886192714525817708626826423187681287074955240365063593037257723934834760362341757126140858439017959081702293036006815267331788873459094270358861808856411096085683355788151260077187789987285669217086570626866424636303173999793799333417657457397495483185410590714582896424024701725527345647569839120352621882036183794962439931950877186178722584644313736736158813049833314654387843514819882902400190730335691198942834421136393650561641239926139184658143020944187295081602824712691152189110508448581852977041062373677108071679065847825050366017261315201243413149036160247098212930939701878253081417313981407269419697763726291439202485000078050952112889362799754963141293925791241757056147140102312159640331571455492671130548545546854757867106486855782290415091179285208442610132970159107683272720076226875698469677847754894807362814714334051478377945837326401893926113950913656719467017171703389599742029404077409911165160883190336176924785985761392561904597503308629252862403204693197039435060015707641880657814011344425252573732096645649129595809557464430765435192089947845644762059132530392814003702666985872046511880638076166877747044649447006112375355546881920951376722185265876190330384103165384661827118971799239111042048016748345423898601201778988504932597799418969077383887257723729173977154895937057176567874171048889840981795325649191095319971477652218661154488709581732565535942047080809170859542483358538528337157883215890523251319586488250327791386577183824851515648661634017208328860034594151892939495537288298819842351002273778213647713015846023382612751582089548441706600641910586278568944399757425364887277376119467147266)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723877189608053071699988222539,27585315141253940271372237661835853,101209379406,276871759909884336914338385,3723878398533908688737902826072,116242879067,295006385145928715806052988,1911606725867618993227567108761,1911609144309554043844301951754,30586745259800272914017127693325091,3733780710070000138483015848835,296214868243694372581610373,2416692306967892101700038824838,3763492480676610742045980365703,2416716485631858351272060949389,2436495720376259463445486867342,696982703574088768684406086027454928884632,680641837828544599656069614922436250604441,170823972547628616313476341405218116508,30506011840789780536692826153063325,1911609144309572047242594390942,3367345621852282965716307153823,3783299521305122734857977959328,36749283285420354081701,3109780340941191465814249509799,111947453352,36749337333016075899819,305885979580639835958940588,113020539821,302259497341767517918794670,2476107384224474260752938898351,302259202175810550217937841,28558900526089675536221329599468466,241814238730091270764696499,461828554846790343225611188,37339633152170875229110,24015571418791378817272311907095480,3723878399419406482655862363065,2436488466673677744486849549242,2416686261748444168401519416252,116241765309,30506011840787714231125196656087998,51628917295706320526083536130393539036243314173474905932829633,34831632655246777521091,25475944477188039748974511996179396,111949288389,2466271563903663596975080739782,2416744296976998197031158059975,2436545287220325404174139560904,84416120145519756447639098199015986122,30830530401702795198825277953577931,489630011036498777707058125,3723878399124258614864468775888,32470161148251430589394,30992789678531565876407674893997011,454574999821002989960434645,3783299521304906568672933286870,5709682307680071592390374242083761383137514455,116241961944,299849025120701883803276249,277154422952952319776017004200585204702,250569863037254002317940862994978313183,36749391385007697302504,696981374021574484519590694426090201551851,19959772940113096557003625862894573,23909826915584906826735,297423793991242611088888816,33649779844097590301682,35420667275173707650036,36601258895891119215606,23909718829193849738232,2476109802223759500190170059769,2505820363166608626787749041146,305885979580635431469421565,680641837828544597238070203575607013544959]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2900500730660474025028386411112780259025979192857772951697856550391831580817853411943301601023970840985681544907263601866263510161460205393457512073871685310398771064509706274245549565760190110306556348567033175598978391404385001267212683477966956277758287290481346523881278515856624551544301131747266810697219058464619399373346370249079876572080104992973085247546558131519027629553645730649739787398731578282221882975537442537071451014703238981196017857910929113212616644627646582893907397422005404146801349156198919931299357973538931903897683289644712541450408665040880910202624838368430041649793905416268760755031338839371486415179381618915136276631633121207706821705944012868343616563414271387443206965256737010046646235224953690967139858950340517861642392094396903899046160180870861498879831570682794619474657898200313551632782432810058127237422707718430173014886710111875172681819149368651784874516097699542030687542545154084095968970279757398964903750188847067732318983523015820023191070578322487627056093998850967902771961966905436352325709094406450878100471438801770251411647849153023248672334071740365910450483755611373220492241154068791040068198497795729655735899421173941157501940145087296470740991224668844497588015723804929785821136835616220835167166021548287616444895385486282296002815449040143346560479145646632948296803316980431316246551056854564839015344406514167370989516239402797308743269974338856963705860692303059181102385054555641617132477627853467374416327593858342940220989081430712173644598343972929810379982493958204552886189671985505389201800881864703422222114815564950438811866322908058001883237571557450272398540623459379640397361973231197645423227872060053739434850401262707955429904430657203899426800460364641590103095416128052647857594080402500905931916546202795971257821034573331534051817902080470126389874619965249011461699641810626450666518185825056733242150711844524867707409567473682208580787370974460653493863668408104044638891415108418266040915195464247867816807933396602441327609107859923549872078511276051126862355140495437155392520806870227847420952647232544298626783394733851443877191746674766352331896043409790405042254077524965046487026492102555703888494120252074628324513476881258942664228972560611986766002751363343369004750653508476329832396932860669624300527081383397312962078350937669366944300502554635858323649565428282612180540760961277504284533630462025243824443702427028644500002056250626020212615823313254554912523615209834370135082752934508408421035925245414133394635660296791919035918267399593839443097713550594903879456550644938182907547822052848149783498055549599607912107731477712757234627851627370777968065228346487724828756902133269693341012583286351075755088250224261298835494275130426441569748523651218910312887250387106684400965343391814107972490695125124082263539102687387566663849249512519144003193173127143861294956150890203707609312976629981713739243512650848880197451563410604607576767165800559128861050261291644711049216359452579423301703294455866809157086526454427624611739728646516287684011959409010551076248705912259327305611692185488457)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [83086161844304760257265753474571834368,34684040540910610682882,33059484033738884518916,2476113429001218344082526770186,16772098722737419833344466591986353492928369675,696982703574187872805471228387572096930833,23909772878986988360722,32321614270791040504852,256314707179050564649096218,696982703574187872805471228394173193688091,15416493386690639906371913330037791,37191554706249824998433,102822351907,3793203037191682791817545258020,3773395996563116707419159270437,3763492480676610709047746139174,37486702611429177889832,470287197922664710911759402,30506011840789780536690616122512429,33060384698677232178223,276872497779647279658538034,1911609144309572045044376441909,1911606726310358863196350616630,93912185775916730791736948006834900940899403568188,769333741801199005649744915231592275212150106595398718,769328626545468347489531202334677768221581310831498303,93911739761016083249263579582151707469329752265792,93912810196791595705696882900672285158036746146881,769328991653214282017846841280992784568008462585959492,3763492480381408751883483223110,34535655966782998516808,33945143970446965806153,34535439789602838221898,34535655962384952005707,29517817271173190390860,31583672463447323907149,24795162540335207421006,29517529023204852634703,30108185121534821667920,31436639013189729227857,302259202175839138057458770,406215605132538870822868051,340930363327552033328272468,442485446314837330269508694,336094070185633119124132951,285340291935918021595534425,282918750245189330402219099,257528946796054668970464348,295005647186089374683272285,297422908529495076428682334,308303240906033340366492767,279289906697023172663088224,1257898213499540007081870234721,1257898213499503969488221246562,3723878398533908730530352501859,3109856503562975099229216085092,8600633083084024328786146398639205,30911660032861337989466484223644774,236630168396478300677392952305434891367,84415795567524424396280674722102875240,454574852247050402700891242,493256788495342665231176811,493257378863210619048629356,4090253029095270880087980479598,4090301392622498481251604567152,4090296559280619463344416560242,4209114615680069486109910996084,4209143638755366494641562391670,4248752881947676631531862561912,4248757717651027156438692467834,4129915476241102157048018441340,113023030397,4169500534422937317313139020926,105505526911,475112864947218479671547009,475123491568991181428036739,106578023556,484794307758040261008233606,489630601404366731524510856,109799380105,93911918166980330274758835358070477136276328420490,93911918166980330274758835358070423082085683696779,93911918166980330274758835358070423051299358119052,93911918166980330274758835358955956880611405862029,93911918166980330274758835358070423005103762281614,93911918166980330274758835358070423068891544163471,93911918166980330274758835358070423073289590674576,93911918166980330274758835360136548501328817165457,93911918166980330274758835358070423005103762150546,769326433623902865610824408995306658007387819464070294,93911918166980330274758835361464714074635904881815,769331549325681104154363460657041998219853397147391128,30255578934535570723995,34682797512225863111836,11463802732333134978680234821299517688553018527,11463802732333134820222700128937349735832491170,11463802732333134978679025157466024922920391845,32470161148247404025001,37339633152164432024747,1257898213499720155471990953133,19797969280834683930489893802906800,769324972122167526074667434405331827209682402055689393,769322778486972757978219296664312505635759373445174453,24795342688717003560123,291385954105665107338073276,93911739761016083249263579583627537106801482405056,2297839182273679111708331840705,769322779334455526682616307228945368000717973437945028,308303093296032159240262856,2416735833167861145145346495689,4576066273292424399,769326433623826635049393334392390758568463010994197712,20447046011897116604632826269275346,308312981777792936201655507,34240327906621554660565,30831778316589461103425851427263704,422941679662419220980413059331737759277360743044937814467766916313,252568979091303194586183087567119455452,3773396000105323926129932506333,51628623005672986683605183002366298185228999630378807942845663,295011698492852656843920609,696981374102832883205835612903788915725541,20852614922617408839291871359669478,302267467019816075650634984,2357271183311054189456251098346,2179007819572222628763344966891,27156778182317086840045,478748793378407555699512558,51628672075462578675404207685579474950456269975455593907492080,769322778486972756648991300879396632731952313164764404,308312391481982578569745653,769322778486972762631896634323416603175334169340679415,2436525944407211570107343934715,291386249379627078609573117,264782796933714012697236736,2436488466673677744489534297347,2179001772729533281170834887940,411048357058066173695497479,217629080951294460194755855,27585226001110549700297291700278547,75729799970727545523862041316817633639645209935001110085571876,2179022327420179975438831588646,28883389355890008650011861386040616,680645160574065018633422859506520651502894,2931643918988356099845797451055,3723878398533656513547049145648,31583672470044662273329,24015571418791378763220315990955315,10304702164988674459872449950356788,696982703574019444042058530777271878260023,3763492480381300674281539540282,11463802732333135038126744149209653907124000064,3921925832277013384419533460803,34535493832798366831940,36306615475246240863558,10304672454428764718536550725424455,2337458098201018016701543388489,3793181271361012626553894802762,28383351363013686980833149959702087136122469078443396710125602714393646411,3109858921414632362678089487692,6302322144247101418170983175421647148650143152669139277133,6302376027255600337369905117727372294281969239671392834895,769326068471533658623765448779041605820782258673030481,696982703249649489134464017534816590239058,37045314008291889780052,2297893588806168727225953850709,275662538654002191240336727,302259054529806964110562648,6302361059651600210320601412976590590774225547756280878426,27452052210267646137693,93911918166971024786263254168924150660083186537824,11463927976848575210751142803621038149512861026,34831632655242214118756,6302361059651600210320601412976596636436431400604855309671,35126023839124121130346,286547741313379242513241456,34978377820153981244785,28042438110221288936819,227305653569578170133058932,227305653569584767202825589,422944893955445311531342194752600565141393998329853148437331711353,168822178809387606603971444087015478651,422942081593167550153343994847274537568401527464375457597621933436,285334978570979689565918590,14118221077468883868728607644390784,264782796933714014039348610,123626479682905264308842688850356737412,290175846667452899757823366,3109856503120091105275994412423,2287990063768852693607158781321,290175255597023407560463754,229723062631075845329589643,93912810196791595949085798144492330245403761579404,51629113404243139649651706042283025856767697150819256206235023,36602375944750834128273,93911471983273042232165928224982925335349188760978,102820189587,37634727000958949561749,3423140386208716183,304685908990807507532912024,3763488853161210035830299432346,10323273131373531958878941419881065943535282471914682127777,1911609144161998110052523808174,298631686324746573507532207,23204334450932379557535878146889137,74445774203715787254945616538280203698,23909772878988867474867,696982703330798934589699265315005591983540,93912676392307774827489709478822169556886570538422,51628377713586208043845621366348259549341396221396881988261305,218839483177187659347858875,27599554059083795338685,308304569143664240955299264,10142413177601617588666006243120580,299849025120701883803276743,422944291353639792062242374115039220025724667736054465372454786506,24352620850743750104523,19797493857452180447155474391045582,28485195987994196284879,276872497851704879334331862,11463802732333134948968464657482853690260461025,28558900518836120726619945607927266,769322778486972750002445653955703606274426461941798372,308303093296051953671116261,297423794045288006176937446,769331914656488943823683248650658217134047774451045864,2387033729982914386746694342124,275661653210286653181662702,275659882034625200912078320,285334093019179959473772017,6302382013201020638379710636236950100885975295736262825459,2377054043947056028433671001589,93911918166982324846919258466734205047327371695607,36159095574643086366203,295005647204103770776638972,6302292210500112130580347166125047705064868163531021358590,2337449635720280714297320445439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4518611763389755552427049192140897535410739391108057070947262963263949974504422362801315591751947945893131276374981400005161440494477744993492796421871753669181868610819937737495936453959810846139838360946940739147574351521358636636904528715074048023301504383298199885565572321988902409372813439728869113082224522178301505969527021218473764950382841743134593504318859772920077810737550228164486381588510712673859918983047134815249819213369621783403769409697952426804752913421324342538449200196690159495801484683704512469894793923283617893902685759316971546679856675897779960026567010918369631251177096672930939342074572312088915393514759734649616889438552394996841728872766214723387378676428762949699400290665290981112920779280612185613992462075398342046857324475674959467732844214972088692259512058212162656172186782688374804310892619591010134626532924480356169901895562447114844205926988162075899134987271277438440940873805788427577895301977717834485116727437198820547649444441278430935087717939949595125675948482361161803609145399409904099700292318105065165398082649577263966887289297354274746739454691759215598610666817587550994305400820284762965504443800670965448710678005211554171396500491221513496701897607354041383711589547171824745002731749320895220934162920109104294652046311536416329985076821992646631576418216413334903021559244016061672221159790215675280174708207928300540174242274399657431839662242502662200714921547222988924074762720579554520072295287318438475255306477311838862399886162264639566465195300420996851651571296915467070881603351532627831873750586874646090179333471061171245184002033357248583444865946054309510131309685618831920821086600680235069062411115365962980663371959895961955480579953887327242122126549080901387639068304016851096105830433394149436016000805176945067744202709552908364996334523396883003463714413237144047159527664414252291201302432117418901699361870929954711599377012378601052221673230415001815081494708184516961050151061340457708850618618147432868704303530852446672500168872651218878135634081901942466743974240518497654991010508200832576024455484353507631878600527266087902267478386361203602240460492991640278899154119128035663285116849626658854192920390550062475976129078883263428142122141204745916241103372158566493967199818240709934649160989935543793811055119125900609930363528835193470792623791003465780812192127047846157743526088918758070199351511799695991773080649488051369812648569813534717572649930237601251402714632273576638753138949298723719425469979424372660140012862219625093119632675561821698136227848929680164031289480099198701147733723021258606687716246233133129920134903962170720491892107797652325274467669023521819796306535825765942867530299682840714243979182725177895206103452223197575773934729113212699334358296251119571818801596436668805567320733058325391633855968418192263910411668757929648487301608124556259504664791988804405295904793416804600195122008768962554200991002399876955979006770771829472426811120859632448406209331921697122662517011560182942239405474816058866486968052992974421295992362194658933640129351410482216764490072627014907353695290289186014720499084641495746002208357204052035049684210621456291548158704772723014191294510423357461799519834594830592478846784604193512366205312855544376054678950308400619550447967558216694948240385258224800589732204250904912284541495941752959837828928584555913518603064330047074838401521585116047768991402855044547123217724913837680291864753927224871020610647697942705185105521387509535109011789149294028288532719308505885485383110852177865241887640321667375472873664299542211100966332408374107105823679753654859680262896823076673200478635304044419900852476834328913580101451197758838820058178498757085648673623111780861545348518468482072418415096920030092365570182858737158746793485224306411838665078742088547041832)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [357850307612056555664676353,3723878398533872664338930374147,67797524626382444011397843746247808517,2416692306525116194132773705224,422943688629288529507556942045648980705157069643547737251900954121,83086161844304760257247734675599300106,25475914764209097524529881393632779,3723878398533602450560311924236,1260165177169609706096111527340017896493736958324053519,2297850062753611581562071127569,1990830052235756898354532095509,243021246520722781740602903,1165253116251117068620707708585978672944670,4090301392622498481252409873956,34481304688683962324103680413308453,475123491568997776618755623,2297850062753755709945628726825,253908023169185270478725872963636598315,1911609144309572031850236909100,37634835091749663348272,769322778486972762631328627819311213879286429035927097,1911606725867618993231862175290,33797822254624552359484,295005647150023189973276227,93912676392300463586695416439814670430427735004740,20284826335851861729320266833139269,37634654943364911502918,227305210955804592599897672,1911606725867474862646596965962,22717170333583424771511195684869708,247857539806734889492551247,2386996253282290156061313078865,3882326258719940343936451810899,19148456740462739556785849406527064,5709682301696517132684382637595283649372755550,37192960029470452225632,93912185857594467494724047496067977224892312065635,307104350061043847020549735,3297028587833333352,1399389981974259646996658536213988641478249,29518339688731844580970,769328991831620246264547817987945979835246001660761707,31436639006588096058990,769322778486972750002445624237888370637849140932515439,27156868263103848158832,6302358068323525454844181656334194039768110820100021032562,459410703171512495842432627,276876482798848542256010868,769331184039501978798901539653067974017984812505765493,233350725605710460357809782,291385954105702490733385337,276872497851709278186280571,243019918301084286475343490,411053227052551430178739845,1881896165367509754192568358534,2337507670653596717376547755656,2931588307957733810748174931593,3525804362961725590651708675722,3367328694677325181649181906571,769331184039501978798901539659113636223837661080196748,3525804362518949643505245525647,6302292201365459288330456682043572096847446071590300292752,51628868204948928000798262375611381544595302105784541758756497,3367348035571725408464978876050,769324606746720075742316975239675861524640130911311507,4090256657200985375872209491606,10304672454429650288379272804374167,10304702164988674459868046803375768,20608176124192823071773857920718489,15091123008167146522075523541243546,9087618921352024811390322480584347,20040932297552012376965537136318108,83086567492511346599498405828904490661,85080896432395979681468193672747456166,85080896432395979681468187071650698919,85080896432375420415290347995272287912,85080734143412215417198796830121137833,249922448552422045979533735536020297386,2047375332365407684828060050250197219022507,1328590646215161207247715620122427906004652,28485141944798668986039,2773168248785530329362929555131,226095842306254599969642176,769333375756544065147834732980940873390872043686860483,1911609143571648241102979339972,281713808976379604833343174,3109858921414614328486222698183,229723652998932800272766664,51628623005672254817662138689870173254247185555369624820389579,461847149182795861154797261,29517817299764519409358,430393531643407235837728464,19797890041790804217986280237176531,122303824079266041312295784276396480214,297424236695074984881854169,265991427046897935565854427,51628672075462578675404207685579474954084375599872788519327453,296213834703536110908839647,6302322144247012215190853666798224072407644212507193251553,2337464144601003531920529037026,4090296559280673508740310439651,15659882301934459951446084327216868,1842265156787323341012868404967,2505823989943959364494886541033,10304702164988674333771660383983340,2436525943521749829174854391533,276871169560024181851690734,2337458098201018027696659273456,295005647258153567937763057,302259054493771569484633842,37634727007558166058739,2525631029834655677144770385653,6302322144246387794325295134096611415315157456397484562169,32322569069099636365143,31288920806856328877912,2337458098201018029895682922329,2387033729982662174168150742874,3464764571282983478124605479208538948182794136357256533108218104780639,769322778486994542031958434027474578852218294605846368,308312981777786339131889505,291385954105731089848112996,11463960643955231653953614696978201608267110247,3464741530803383166502659553784433696925918756017169035281649112848234,227305653569578170133157739,85080896283817784868445319669868369773,295006385055852323065337710,3763566225299181200211601921903,276871759909884336914470825,301050276284162521898817450,93911471983273040771782913114976445565891493861291,2030447760270347919835995936687,51629137972071414923828325259853310165855962917195224549300147,2476107384224474260752938997684,422945697007496942651313017446705132596028163895886322333111687096,1911606725719864881259901589433,1050916911331978337110977377278887415093188,769333741131953396544011660593414944240461557275138047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3597076313660170873990500692289340997280900881179138483359923538991543208611927579270689384590103979896102232832582214917471714008639520957812468486605124157772440022829432266201033456063600617105932060182861250196630387249294587176508088114291776912214248827585473150017877816761977582574132601279450849384320951288207612851712415468510659272415314857570927287906348716418631508322240202676268925093151141352272547023452971406554859654915440960301799005721143175432669786202976064145136115182698838697934475847381986652115126062299878334431005007196727317061329914292423755140372513563247569058134050949387325041830060632433410685817196145587299533146161340476166500260207896255051372011382855192693393208970389629024055787171051995903517018953082969669051486203167916029013071208186285018519089108085445293787754111704982201291074707589778944286192964082296918648357271440238986653068404543592579185668162855328259622589963584073212492867186507607212329651078280110241426629184544559775355784664316050043134111579999602471009162938694527013396861081212784128333180637412434318812121120392456403791639974588668541337961607222735493245481232234157320391770997624354132888385996181000345995472886547425636822977287656551117578187183542631541318857058555447723181368514655655925665740377926025953754366853470258304098912615577192037806175914930260829079717875324806630483602089268318459329025477128068084418371999184206530016025141747102813010081258860224187667109926570193450942580896366933032499023070135282898309331918430478476171736873205718331246977914287158057314163906577121900247870068243954168538206249780835033223397744939011870094844260717725430683743380606129540713665621012212720958937934353818317776218017456743996268910820719163133891786688638948083552094165330917838273661563200321678420951424341111538985944435818757944349792626863108075772397125595050852355496590974719121280674264204456174327316727537660184703700878056776743518078717721791833796056294706836988482516329610403261460992931988591950596942437205270895218766214948015742403414182157035330049730597203923783485143683407973128474142805081977766481290333810807812901580611655142213275398510086697539095035873094828555420527375682774620214370635809749462725930761650654098271096825026935874535881063441696063078030901644103433225538654078080780969333230555354623489224517826998434533748123739184304972671907999309655551094937811636387957490776035367991225753394701690190436239744702910463677194700415331545832140553183877947889150805611403155383204633990817121395908131482359740971569491315503880233682294274767441279442048154139738024131645260502043003313736132579519433608744528894935547118799955456058524600446306390325089973822160087040198140251726270906114797902145795341359309321601045320007973663742198983835603113210234855617827214793749318305415698260006209797779892236091843800733005356728340883388737436492425878416037630601065255163579856576584510797833884308621856243536831288406662180388187039903674655337105831916845140710498400137668225084492611676080353826048691363954989317160623215400721678294341323333770783218810258973168053510096510020243609411972107942124655036488615597223105722733711406330619903212559394996262961210235285076955143163772276575603269449175793943225586601089659795336896282001806731573876613634274597346219115616401446871167929120036513816623559758149680934895575585154933575347038145618979641980787533730486951373877615131231186)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2079960525695456534581293455364,3763492480380958365525756188679,3763488853161210035821708482568,20040902579736923990031048924272649,257528946850100063522166850,1257898213499792219662293145668,276871169560024183193868417,295005499630151179220686989,2832589371556780382288448264340,170823972408967238818304677023597304030,3464764571282983505063734677055465640583784784157636701090456708716767,17039707665120274088873382851348301961787218148,302259202175839142352951525,224886916450593578097121511,6302292201365280871476508976482608793076404789103461800169,307093872184388361979369707,3783299521305122741461758974189,3464741532812815935399292472569346224006870351546743128921507939096819,19148912316906225125729595191335158,34805823222997214465552374582712568,422939670695591825032518393940707128755245600300102170665822591227,1257893375287558382342231791869,6302322144247101418171647789419538397660775362389160401153,6302322144247101418171647789419538397660775441570104744194,51628623017646338847438605159182049007466250648545486142314756,3783299521305104727055732283654,297423793991242610278897927,24502240263406274219361805233854728,284124281611710407660214539,422939670229683239555771776217788278947812306958118829089834014988,1176403965300683119397456674354427881452482069738428685,1200349208126712632809305846653651462446524868522547470,1221301295599488457044673872415480065818690436703328527,1185383431360444186926900113966644694327626238527150352,1212321829539727389515230432803271222945924387159283985,1164431343887668362691532088204824060957838789591046418,1176403965300683119397456674354435851454860188983105811,1224294450952742146221155018952875043440567667306666260,9710661069704758779305165733614756964332902645568489560342,380875801507919947671625370594529664030857073230713651965128324896353746622744,422939670229683239555771776220447059457940632833931684883114105113,6302292201365280740794118884560040053119048063002007247130,1176403965300683119397456674354435851454866784173824283,422939670229683239555771776220448033132455944981384177861827696924,28558900526089675608294316799990047,3464721778521565098440883059852939332090164471972959393940169635862817,56377825827973983312162,3723877189607782855722345994531,28383162620341314899989788891612948310932519853941248368855358461416446246,20852822896543123141277730509297972,290168910709783553533024566,51628623005662389235453676379307614077405242198281662912534839,3464744821812497793946409424927635114113722726350723185047135260186939,295005647258153567938287934,305886717522460378378934591,2337458097758224101338476222784,30505942512520507732433790361704773,2109703727635435256167126374728,233349840089919732853709129,3464721778521565098440883059912829694255842818728688866193744410646860,31732093114755835894093,411052931922660649335396686,4040782583748739252703300098384,3464731657776039245253083018112815099698344408766895210650827734260050,769322778486972761966795828899582228571172042457094484,3549170796561996117,307601120037430792755146856639334440962603546774640572293770355370622338668890,769326433623913747335000477050175812856708404084349275,304684728327017046973356380,304685909207077049893132637,233350725497602075847039334,229721734285345357396646249,19797474050411551790983690829240684,2337464144601003520923533875565,232515972627070463549356167739867317099644597208889510501511311955504012073329,37635645818847963879794,270820635972322272112580979,33797912324418076842356,2337464144601003534117673408913,3297028567968913816,51628672060496801730778800875359585417655712761081028241136025,1188376586713697876103381260504040705291503337803487647,169496042388359338019327940928885758375,3773396000105017661556276894120,299840169602647393511807405,1663987281216199845507476789682,6302385006355704700929554135924216872570947053848020785592,1350360741112993794545593676532181624461753,20852842760404740590374257360673212,769334107221220713818078077273807678335791791349569998,28485177951572433967568,285334978318753916881770961,233349839945800144047217107,233350430457776687796885972,1241478360283400956973133724205086128642524,2297859734160186512993977276893,6302382011738849809908809797948586827496174950010637130219,36749301304219057396206,301051014153925468938705392,1911601890016640474734555732465,307092691448566669349493235,15416453767772203485967539201743351,6302382017585570217217634421626969337338506031418828265983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 68560021893662291203855207049473583146384169595090317832324451034458074727015681306761094948847524777589536432943486823976222114310962694876286577881178970199512552640455104973194361242076095284869924119760353247805290273065463712764145264064271236611330678078281356743024621976406733352237332069335824085076625157675730818101223128411393563794295067138807229207072461883375436971464469802519002885650771061111986382547176482158473152747717605664075699751499324539285896939148833964593167744395922855058592136450641882748688617946223810413234098580454857607365598122702712071224788399214284438957166741577680096518834898923576925424607065980362643312653069951421153163883509382248993964918938992828204347233081088509216194765589723588693671619667078773846144038784887317959101924129422771717003892413668330187668627156173751869170346412025915090825604320037986876634060107255287080513996034238475408175243434533198480213169018413946774718588579952698374339937916138018023771064486215343120868483878996817246303969101049464580765740783343798742095441763080255625260381264295524689667487866635522044500926030769768656535765946116262438634253722170757156992554775753057785707002758310885499432347775839601148465089850731831657741265766545042892594117123318262479061069129722478793411421878070508772735511328703923793906874003622517655054728785903707509293209362968898496960206846409018605728770417827291124967652229518966961798632331074860573175301830659509000475255105158918424335997466609604988007900650031761403370631134873931593750725904310736065482642197592748379439097703098976173457455949311351530556952685058164987406010003150917147784402196692297876039038526516331788869698981593553245376769328884335142379171514722718780808823434609096011736471650849511910232343136221216477703867839407173655213710880421340940593021612656085641509009327603048038943648236484674728199238097483568994800199256547793783802220679781671420242344364269537227943668355997197061899408504328347677811327038793134524272347390435287027130399080906579316700492189917867056040455009306802311434448616033073596628387806790535872077520140993918237604302829354826404374011548240339735339492942319050871406840592355690705840453657221976356214307387732451382809560822971204042832392330138750030895938818744555975017099313620055279412287549617310967290899232937764119394581933565250301740479994089062646814178332866608059574134153564680972769686649532464531598114584082526549977208958496139648814228849407570488235321117856184743180358639084072227005593861713753718332409356910911687479240946092570776774226118232160368059701411110152342650894942475333580431052934347545814342881938324129664465495169767375036704272002339075179950066721443195772089112854728523861126187327679300232416453558807747718529151395854134961281978626330857208674802817390638313860769269973602247203335022559511362795605484588185601321207401702855495626151246597466868337229920131398571660122416138776310550144950052782913547275577271198538617914452210954897129805320338202940892077338777490343728681025809200843087718158959970106808981866127470742071106267872050640199841002817898920649308933365199699157619046827842286906492830467898344521669630006004992114411922155472324019866660850744471846495634332768774034235740689460671495688947566)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [478748793378398744574007810,301050276284162521898293763,28383000809648661286427713295564449461306505277899928944923269261575723524,4107749086650341896,301050128710209930880227854,257527470606111626542815759,31436548886215157979679,1862084288445315304944275397155,252573441568105699873661650736127023653,6302292201365280740794118884560043679896506906889531365926,232513542632641833258415827317263970008808939061125716690398219148092309183021,257528356446190115055901230,93911471983273041664327793637080669557379665893935,297422760919513692418054710,140910500516138316243015288225541134991,6228783314757694775962271081833601498903868949548164357002,11463868087151429119065378897129708105913473938,1862055270683437321935680576403,93911472124837153579370715777804326523530854931348,28485141944798668757909,31436620998791220075414,37339687186570310458263,499298908349729660140624792,247857392611126455057882009,259946208121448173377919898,461828407164722774384024475,2446402867910741228296811518876,1911605516941799369802299382685,6302385006356373892068887198552753299652316607668926684062,1881891329073755308344841182111,10142413177599551355144972179086240,84415795567515961472821514555293178785,422940876193364165680307985609474499474895557710802638012992330658,37548964848319188568743512773177794592885519228846403384296752717725113251,37339687182169042688933,19797543378680824523145540501347239,295005499630151183516179368,233349987663883286235847593,3464730012271481924047040863143636530275235509108021235753810820471722,37487819466751491218348,422943085733175021791936855807351468573474025739919089353140870062,3464771154706989213742435595403751905307098597224750056406449879030736,2545513032424336043826134096854,6302364048420842675128901441053089443452464578798313675743,2386981745434693103950939200480,2386981745434693103950939200481,6302382016123354721898859285133029599918105326919702158308,2179001772729479231376625671141,3464772800211546534948477794974428182951148152395435819151633573092351]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2079940160739428593405451563627348387439545750361399095001985469463428403618658005946069020242356525297271477254105431188312527010582277908866594299004647572989981337471222298238153872237316679856607437024946398787602191327237757849339627463889901624550131924350373698720497893966228384161213621735031993108484240948775444400248966681830027492825776262491562291949163145599116798540201684873237595865178366121862074520324213038393115259073570727574724796982450809857955453992244333787369867362989551762492336132027711017237766501449716088507263485263078540176572670217760378265343555748307179046792042420759861956185381104963445771645028788795044075835614633586504713872828889972552500370369666499893328429404651105031485883320992818230685453616903402799946916854053287846239996508607428124701881343786884045453559450523744816837549713964830410033874545745506032020834583408629489480426136851695360209433905489193887218536329585920334592693466670972002722988267746044443754014559410498057026636468725445562233934671130785828601721072579585964795746247328069494619114177685164915569905696556246414985479027046979586625148975052689672808470359533817807112478434411948224893382374540479079366698973019418349997954889270673483603028472097793775992558315911520477445022707646128244716860761376555432861438200838252275641127479501870771992881995237085386917611266451537392622105066657121429690830349658703316546891288412153352334767530262865029612634320904152658567581811255599115540073281616547466893302788704871147086373345410188086001664151303028488680358726136199875702323466090926136120828027279049221678677602346616752128234863852663313967099095372312661420322233236465927258871592505196822865172294503913906595343496737355728585325385695983354435005684491576186127323782040662412692211883116828468534778558232057908163263447823948361170483235916467625094124479251875344681105137770236176932457556146112107052426457489455937238793730036660240553581104058848046657565318468137494337293959229956701942421430234521546237732752055296684608374240394416974699183712883020314990213247941435565916170960666993044788427575412156092581153146151946123128790384044689730901289791150557026967365758381597779965633315237651204490942526740589369161077526441336266980815660390711804652236880808964379073395777207540527101337349208770470206062147813886475390968317162901537297831367418904092696845154742904842076213048519888649847578674645717020197517113827452154534492501023692691160881451588087744742800290420895097571312489078502430959629282297705422234186728381254484794088696101552043076975981511816134046708516439861806135091682907783832537462271999473783660832345643667735358976261726974213505279379070264465838695162132004721057197880644305582203378962217166578543656701902887715492335987926068134757830074598320120982262798072530762594404803400416922052637419840293393255039142584712707396233613319782057712329080392915261122406185466451660456510075215015609214133109682235414445153675320426861554438664593892560)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20852842760404740878692609207082001,422939670229698214833369455240871472255511524018293345261639572504,4468072241212070943,301058835699517911549025312,34156845569445014835367112732187682,37488252021224001936454,20447046011898444968406301624441939,301051014171944261736045672,3773394791179468282695953194099,2179007819572727036320462281846,769326433623826635049393334409316605522812154517527671,51628623005666408811123707439199555955107229260765872296434851,6302385006355704700929554135914310934405024782390478380250,696978713942792017952130642326770531474709,1399389981974259639743398856547365958589721,14006403423132898435764934128416279280176995615,217632033277260507711708448,1285060426521840917223159052494453521685797,232514868320699967910767987259611905337944596576056622307249962521787356552489,3464741532411204035950435677015711703757036555394927922859834682776876,1911609144309572031849968475439,19311151792740029461037665420942642,154206675261193696308501428277889604915,295005647204103772118818103,36602375751213969743160,3525804362518949643507661446457,299839284158931855453134151,307103759549111285078334794,299849024039802788860697933,2456276161389608552295063919952,249913362983767581897664624177659518292,1911601890016730553324172909909,259947093583189105867464022,24339961226686310358480019850042713,1633520203991243121334066812901575324310876,270821817014423907130973533,20122418451814796624212279523319134,232516856023634676543180886436852762767529510428653987704623782273969829846374,199392962369014254456686341409119444328,222469359995307095705197929,2297839181240535336194228264300,24502408619624691962260516243971439,6302307178469130860481060580063511312089683294765329292661,769327529749994736881592035686262015005596255472197048,295006385127916516320353721,166168915966501173867060172761350675898,2416686261896018120989047168449,769327529749994736883376907544472604398084807963844089,232515420433441181465394572164022149805275618163882306788169370794352350731774,93911471983273707089731001710986134120434645999103]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 128987893062835879171011050204656893510643918403177657038951022459209108211993706774392726619409291903683232459158261206453275125872241322651735760075034920498324596338902281917363810425662224798613192145140013568045185453980472311042816563756486698878950037694803348954954369575280759120790009873026426828860389190970509151128337690425501383546233683627913802009226720186905330424031923189587157302842701745248089723485798546192153667348837417854238064293213071152790856687457115117011914071356496696259968847846621707483010933502807829439829475212045534524449895202222466710228054752498988763175198056693810287278579333336787787038581297790195510001060757830875865662404987303936459662349379572131118808659154765778338760742720101014002931008555453429274929917981340878553218624457093512106150116896687262952255861145775086959320870139780261186105197441149276486611174710979401829948219870137653388935978087776359496614952562421154251841683946403041441411120891721694042912538135560700540607582561727849998815636731460693590439760353099272317949777935383709471610370726854041934819026994166477420366783553392410409747493471654224936161399083412686240962363542245442860768711736808820483722504858835888655217426707439299282107813248831813597559668585886415079704685782362862787627732997809906320387467096153357483849840207507112958524861859969332014352837404517436475640371609962147473900751873153408455635421512847976684680432734726349684910296041771286098513106959046451406656793845696982881195808234122491682060350959132708501109393644670096610058799830492780149824875709482184341744458710782489879727804248501452332389365259944190471084419800587709289268859160483070350576204555150817946165908304338326942916614268958238013532364683562040845071778433949712908679356081017711527874996137463741431857346705760678528316843054951008203096902555058702487167230102149351409627682280097514657070671874322342227556429956434850028716714462391561687448627725803175207313886668007419115886567783830150799336420781200844727175232196341874733388818172204640699821371075099378617961425041807982892816180511884055474194069552969653328868251318610071912669202124986662763125700238748402076872180732711548562167439666683339114498221900806343838822254472830302729714534322985297314401219196558804384130751382657387801309470536291259187251163197645087573087064632967375282901861837203343623483329161242204000617678565552758136223213518896166869338709158291886925093149108511631187131014176543129300543960976840087508426102847697160266572179768477982942285507951910937389705089641286537397760953717951300087596374177685300882946491773559033785850324772527485878378218601114632079140963352781635479395709438650760343516107144350578785053703875100832430162669161021771522327546245104380640860875424969324338797835397601504005800344420871738671949924263168204946982297870652433207870486698302032189066120494447124301720656669482727934488735098568689910874456045133295674817407037118512922753669737061908882117686187914958516140913492989190845869597411293641214017176883405624214020658290846380748689)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15416493386689754300513593473179156,299847252377682207286140437,224886768011721136313638427,257528946796050267701943837,165507384944386073441750008495074451002,1911609144309572045044108009019,257528356446190116398079572,224884997610810762959035995,275659882034625199570984637,270824178756166681798418350,11463802732333459596299319831585085528980725689,19554154459810227019223081249841084,305885389230755488955801544,25802975975814210825047156392506283362228977218209049079340785365029183013400644624329,769331914254906730256907993659004034899345042812051414,2505823989353699598325020270553,304674101705382902470844386,769322778486972750002445624237888813323634116370374629,37634672962157171810279,422943085733175019599639771093358134883277987517007715512323022825,1399389981974259622818142143877409918296055,270830672514492581113634809,307093872112330767941443579,10385831803403281015463050269532158,2377063715944251095377281294335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 24344271769726849611042021991240944211882706613304007023083645750362284139647472658895894325522267490084037893384817750093834603712150848214585193800694651854956635972952520080520540383924278130338502618114159019971600307597302413258789727314335937085079509404832633729521004467748884067312415852893620616398034074421407469300227568671629382043260372035000367221420508282982269845133777344585479653138338406491643926257378713950412725292486736942009588534569437335330078000122946040361373527966711541203095741209593294913364502213895717094657766566277660155291912133629082788120692396248475736744678970488097405677018050185667080705392511693997340937570086196313438007979329344565226826694103199772325491436121800049997426013918141494324657911721367938178771590253608963259814893398831693945228181643448487211982458152613553072446578428644900692044480641466304234024324705579564381674881685586359937699574290351532730352189391262079854827291528548544424448093925943040492016091045771015214619501927468895542749659917922661014300054324795274738581813696768811427660194325048374954337486618023836244609788769680827336246881878628525362397528342821055031271010442827607773156342135484346290103974611438489259890484545883661933346284870170353736545900194456438743883450539586787117962943531849493336146541170835190174419982468969890970780637016718747112536351052623686257139901529945418002017982913598805581795342919345722889152998013245151543483127812630659516420175047984150220282679035937268855077332693858895848620129438465171004083726862206802880515401547851113662375087622995293798578615454183761706056593169850360846773759437896173606047823571123749744456719271260555137890129468144016442236392135068653694698882821261444061103310372097445266889145948283600231305756585681248319478912461339585188234377546431940418981348758520965454763776976983397007474181620634344598972570335895166190381710858397991652410845928259155464533393430736221554247229775237246682057133386741192360780148191389739645072721423529964829251166904695461400570121360752979069452970595648496658389929254800441351063277893554793731824940640495891761865034608649496291437982415722529497988902363564333062451757310801267959678661293747988309992694317967849391068191044571083888156510128154010017417640220121547493227933102984922022636327930397905210115768074555529281400778726025990558883604385975704622627617555448769825655207540210106607669964762339834517864511485097960265969870333250646475183034914757371607922805486576666017835578811159124373541941553179632702810932133817203819693457828737646183900533194321102675267640898661389694986246095766461839720387710735012754362544372845136786289518456955429609789352503150215173953529331447204584877138330998575200354741678325485464887871857453557448717611414963934460995214523200383951086811632811141628283155084598454400226351448554599538503054169279966077189872591487370975934303247880980552594196409645028)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25475964284228668315058909844971521,3723878398533872699523302989828,297423793973223811311673350,280497946928776286155481095,297423793991242609478180872,3723878398533656513543022616585,3733733552221550857218802589752,769334106507362725946508982582544856200348445405749341,11463971532990973084367945530750525831670014089,85080734143383199721626390246577938571,10385831803403870842890248682512527,422944894028966175145426003724308197507473079865934810513321631889,2357267558304716979222925648019,299844891680778949317238932,769330818887110990419804797489365684877596575416328342,308304569089632041884655767,696982703249649497591336151901919766651032,279289906697023172663287962,15416493386690197022371360354738336,3723878399419406447471489753249,227305653569562776970371234,253901431413351854534926500,30830530399284500837738257286865062,259947536305046874896703660,18824057038719933631408865756586157,276872497851709278186152110,696978715322273208254870365990496103866546,23204572171692862585787721433161909,696982703330798934589404045295049274859703,295006385127916516319830201,85080734143412216007620734373381939507,226096285172231957805474103,1911609144309554017451727429944,51628377713584379828585421902315808499862387198156681759891769,19960000754931576289883107172819261,1399389981974259638534177798867587847037246,85080734143383199721572292067951681855,6302385006355704700929554135924216872423373101258344374600,15659872394787220599561012016980303,31436729082983253713232,379621450331966111025307988,696982703574049205384822085774369082188123,19473024825022397796371179230470506,11463802732333459586378874555827438521341845876,233349840053877738473431413,93911471983273042232235255285772523685152072278513,4199238910695999567118928191986,196746352562501594857970170831886393844,37931063882811290395128,93911471983273040771782913114976445565891493732857,51628868219926031627785255471040644831766812825126400508011007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 251932593368448273806949347195961850888470410597478433437855364479627742558889135075578649807343560737962074976806766126695171459571070463237431237522767884504406019864957129196595508950284137993887314611904997679656207602230865050330318755470418137809077201867499500801310685472267268576065666817672128694148357125028895682852567803282021137542684173350776528677388803138469810230180141927756131814146073986288179060508090995848581657326090983507710153026397108834725220243556911735226294103729490865575851704802565729537881507082051874263562772303484799008198347016354072571020734574021190420248002287857862822068644882720692799200791419327399329258442893032248462815177553193991314834496118417698265128484006992675811191391869006704000342012201925956898044311873400641460460740278192182698323494634362131271907557189799424370606495172182237594135970897135959521141005061255082992191786049207209199105317279959824100191238828785300212787697904864021794028312145777083128051805413903365558554467857631980101716345201934043983210527307868039042978177398803309450060976419720830897378931658058716261959075382452078414711879383786817035099347316339818146093669450690366281462403760415420889351194028357548371885556467455139795612159099042234621316466453429611133587138900917270822898411830498646164194164871804321997058676488477143705145658083660271706170403391962420856345518702185511858471434764150824214975859390399599669224455966864079062237266334384441680639105436031332599766106568000450602473037968647221014459106346410401275135230145359940247845308675148832053959426433840698558466196086701574138284069514060615334624840207138848537568196369841907262482204880497719833854270886960980373396540577467984021542470017500576091066644298998751981744112373736183534276207506287773367437347172010113653404358378226342464319844648882367524506688400046242188860049082927947579309694141651013517132539145436391166658809093319499182011058364627884022999877077657080628609646065366724064592068610319222994643271069083468834033959508406050647583206198029919454252839316940835775760240043449819628478573097473029225491141998140195029871317131664237408051638274383062947770840617482070438939812414811827072658178970759936882943383628676992287270328424503042048146977207095190077534644099322109413658497963552662776318599671450524781721589544026254312752425550371459923070068441444234044224765912464146140747209795941721549367842796395873065351183780630233712001962535329670211442684222617956497275211001302441565061927745266715928277910265562779620742900311506418964580124311750483226681690838816452900255246203412845821555243535356379116348309010238044142834639237485929690787648334163316342034907893493881221175564924506575961756750136375302748158340533253465123575031018137448181698753676053149588336659454773426442940872652533688757646536776690315946062316543945312902564157754508403948040462328546058574344124992185748353285024961998242342860019457968727440201560812633475573811098233173777571718722467561994044814583618729104944593201678993670589909904)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [257528208872237526721667777,126291913823769722112944677404126487317,1399389981974259622818142143877408575857541,170823972408967238818304677023597175688,11463802732333621885286709692559538555633148809,422939670229698216295183303009206360587056912623244970917296219020,1862087914927247936883016475534,1399409258295316359168468882822333923206031,769328991251632071109852116228333950206426065606943639,11463802732333134810313130610187102604899001262,93911471983276365545682955042884742127203546440698,10304662500126924301024295538598911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 336532296338423619328931889044663763411459061995096329191561716351168094606621746262939526455706497097488920398838875574078733387343633258135614362094389502800636907696622628125323364786553521205254768182537189294412361653245447472135386203657230528965433629551891415419435921308509136422178797849577775503473373259901097886967124122609046554617578346967279767054321859456416650857515006513454261589209358377118933264152810664828309655986077284884454725056039661911398283845836834556573089322486198903789674856300439162907143375355109835280819590666486504121716252677760153097043410870879091749685072669508303758664482454706871444598489941986046030488106486465628801266151410393361667723531275920595279316868944048307115899379632083983778258980376963744005096823838945124191235429059792000845575609140690813514037509505811878896014241223548329979268874563198819043714783519286005797090008791578875813963764004805305053349307274466461334996134754277597262880886173170453553910961806862019796785472734488402805535937813168272700570735271560089431398282365513954444550630964526694932241059431727368423326096371881924906754356986873381785595242937339972379361682785830295332431069012663519086253462198739068590243254467733835642464140293037653353975185803908375911720067697869389046355175502476504748885472275729129376695385391230177920224551986985731069395597769566971123932014819177719776255043928971024610903372988673761737502686878124498813676098183082985692642763713340457847134535132583248344100112059679724387290366255156543433624941598061994341904981821448501881280754099511405718684214144620054518153338228249279906608448128979840308230790033301703436544076214545256427265918982503647366780285253843437197985518238201765174468716140441918217339415545568815508825601953450407653938736854000430517887800481911386262882193296778885727168616051767497092589517575022976746141153576846973127181673844613925464869969011899911005814275323020978296276973598126279788711631094919193278168045448680602180956352972028617796093435436211510098140185979945719356980125219970888231022675601149863511495355054952497843978146107124036325306831945087594035084657892534980234659697874402074075960025367746367703259715309863769896081107611502910618292177959886153565570684367146571255602749206668316354035924687923635258624335365102652062080085935008820097801277783501038730567257693504537055645166727310795026816161346057559188039119506270840057642585342486415947753414265299286797738353634925777452149029408105007189159248470411473382158113598352380401272060786514787229699353803360172760503746265619610424977648150057534296928015419597370250174807797543441073030311640605102813877695143939326135919218044899114223427156314089153411034658920346110591074157155219228542669615484703176448803495314863985282154248540739199928785444659595339341288885349663300)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24096701077766579878466458955326480,11463802732333621845670210583788140500511761467,93911471983273042313364900953934123048908809970748,93911471983273042313325277200532221926558578123837,6302328130556603658083367106461257489456549825400635008062,6302328130556603658083367106461249026237726587265916216383,6302325137401250415286550329328998456739825332595082011712,6302328130556603658083367106401827904352028334070758253634,93911471983273042313325284454825351650853688583236,93911471983273041339769623479545171301385626854469,93911695159511727914619995597528537245560314668102,93912230448199154399607602587942763282584279852103,11463895309740782794147291375138696015132369992,93912230377396492649654632706539541290121749210185,11463802732333135008389586100333097733181547594,11463802732333135008411347503082024796274697291,93912230448195829788155010420733551544942481253452,93912230448203142083594957335561474703765120885837,11463802732333621845670210583788140500511761486,1399389981974319072954247512881703926768719,11463802732333621885286709692559538555633149008,11463802732333135008404093948164337021226460241,11463802740309314338904349290199093586035090514,11463802732333134810313133562044529334893814867,93911471983275700931675175990333909995577587147860,93911471983273041502028893054465549083856602539093,1399409258295316359168468882822333923206230,11463802732333134810313134152484454881675322455,93911471983273041339769616225252041577090516395096,146527002945155350684729717609088313286929305183325,149450006219817156521137087274520879326241170269278,34535493830598265840735,290175845820747581702448224,51628794681092157537895878505751307932236566373239056743408740,6302328130556603658083366538494359002105256463547722245221,93911471983273707089740902812710565896853816484967,769322778487010875586382074110778360219628768538797164,6302328130556603658083367106451345505923317444277156848749,422942081642189435373812374080822107048434373445910988405060543598,6302382007352962197264624292873285916078118589429812962415,51629015375419839593707777707611313090120594489263576738833522,6302328130556603658083366538494359002105346535540269655155,11463802732333621845641195625526931764301669492,93912007369944507343294449823868386330854087337077,6302292201365593092799653699250383237997105270662280651894,145065501307824447766526032776372156407654215984247,769333741131953393219481179177288846872541720239940728,6302352075799429682152926266912841381263887387535426856057,93911471983273041339769616225252275764271139660922,232514868320699967910767987259611905337944596576017004598034689728416065168508,165507384944386073441750008493996680318,15416493386689754300491601089569919,217631442927400352914777216,51628868252850740513554055682232036098927498507170767414109315,93912007369944507343353870945754084584049245299845,769328991251632071109852116228331588933024661200315526,299844891680778949315306631,24339485793635942417332294083847305,3109777922941762106782305297546,6302292201365280740794118884500614095234851379720666489997,6302292201365280740794118884470884187346205173424018564238,51628377713584379828585421901910041435316385686096737129276559,341072270832592505494772844491946609294035946376482957003731686358587368350867,145065501307824447766526032776372931101562553115796,149084630810484430791586166066342781472007572300949,144700125898491722036975111568193932413039774672022,142142498033162641930118663110940437128641892721816,1185383431360444186926900113966645137247668772997080217,5675491713105439360016962447680974960786954659681225597281621603067034,6302292201365280740794118884510503104896911611096195015835,6302292201365280740794118884510517614073394904824557479068,1173410809947429430220975527827914121921085603151389853,559523177866923638712518107491400757325969922972416870997096539295,51628377713584379828585431871606995643528766476430253663691937,3464721778521565098440882970649957209956779167966927800654708203594915,1221301295599488457044673872426361283909204195195626660,384494304296586078778611963875685384306743401560322181572332583155419965727910,343795313888130774352295105257316117983068387334885063982253742919028413441200,11463802732333459586393381665662814071438320838,287758586387105632583099591,297424236713100378507420872,15659872393577113972139695352325323,3733773453414660228882807432396,310725224795960330580272334,6302292201365280740794118884540233012195334073424268371152,6302343096333369921084732047166541074773964500752592676051,37930991825221014004949,310731422901973498258269399,696982703574049205384822085774369082352856,4576211425201857755,6302343096333905171639927238770874485558547544312225604828,93911739761016083249263579582151707497917054592223,93911739761016083249263579582151707467130729014496,93911739761016083249263579583037241296442776757473,93911739761016083249263579582151707506713147614434,93912230415532047175197510098115222275718291006695,33797732176031713469672,31436548934596890371305,11463802732333459596299319831585085528980727018,265992165457110434102781163,233349692479940542497465580,2416692306967874087298039129325,1238086333625758402057611093230,3763492480381408760679576806639,93912854885394941284192937573463153275248121095408,51628377713585842489964984196888166175311413141558992125175027,85080409416844726540150763723418019060,156867727846904408840717657774124082422,696981374102783355931824569079836967970039,680641837260637130753822843051913214600440,93911471983273040771802726201119805684549517190420,4248752881947676631532667872535,2545505771784517391316017489338,28383000809649666358399036945421510441971217461313729563442967049901057488,10304662544862787635142154567591378,128285918037106216363040850162427176422,93911471983273041258610267249702744985881127036406,2545510607487795849832716314103,93911471983277030159542198216421681843897045231096,51628794645162966215005812514174654897524778912073757314655743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 79435781092430073320691509452696112557035498398252987823779780424514008296476182245284585913640165311123404094074098397794290768481063145902573075221260413488424282024411661389046337394267933825612761244368099967238828679129497352180773146044325565124351524563422584364101803266304388631620337117023486399888692360917171439742155581917476094530917622659862947076201120449313749496161941572712029148781241568020385104030962339112367902690230636904231704948745159631584470207791300779109835308545645428147155234852379654543526960835678399148423898276384772658709003662739820050769789247056843540694919366339155179446207704318291040886988845744544328159138773490442848228446267362338209098870164995869924851931734860663981556895047871412482656045639415021899136010679547149085664198876706808777774114475380926835501118813861791857023687170704902125486268319720885267743764472787051788736539462885948736459390727770063156231628705345645718500035314997347171967411671440194478746021597053678981405538207577237167011727661962688312429395318416327256292686283734281739173796396538484100269533048750950610785308832515355492619610409628093112056158487634089383077268937251430839156713128460125418205445598503097144651459228738894228278563002466847336764289714130273745946144458898115106976101801206900613497677363685580113198261347488376380011158033415378929770621227951846749608601667375121627352447438250137575618236300642784078559553818752792467818589248155277938068088802521386212074741469113979919818812097775103786321352521074917803828075599191072891827965500055434864550486080296297651840049795315253601248183523954370663122266968329118688436347198986055981646074326911062401216161540515267345170562795644214046426678835330966938787512268486653700568961947592406810716156707132396175500471149622312011749321614081792466980210195371125651590680291647557409534974037295616718003222182873789237422145213137703400669516842034529088742357808549084781161545538349617359416079350606987589067608745984712700828153673462181461445696446799001159409184339865651437291207890356858591310687320279400015943732917090062109705250340328939474877104578854836212117263122930757483991550033819163729033280177589992143192827306131930588453682011769421333216676260011327015247545117983465292188439669343467659433058008403333851098223710777944651585563447774892635070187408285619176787143913143677979605918360425509140009744709697317117838891168975918420171872775554661149189970782054819096400098467163502228768870882061053210992321613478369667584621252777726777084846241633602842298622285770466684255439148900507902818700052589494002283473169617861365539513435805821849916376453900824918357783681699065256401740639548703025844315585834648883115124433728314788840810900442873657593990098249347728906037081312830466432419137753598311203501840959257394060083707428280435618048009678057939968358008302369921513145224397138023328266813520167452417596521471350835098197918895944884157408862622394585739914055776803820403915236028721376492151181442533621242962066511117550832052679264329371164969728871147161464922038931837728473670669358145442415117673651184946939217886413443072323952808653527002244549002849637660559393721856882714602236938487453849764803475032574474251030539009985572347398978951911829688769735296023181848615838141598277552423865955761923864473602332008506515061163663185627022226322421549308377262892603351309250222441679199748769988920)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11463802732333134859836781386105523140367623699,2476144861367694263810945623572,3783299521305122719464814519830,84415795418963151149918903067333928471,310731275328139652614465048,93911472092170046030234076356447417910165287609881,299846663649194882280236576,11463802732333135048009712724559284793742337573,275668147256842928113231399,11463835420045908599763620554461878347282130475,2416724952392762755712671163948,3723869935610197326985517901364,6302361055265489459556668103097356860596562534260142646839,93911471983273042313364900953934123123691707049528,1399405270611398341156145361770140350948922,51628377713584379828585421900611590836131719096525841768785470,24015472386006087626070777938880067,11463857198117716097993021894295705933240215109,93911471983273042313325277200532456113739201390151,93911472092170046436090271372809342348800273557067,310731275958672187750229580,93912230448195830842840309810620413590199548126798,93911739761006778085286552051432107813676026308196,1399389981974259622818142143877408575202917,6302292201365280740794118884500611675316924568644028180071,310731275328078079962392170,93911739761006778085286549632842580798274692327019,1938474340558704874062212580944608443410032,696981374102783342633197795423546388784753,253228319048638126180440218127293556342,1383075042016571347487683309602540145256059,11463829975526333983873083818279821211694933629,769333741131953393885555748251745712661156246125684350,217631441774236927832270463,93912230426417759035381694492308689522456062994049,28383230039961872292849316513684315171310065846454339450714452454081472144,93912230448199154399855202688895048411157022516882,5397422868256576222942592220829287417857484438,302259497341767511475594903,11463911643294394999198375091375902302406321817,769330087377860068622183382191507924565986281042355948,85080734143383199721572292067683247853,302259940063625287484909329,2337507670653596717378963679012,374188634755563253712490348209136194871525097348245340,93911471983275700931734583814035592487851823343488,6302322144245897150707673168176155305307715805018959816583,280499275220463577755428744,11463960643955231614337113817319372477028771722,170825270790203095363195191415581321164,1399389981974259646996658536213988641482702,422939670229683239555771847009150374140617219433301656185215789009,18214425615557456641768008318609095737839225425035341683990219686134696557044545988566,2545511816412966891135941748695,11463802745626226322073027739552994259335784413,769322779379057017081219066165541417761523130087122910,217631885703307914542229471,769333741533535593494625513431940989214344889805449198,5122812812455629057927191704076837163288458112790441196936583034873839,187506463846200256807831675301104995469960119162103135640735048431243888130574740972611576,28383324394838291790987325998218864893599739552802748090881826469723154431]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2818002940339216451263274359001580720881849316938165569506926480391026538481161448916054929374501164715949441065675048619288393271732925997998527652190055402380183683668011144150077004560699620653801693400730170082577142305254833477951863163958183844057810709871091819393941618406749983571552183207502747814033418950059215214808657725467777367650006581437758175896966326713824492045363070517973197903893794607298803371328962143205965636938549878373343202317604598613930408307430816928305949747167571488667091811611778701149338458037896767427080294513237452028941322609303686323618341804125601882297639545772368901831412541039353634824768063792885401777119465128922636486274927084440633140666723394619023650519313540781392278210793023629522804947364103343953480796181490225523412683725836746245249097248945702950689106154706387851094298969595340640717344322720466491060179807663353638221981860685943506253361667138146724950200609097986373104128370986601604240391289358542877815950216285071045773654412629968077565430123039041737933539353654939608257454390837773897854476862912035960394099315848640332116209941045250160908230779340707605119636325719983004075806866926721517637836485974051100107174242085202210345374966459603346297849651065005397829567057424266950432143822724150014625125264155459184788132643243851618741138449291237759991605988989201438835537823657419919686490597036506171179912756068559852150820669347838432665450399342361166564377815479030983162260570146222395530649367282495636358724934500937748311620258509605977474743131988731108501428747014780914929781848970619497486512819699376744009136933158966117143482219310367235644039828288692474185847215551130649779056484258495050691163672511664119574915055652804479064101498416039494925003001351280340516546574150327836600715856299394027140476763630764777345948616176866025588904965993622301106304251987001947918382817244279075986695293945525016657640714459841380270452861098459172281466528856704379012990476838191651751090156138468964067578661814837411287980005345238926961088704761157593173869410312149036693286822007957496667858002846708439469183252308857277557595768421332171735832192489411400178080907465843818610012658457270631155897534487603626135284254964342789630967915564388777081216043375011107291996900076371155250281692067741643847510422424603149327988512807197116492821588571142982812014544087150804889394581671905250862425849917635426603719606611880129270510598009604060681136945132491160181415406003621303681213594483087008865465647133344128812659625597351620454963739633266757380520385912867094400222771478460377722725598908075882992196740706138646358593134471443918743495953559103025212801557079686154578140248156101810900289716792620510691767513388502077052903264304448307903079895448312665489223780429237882597741930499808459312047336604669497208044556470806421420473706958996178345409389216957496153467740806389705092926268529716674376984436248369475296110003181078618983498998399385841323121721894085897542498601664367156788004917479315188553056400591076227121656035863645958852718315947967780763915306388940464219925974237724)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93912631790810066525449162383335791728751655135274,343795313888130774352295177094872543684718186320516317248578525573969987905607,93912810196771654445895904955068671144286312081813,769327164597761656136340103650209092114970583506758038,93911471983276365870270855104914631478373990672791,37193104124863022016921,160186253972428196825429833474640062876,3763492480381408793662777600414,310722420152270787837700511,84416120086082918526285916394553649571,34805823226624287072301441459661220,11463802745626226361689530390189414436275104169,1399389981974259620399551914177314163534250,2109704938332592719011907381675,295010370093067978802866604,10304702164989707567612562447837614,6302373032273013225077307662130811462562864578700821277105,93911472103059081771704107187275441345992563763634,85080734083962077393206224299293125045,19554273312933297342194661053573573,3464749758326169769539714886092000103652285918904246971797953217243613,232515420325543793901434006902720680229538646475685771592762320569255423060479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 805104965816138212970632194256442500663121232175457559405346798557033134552279479273844290541372024514783099759612016163372623969482311349557405726638951952950052313746058167776608110028223017313158164760228620144613768935918204950288922616117355402321148508654512490641181587695842887164256551445293126606465245691397878277163415212168355337463974634349907620459441130918915712569679922947815608835851835845723790601770597357427152253615571201913437581111216469883617787977767264654224840834848125389368529205694772982585996302392388537050166496779685028574261278329231946005227421027763847066759885411593547768173633738236870163222457159490910273394400226392262426870109110919245743563888752480799758499907682211426986589324154280933171801674186730360832358384622269432074691232951451092698191457510693134008333171015827447247003372538012971486123480638778930049575224104391075142770727991498344501642460731476265759195063429079837400872391863690970073317185261608986202760065518567373221561911106862358693769343338435030652256569424283057510056576381294759012626788983931659688392022955239580068105591799621808652320260167147983209919385735519822852195222164369688345866070633502811019298852669584048880218881195769293033255605579355223635593175059941789177660669559542530664024538927179354975471524708061896456044813459374218750650530547898311245923004779815116737994437559680635113492267530461097579787946529612786263723654983241082563568427451170892147106336069905998226564141028110140567771316956297258983303675445190557021609465409411045049313456761892084210729414573508726011111154874952344312211740043535569234677028608323430958863862954483990656515520093693406271048825705985669619573975071339723040351763185005079620357055654675165122381210491875811552985724814777300771823033519301926048494247195069210642460301666428826979124700872643900983793480952328206166574801437343637794566556718089390995562484815300298452823612888661745703849928092844393221293327212380664183726484777234162506980510049143045677680893102663139320540999440132892438423560898278306315914904350132577552116880542643273763652238817773543245530177500645671850905328592561949391001455928658383495076517174231387135583398408520257170300387579241830906917492908956548569300486004153824669951968136068481476822126559999367360945429058192090865197715429147814413066562806311979999015642207079622171298207004983252013263312612532143967776590419566498853994515753782117633165089766728533322420855940109294131942271390774491584256389626038284187542056410619478024846462626212233705355743205554477903855422152088954772131564809992980113187831994638383703958522752646208114001492346199039063972046785542370995681521970719036562563690468448114483149567851107648580851319643967126898821128602068202381714937834128399509851314833097654447109968997376217638767713)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696981374021673524558879597248357961181744,6302292201365459293778298271805160746017333591511049841240,170826487734779314463420628250658482784,170826000956948826823330453516627618401,11463802745626226322050058148980397684983212650,1399395966015516978427863582500511125482322,1399399953699504333175482293921691966516051,170826325475502485250057236672648194900,769327895660834317822164830042835241986094871676070741,769324606746720075742316856387760683571269499862264662,1399389981974259644578806896940733720570712,11463802732333135008411347503082024796274699097,1399389981974259644581463318247317480024922,11463938871867789773136047391013849324563606363,1399398624471508548259609390114631686171485,1399389981974259644580577874531779421547358,11463851756923402100559822859802552812101577567,11463802742968744064442047877868792043577944928,1399389981974259644578806897013317594393441,6302328130556603658086026130409805361801595182115911510882,6302370038752150757584214348824155349917231071190100355940,769322779022245097227961473401569680280359490821696359,11463873531671328194088451583954324874073615208,170826325475502485250057236672648194922,11463851753599520735473133272230257130588482412,51628377713584380676100883637615605559133959303630778919431021,170826487734779314463420628250658483054,769322779022245093904323398185249658333634934011997039,11463851756923402229305586945482101401610496881,34156548377993440445260772622314359,310727585979201765403405176,4090307436956430621619302411131,3109858921414632362676747086716,769322778486999989209258845019460956939452794780658558,11463955199437360879293891338496926052017712001,10385831779219303918521697246161794,11463802732333459586386127815507061147453238149,1399409922909314251626405334756666495347592,38874100146902976815930985899448661777935338763627835686991713084944427913,769322778486972754655392745640913729630530348789410698,170823972408967238818304707826030357387,6302307178469130855027236815105502932248457920737176857485,51628377713584379828585421901910041435316385686096737129442190,422941278050567669917937553479039293081624246975207356991104527249,430395450176852902573910934,85080896392756507735118851717140032407,310727585979195169676209049,93912498051697018896548368100528911261590837930907,1399389981974299265913914184862454477630422,1399389981974259620399552058424461352381399,11463955199437360879292681674303162924488338392,310722420656673946104114137,1399389981974259622818142143877408575728624,51628917259783339648466375648066213499077557439949363497020401,51628917259783340228307535527890982352484287914747759506893813,28485105915985271598071,1536052951828072499243646625845782602015310239453658650159186793364300900238277635978084428799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 411798210799918976752909047612979822745016873847965893957449639441554275866926585970186919374626410256336957098331546892013898222003591105302147935708371862824361249483340186233051697473734539447634120273975046358867633643230362609335380102417165547374539969616114335425940476284756915903622433336755360841882403982804190125729583215639131992224070172605787220693296310703017330216152288136738910264456315226983178753931775856366505257035003914624246201457700493936896858414608211558799815596891217933838838818165976437887198300825599391059605996815785934029255026560544577180711157120017737395152793282061152404405269264907898896525557058449721011160620126738151937978113453898198330168162108551733952030084754793703484655994483164766202515822886356750993543470112709277970760271520649717986590627623449536081316869990800650626933970648548186248940991434628176222418311028163526484504204270577734754917153194911433738338453052409597235392090968931430150481191018225058071507280368301883864124519691714279766302903876699103638172225960707633176232496979527241290898489947903887900297883975343896231593014346558550276709941190347529876463169509531820432416892301126804546059108604665719562780991083189783274957039360888679519031158446157559528495658437475424738888167725770097390137388939598908043357594968803055656177505040790606737285213516277203051666072932465049702315173062067333375226385506883794178161970767382668893334874368989561374285317320502262903469848880517842188882505064608617973658114691595638100137523993454451843807307324311569943356452289412961495943752429679125166747335957817639788784379359755965910137669826400364471708833468821808723882802731572157002633311827637482985057489961935434774557401329338535533573187242810728944737804800798219640896119790497351382508851386485272697674562111431515378128519423859131595890511995551488872868197998006735826273492259355470021919407720118673361387740994472185883182001322846124809533361359436619032049213272435071623597385000949621321010414787140273613508975319743668978573066525970766541966015616531708058891149506593174748854423885518779882557623547302042516706918711612592757017430154088351357070159536174140822717403392533403744747962337352621585809921920724367243643454916367112756374162419204133659587128779979365389424307757665531508375752921440924258187974830898829156649946385211895985098077065986028373838803173884079641069258251260507450122931575410238364987216183397571427802086470549816512974702267619726902316299401775319498340234225156043574115400166203221258452755745039035913208999575060536604416685675644895789513405908327947992257098075812291578941503646497979568881175314867151037332109995757598909763743225089724105357277915270578862297940758852789577428318777729466940477005429201473322338038699162335432619360189537909292911939383961315283757017748596316080115584837763376449795910816215426810910762912781489315279060849985420308623185076651758261225348679634727558116251128609500477972940308855477630606813440568361700862281673712274023919149658925204230067654884735347590827933)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399389981974259640952029438165032023764116,1399389981974259620399552490838199595838613,11463802732333459586386129586484652193154215063,6302370042040529441578745509084714787521403409585818709146,1399393307559366940181535902159732377005214,287751944694438015379025055,769322778486999989209340053907800956337998317204679840,10304662526728900088688150854544545,30911660040112826115123107255889058,7700026920088712597139014434122300700089464692256873557158,9367382068550799675032895999681656230904081115711392066728,170823972408967238818304707826030357673,769328260947029780716813374744764340551201861492419754,93912364181867684157971463954716519904417011870891,11463802740309314338904349290271217166877076653,769322778486972762631653215697611840497292986860055732,11463802732333134810313131495630782958585490613,11463802732333134810313129281643182948646497462,11463802732333134810313131495630782960464702647,11463802732333134810313131495630857736919067832,7013468917780794388594474965830194661520558771784938630329,11463802732333134810313129280940564224923970746,11463802732333134810313129280940595009101999291,11463802732333134810313129281751253941439999164,11463802732333134810313129281751253941440261309,11463802732333134810313131495630853336725073086,11463802732333134810313129281571109954197892287,422939670229683239555771857898186440158911060114785611956140125376,422939670229683239555771863346692725107457749818504633855579172033,51628377713584379828585431872418391089477000864809550350003394,7013468917780794388594474965978769232064645841720927890627,51628377713584379828585431872661780004719787676005429445012677,422939670229683239555771863346691670342912060873518704369618398406,6302292201365280740794120101603658729212295635366070332615,1143479256414892538456164062461139528887918167508790472,3464721778521565098440883104503435044395639243382337991997876246981833,3464721778521565098440883104536104810238300193422017306710376591437002,7700026920088712597139014433993492071861165176352672656587,939944692393641674455446097917737761336148783499160780,51628377713584379828585431872337211933459789065623719925034189,9367382068550799675032895999691565795995036161655902448846,51628377713584379828585431872661780004720820909846337145318608,422939670229683239555771857900844896150485727563871684593399409873,86178354915589718806678511321490710877091122739547168659090643,10127499856820280548778636125148197492440756620164312214740,422939670229683239555771863346692400529464832371780118725199408341,422939670229683239555771857898851459864426384376901107485256756438,422939670229683239555771863342704310893905917738593126898798439639,769322778486972761966471191487957352974108502956747999,93911471983275700931675159065077287485589788437741,28383000809648661286427714392359737934376029792967268856256706291478179058,769322778486972761966471191487959714427502143747796374,769322778487010875586300875144094037795685187196693982,6302292201365637694293373830426701429058798350238234422783]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 5099392279392785635359916245552641975556664573103794311793059372746223264194541779299739454366837979168229651864264310468888552248187921578279778598930813085704476717534654775970059683515145798495521348728637639384325624447898411601417251897124686718293232098329402433975458551858574917345433576038324287423231491410475147821152622859554291240785269149721889371718658826438224712976380003143652559482737970924798409621720723190844469070862947850489211137914915418326146346264349399154374268127177737981284424621082336980465165911564343844332773942754168355706269213556762056128609760721833554434124065615460942196056684060694112669268104753184477388412644971773362505581005054836503657695210141309532286720047956561857919935477111771911473645607502558727013524433570148699560615500547729862691953763854638798069713471514807511196656730313233910891363443029500507944987502939099241975668560638338923116239596446328627195988406928857750830783615012610203836036055073254358563499007492653097021181940871147223902007709314891943145992560945795951040144351064424240239275925969401732023648772511121515778899440318773309706617833268346839505451988601847302524236288658836130511607155974126154463033454113462509658376139713783565019017428652359658409258255679341516959552927914083602693733064896717671253125111387261539329292122392357142526527094692107357805017497049588974247358826078972400405494834564585813680281211051257055839422439311739312224121210695420970165184033059102030186719151285799199988956061691104412083942344265617564326091973871527677250206768625130939590065987501313415246590285227363115055208613194905622894431420298100684261085084739091315863344261394805742475718807968136106126368226357116340784989077229337022931329236790332492601021169812485477662524810355850013127602960297934728617465550192773497644561658677491125198143516280723767977573539016596275903642118563725940921004564683275086258658772420662255170414722485452135101472026144524218932673759760394432596900672493570479851284501030669009049685656390717539789543285377414982322740405307855479453559882508505216217747087506517935708801024581199292347251278837447194558357405836063744791329853831652961822876886968067890923173833970140436738453238252204821021841806055081440828041816032121245460050372904529598286373830245423584798723723419440858049485935797106317245404955000504965094126886209495683379084911637089213136536766703253476141050455770884974090574681584130101449166524552082812354858253275467869761488985213864156138563840759631759365894573823023864397782031361343274532321463709709265690759695483330856261442260760313916535005850994454739525219261486550294784539274696441575297447000247372092273099171428034559448727516012607978631308478315007326213147868400914436682588700843213619088288928348199121124091987251631002532034073202989647829703393208519841982681812573567099984401065391410161722413675563857736349010101086744871570693089249439920092182901479066695108983222542988986887058123713205520685)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [30506011840789780536686222638886511,86178354915589718806678511321896418508419043624725612487028337,28485069869609223138932,769324606746720075742316856379297464820036166516878966,93911471983273041339769616225252275764271139663479,769322779468260002527883140874105633026294126944595579,93911471983277694854877717524298106385799849848447,6302292201365280844245278991748292753673576806793952505475,93911471983275036317726784208269078575323846979208,422940474458909971980532405147665900464206607913417462926368452278,769322778486999987215416851345714367764443860913499914,51628377713584379828585431872661730487119839790496277420879667,11463802732333459586393381370424748922501476153,9391901997204653896766629551967474514496841889413889208130,51628966284663543373078245112571928012814184498992048212717418,170823972408967238818304677023598292970,93912542587829272321826928810897902420719176167423]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1748171941763572374030115708101481797295385012483825229002388946358243785517872435740306629287662988076190325969347267572077506801662925715308855342864658719604842188809281081850359595133494249555119626947250620033437178233743884055457372138262231507630948681855583154307768448847859652865981097109059545433425400068480352398468036629818930611690484273696420679964816415667072109733305520990700799276931754303746373613982743059254133632152051148077654904304669450371313041469450703111857863516711964726979488969005500338906661038397579682760197762319651959823228763513218687024657586885744107115426388412701283373578129450847337562514031584960889873528851607765861083328771648283065242241365068556666720805053370015992183236245851722132670204201071696335441165235848872260794025807995339082674667175224568580880601835726089067642508276876629053573941219139974592674056690813097742811969450022958145310094187138897318506658819266874432595288930500243451236765677470759482216749555267703365423455498341164930243318673091066462422787115926293193067619565257148434227795085486647857416589867761160664376302320607322472811472554358397104386608863303645434150844063448678064746768105679434942454822931874031258421172736675916289760099994678699225829957382294272028550547217214731421459876986351854132982683791867316683387474008788189184647431307490957019053828536779903102511113369604375122254574393437527198522596960987750982811103800140855205325185860490279471704775188054377301970446911879158520156149646207859876556061347069535713238974669886716053254778289938011826875889730937197937378791056428750520533404321393736765088872579324403013786903569018816755677387633607093536888353882273563897455423984508465848995803601131122663503333295471546465568879188537199122058214664065777846101641217005153399975865378617013307273608332673833355013066746631876243283799671111721547824295962640867487917088540226615936467997800049014940893495477939738969069287020558534770137830757711089809961226576617073319869860594376197274686911732046455283976188578338396065745455329586129015999671824164836600127043641314029530070040338289392528872361054147961434108232571983182416515581488218750475667497914156625319039275400600116291318608696557562352613665281925372391893594991775400228238587608677385101399470537371556284627432297466712099684144571691909660662568958646293225469715677309698953918719744756403628401338159777058984556041366959252388498974857733237835291540540647824249666252217183576148824238939381871896053717342353319463848975798545972305168146849091357049126510659916057976360068860755534803031758410151722664355572039790955010882114837962900169382460142039957912811775837698250477703251632176110211260829968231687162331627082430858322895435881975997880595676603947602971216493232579367305240378554758440270555870241001483115494964291083377272663075611326993219292901643427906946089808991666190038498411863619712889)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20852535694454008644812582644494660]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 325 s16 12288 (Replay.Compact.unpack 325 12288 336226026958131289707207607533811678758163455616333285895457313266803122503176716848889663830534767434904781193142633466373088122462940206932533957737276350137783029762734618051456715205083405208926308825809689783806577753721167625988432768303164001810395484879931852120112641743732018900491622421892984152942149733681973420039004404611493953933878468685641288499653873186526593047272957741445278702856490297335167072829724630769612959982797826256150448147388917166127514209886054071030016177335165949393194182642813613704387555023113371623744857072878120888236881144840198200826576874105088063597730662223199493136335998073924003297141018246898141007258829615743637007319874558477102637900369576301928390039513181076505233403949913896884280379175572038629196089320760938620716647484440320800289594781771901359096114858137669094232100134011734324543266282149934064346295531208684872071643296128494044960320763897186533971476597976484026165345331396878566983304447837548186836100231235109740653794809179259351438966379622582061225915835719125210240224366203018410605581843381970016932373870900498747760970876312996241046230207991356783895730198759636557889388605052095164692594882278047166178554420104992772000094928644335882057611631077354238679655303477245536904905781113289794707059132490409629063690068069366840752917663554830694272809426978228040960428738623120288323305766226399108382798435552160308493200199805966303582658359273788982445132141758416857133509643238846990948314902428181780677699901420360184945552329015934804375118939517972564861990964190394617061235646206504182139252917424167011484697120998571858515486377181637224106901039498150513321031004806321298175475362873609271868667021485528398582184856806160683745939335556)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526859073247331516127535237524147360089924367690933886517248 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12612
  rw [show get s17 12612 = 231584178501592337526859073247331516127535237524147360089924367690933886517248 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526859073247331516127535237524147360089924367690933886517248 : Nat).testBit i → i=52 ∨ i=112 ∨ i=152 ∨ i=157 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526859073247331516127535237524147360089924367690933886517248 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526859073247331516127535237524147360089924367690933886517248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526859073247331516127535237524147360089924367690933886517248 : Nat).testBit i.val → i.val=52 ∨ i.val=112 ∨ i.val=152 ∨ i.val=157 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
