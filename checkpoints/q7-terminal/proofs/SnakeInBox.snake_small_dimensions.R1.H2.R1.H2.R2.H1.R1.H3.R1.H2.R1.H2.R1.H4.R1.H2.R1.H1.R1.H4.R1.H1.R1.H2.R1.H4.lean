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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 95118293082253))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 87421443301523))))) (.fork (.fork (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782145171)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 88520954929301) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 87421711769747))) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))) (.fork (.fork (leaf 120407060603027) (.fork (leaf 120409073885339) (leaf 120407194820755))) (.fork (leaf 120409073901723) (.fork (leaf 8043618172539877081226) (leaf 103914386137229))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (leaf 53328528793617) (.fork (leaf 88521357631641) (leaf 106113677910173)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 88521223381137))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (leaf 1351717) (.fork (leaf 55528357437477) (leaf 95119098552483)))) (.fork (.fork (leaf 99517145063587) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517145063557) (leaf 125906229469349))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412490009117514285188) (leaf 1368103)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100616656707747) (leaf 127004935774371))) (.fork (leaf 100617059377319) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (leaf 1384489) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402121) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (leaf 32438613270563) (.fork (leaf 102816082665643) (leaf 102815948431523)))) (.fork (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538393350181) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 97318390243469) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))) (.fork (leaf 97318524510375) (.fork (leaf 97318524477583) (leaf 131403384971431)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 26941189333009) (leaf 26941055115281))) (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751783081)))) (.fork (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 132504104607913))) (.fork (leaf 132503030800529) (.fork (leaf 132504104607889) (leaf 1466419)))) (.fork (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 103916265447589)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 134702859460773) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 106115288604825) (leaf 136901614182553))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 33539064422427) (leaf 94902964506261946789871642))) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 105015911211163) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 1548349))))) (.fork (.fork (.fork (leaf 68723570860077) (.fork (leaf 106115557187765) (leaf 106115557187757))) (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 103916399665325)))) (.fork (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 106115557138605) (leaf 106115557138589))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472861))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 1564735) (leaf 34638576082975))) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866527))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (leaf 141300197744829) (.fork (leaf 141300197744801) (leaf 141300197728441)))) (.fork (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 141300197695649))) (.fork (.fork (leaf 7121298999747529801888) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 7822338331541218279556) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 15503794375) (leaf 13490512007))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 59929625469003))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 114912858300615) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 114912724066449)) (.fork (leaf 132505178546321) (leaf 8265082710607389065360))))) (.fork (.fork (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (.fork (leaf 51133264076869) (leaf 48933972254741))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092))) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 66526963769429) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 119311307448473))) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 1810525) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725718556749))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053766813) (.fork (leaf 121510330736797) (leaf 139103053652125))) (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 140202699612319))) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 63228831637603) (.fork (leaf 63228697403427) (leaf 133606166798563)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930162520133) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 61029808136231) (leaf 135805324288199))) (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500738601) (leaf 132506789404901))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150634525732254580904) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 132507057873125)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 132507057627309) (leaf 139104127393965)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 8855513644349823500462) (leaf 141303419363565))) (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 136905775538359))) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955257345633878072)) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068411))) (.fork (leaf 69827243696187) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419804))))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852565098911132447113276))) (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841377) (leaf 70927023808609))) (.fork (leaf 70926889590881) (.fork (leaf 141304359002305) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 9482770506747171700960)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3358995)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3211559) (leaf 3408169))) (.fork (.fork (leaf 3457321) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3457327) (leaf 3359035))) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3211591) (leaf 3195211))) (.fork (leaf 3244363) (.fork (leaf 3391829) (leaf 3440993))))) (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))) (.fork (leaf 3424613) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3219847))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823)))) (.fork (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543085063))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12482723847)))) (.fork (.fork (leaf 12483354682) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10603446283))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1695883) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 13892714512) (leaf 131951059927056))) (.fork (leaf 92369580261406) (.fork (leaf 94568603549726) (leaf 95668115193886)))) (.fork (.fork (leaf 98966650126366) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 102265856147496) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 139649252048936) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 102266124582956) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 12080242740))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12482895930))) (.fork (leaf 13893058618) (.fork (leaf 116560715481146) (leaf 123157785346106))))) (.fork (.fork (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026))) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 14227767375)))) (.fork (.fork (leaf 14228774996) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (leaf 16107823216))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.upC 28 0 [29, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)),⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨(m.pairC 28 0 38 1 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,362878838411282,433251877556243,332092513292310,464033908625432,340889143185433,464034445496346,367281180872731,376077273894940,376077810765853,19596021790,23354118175,27649085472,55572729890,62015180835,53959954468,57720410149,62015377446,62015639591,57718050856,62013018153,459649822396459,442056560644141,512430675628078,477242006474799,512426378563632,398961164933269543421546546,58794086452,63089053749,55033827382,63089119287,63089512504,63086891065,34536232497912903700539,239718501879868,459650896138301,486039173369918,521223545458751,25503961153,29798928451,21206896709,64162861129,55570829387,477245766996044,490440443531341,477245765029966,490439904563279,490441517404240,486042931925073,490440980271186,490440978436179,34536448719079703908436,244119231500373,543221297156182,512434432610391,525628572143704,525629646016601,552017925083226,33021399131,31410196572,31409672285,31947067488,31945494625,33020809314,33020285027,26577834085,26576785510,66311589991,67385331816,65774129257,65773604970,65772556395,67385397356,66311000173,66310475886,66309427311,67384217712,67383169137,60941766770,60940718195,56645750900,302267762492004626020765813,274910391472246,266113224183927,266113223659640,274909317206137,274909316681850,257312835670139,547622563254396,556418656276605,538822176313470,538822175264895,538817880297600,279308438048897,547623100190850,560817239724163,543220758712452,543216463745157,279309511921798,274910926442631,279308972953736,556420267085961,560818315169930,560818314645643,560818313597068,552017925607565,552013630640270,379611858025047785011482771,2317670402008590994683928187030,3723878398533908715133967536280,290175846595386509626740890,295012731564574974149791903,2505885644570463920013420826785,2476109802223759500190707257509,2476109802223759511185823535271,27451673835331179581610,295005647204103767823323309,30506011840789485172599468301488302,23909610725211147210929,2416152755,4026765493,6174249142,10469216439,36780085433,38390698171,40538181821,44833149119,3490025665,7248122051,11543089349,37853958343,38390829257,41612054731,45907022029,129756063437006,129756062912719,402469848453328,411265941475537,398071264547026,398071264022739,411266478346452,402469311058133,402469310533846,411265404080343,411265403556056,31289353326164871090393,33945864629959086248155,200133935993052,186939257491677,472847183614174,481643276636383,468448598135008,472846644646113,481642737668322,226526510551267,222127925072100,508035851194597,503637265715430,110874169576,379619974628471217820340458,257527913381994995692802284,2079954478262363281442927644909,276870726549865660946780399,3109892780192054758674024435952,111947911409,110876397810,114094936307,158197117715687752731464747466059223286,1911609144309572047241520648439,1911606725867492890238977347835,291385511383846930658562301,278084965896596592349352191,85080896402689045516132031130746425606,102286266632,113023684873,2436495720376259463441191375114,297423793991242605182685451,28042366043830084112653,229723062631056051436032270,28485177916388060401938,28485177916386451001623,28485177916386449789208,304677791720802957804572953,28485177916388061876507,308304126367774272855937308,2525627403204806843238224007453,27747218134252147839263,28485177916384302305568,3783299521305122794240196153633,67797605706495997883648211980384342312,2139382857244862184151906390313,233348806621753069284561198,233350725533615477018628402,3723877189608053071708579172660,102823268661,461828407236833154376339767,10304702164991478401066422056653114,111948763451,37192869928888724754749,301056475002715806500065599,19797543375053751772243895710323015,111950074184,3793203041324257920268678074698,3525797111177821447951515521355,301050276302176920407773518,114095001935,37339687195366940021073,102820712787,284125610047548079492993365,3723878399419406515654096589142,308304126367774272855413079,2079960525695456527984223687000,34536232493505190302044,297430878405763610013012317,2436495720376259463441191571806,2466273982050450724810612576607,308303240906033336071000416,37634654943360616010082,1822452069906183584195434549603,114094805348,3733781915305984538622387294566,85080896432399607344424866670119424360,308312391481982579375968618,70456386216624323759461067773664432494,2198811232685478125122112393583,115170382192,461828554846790351815905650,30992789678531565930422283925426547,3783298311641415349487571767668,250273620792726850219020664,297423793991242607867564410,31289407204406810546555,70457359891139638563532955323616924030,30506001937269170763452083643093375,2179031998088632935745348997504,1911609144309572047242594652546,1911609144309554032844085170563,2832560357779561272978568679814,25475914766627096899847914417197447,696982703574227489305465605738508566008200,308312981777792938081489289,1911609144309572047243131654538,302259497341767518455140747,24502240263406274219370601326875024,3733752895034952956850416652689,2416735828444972180940004954514,19797899912666431536179420566294931,295005647204108173386584468,3733780710070000138491606798741,1334044468113315409321309055788152639492510,37635771961429442105760,253228318989209752806616308309103350184,2436488466673677722497690833321,2416716485631858346873209000362,1911609144309409902262846525867,1257898213499594034883698889136,195868859424670205243167153,1399389983110173629679538804381564645544426,227305210955793596409876981,6302355068955407389378756838453076216927833086494603088380,11196008670361636569048104140841674534218240511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3526372456257406247127975558061365939250907861020159242184561088982314873475387952327457147568490341327173647376430540229713116411838956386655446253696355958133693383676516065266708913623048050620599337338871953095086068036557171036185978880513877954519178714277440657366167195645417162982432921092413033562040343547765802884130155295185990433565935513541958175515175740093857610442939158912522942576796874983712913534617353951439505741676368590238122832797483166965517089338172950826320802154222401689269116385466632657428286661025090618256158881929909553456500489727226311384411478304452252138545287046729446266261054281928649866743960260764387849086472317579338192697885615816026475266811233783054098658192079888092656499780497536834336811305804733559801454259526062743320896037997291204223829605159831512750945337755896491692940805744922568558101893673668004138925489157122483941911132906266361084946571185231320888559187339707163441075701094529855314588678941946524571846667534917169781669682150884935573137301486444846918994354625136527206138225871837729682713146676452485889755352792855608232037603020654476964345222598428411949508532184839481779615717793942141182003308136944634015634616603466047038365338297020046353792406076654882739549520694366549335890144221735626386241104564137126649344963707635154323261054643568677497714461600191889089255491313486443143215119609324126748122265795226464496587213683340521791563206605064560360624661084630303630795724578271715766979675005920709250696580667053787441322680873100442811132285376057023289117999844479179857272076955513527127730149593456814191033925003252669920268832258426505199123739421818430258847062740899460839332777089471656797657366916492493902407125279750407910503947585738539865322497952318314388577059045946496865244660781234945436572011537798839299570534215697355056250166401393508337838978673827989164363731543081495265154564387574036213762630139806643905456523808372397049148578707773610306905583075186755691155125244587629864240891670811160162974116883035621295819128783211971171677751718401464850384154153420882215681114599660212635797094208069371264298350166580341750150874258753875351372031215617634374716938056924702967684460833171406661996989541104823878219094323842682139235233221082477633087112398830962583703450373900525723670099341714060887720934662833929299640167006168814790563659125787775169216067271823196266758612515356594820486773672606976968729127575311525206147583853717826590145048399885542508177834199458306985899741756913949450666924460861720790864945924930804976059340911328297821819457478532657683722554532642098332338224688319989252108229230798940867200481271582083567665103475533807090170451308591694615823999731260783084168687457635066399714603738316864682972194957142346543213291790595285504869814135380563468451035858827058390153467544796195807771579203809329500407634520377460471418962183350852699212357185529435671313418798163438870563835040002772374574832548982216211187828904806275763341971922475998097769707481162960803183814528619528663818470668298469862705545035037299892963849233536861725791614302421929830395709058212637120311952362223212574165819943755731935230763061028026551634933404685651908919480659340553792072394342176460573960703275472475114152915445568920300694741955323467018271906906812568153977700925828517632080265376530263681950266161360330978407068353794325353879856160589660046461143490269669305683989793344177500591385859285322091476227289937968338597478628509241032709402376097110171123137291691947189441988678973525425867156027160631785417962393333046441823070580465125892080540115312605580261137298471627449515773835807739301213425958156619085619997596198620149350727807430603599484441411208386682920593762481176850801667048895636346772657948065265769490354615222029686019695073801756481461423979891086118559864321681211503619929388403288690797264252950167665073460276420359703433770131833705508329383888289181736592861590795038885323348503009927008698888229763448540940390558207049730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [276871759909884336914338329,1911609144309427916661356007963,116242879007,295006385145928715806052918,1911606725867618993227567108666,562771673480426666694788280735981083785791128880091715,1911609144309554043844301951590,3733780710070000138483015848575,2416692306967892101700038824577,3763492480676610742045980365442,2416716485631858351272060949128,2436495720376259463445486867081,696982703574088768684406086027454928884371,170823972547628616313476343604241371798,30506011840789780536692826153063063,1911609144309572047242594390680,3367345621852282965716307153561,2436488466673677724694029636250,3783299521305122734857977959067,3109780340941191465814249509532,111947453085,295012731618624760842424990,36749337333016075899553,2079965361398698948907810525858,305885979580639835958940323,295005647186089369313841828,302259497341767517918794405,2476107384224474260752938898086,2416716485041508486718147039911,1822468994867658184605565194920,37339633152170875228842,3723878399419406482655862362795,2436488466673677744486849548972,30506011840787714231125196656087725,295005647150034184015811246,51628917295706320526083536130393539036243314173477104956084913,34831632655246777520819,25475944477188039748974511996179124,111949288117,2466271563903663596975080739510,2436545287220325404174139560631,3783299521304906568672933286590,2179007819572186580172700783333,116241961899,299849025120701883803276204,138859426403806446360785379593646256199461228417966,250569863037254002317940862994978313140,36749391385007697302455,93912141174415698527201668555813050833944672998351,2436495720376259463439580763088,19959772940113096557003625862894546,23909826915584906826708,33649779844097590301654,35420667275173707650008,36601258895891119215578,2505820363166608626787749041116,305885979580635431469421535,34684040540910610682849,33059484033738884518883,257528946796050265823351784,2476113429001218344082526770153,16772098722737419833344466591986353492928369642,4540129834176254956,696982703574187872805471228387572096930800,23909772878986988360689,32321614270791040504819,18580598798834651636898844389872632,2436488466673677744489534002169,37191554706249824998395,34240472037204135482365,3763492480676610709047746139134,307091067792832224892490751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 21205819677872779730404661277533028301660893636650222341695216953239284950957847846800512244143811681332502329719153140452536404350914795544533884359168200766786917934274399462602912930218812411266011643207397800367865478587216808149398510145709109575274760215460552457894417229545936295035311600484127516994123488429941030416434442510119138374347226408833970898848001067841197426837344902790827797463438656641575709270287384843781360419886655615351847836933002605377921483740924687551894628758125036315981673444276541461280571728929376807327140459632572593867086590218159706228457303296382824540914804559768026089474647560547109536022984701195689500440725290030056147866582524851886172602022919133998220978079625210484802634450731916152267454027572607600951087278367670413452329238499324910345845238507773574548467550848300853512514721975542966094883580148425332533402267539475503703945820163916449798705560402432262607250191909970126211227877392711620065455090899737043129351367767326166004495826948942257984804680807792353513550874247749173469011221958488227371802203903249923959416010085318446425163334881551472374764311840949970886627194027959668845587430573529031430051656840159557035100468785661092091355518436754761475012940246791029602744218932036802676556940265981199179953177735558459560941406070766271102013284035265761448905688242334943566175441366115805752245759964600506050037416540932759746359388048252455667089603107396731313103346523038903942723559564325518030205276437282235768678609506712283405308046051681970143551415582449236426968914134181986123926253001075980969146616628899597526488678328489058671357924713603654908707771012664359771475838035499762755390497353512937610245973080737801199911607968267245218428773113806578269697186314350191718853776301938080087514375793884034734824705303702999533121965522888719712064612758886870503589121723736341695379928888562490345518513887702277325541694615842944685325488328056820407797618810154328686112786481816694519823113143835810638796507822132524057287178079277381937215053407161924868682790805378461277401311204281287390178278450081085157436629662872681053923809063268452550716091662011735833913429987414948797072792073162459070534422164897449803095409574234780398533778857682316753619678916170155284300001924136947158228074370971194651925995819745063824593356790816134542743831697238414946418258308637417155823988203062813735893439336113165295313542390594018566655523940543437149617524309374362564221315324714579326517100008698832628309922310143738571771588905023740928100280620191068901484165133743122408251879278694153452605323516549398443192352658444390748955751090959712623644997862705188432045605627967662309231051927795385822274666705207916748681874388810821985618609399893105810142273822002270332893907768704331513030213757117094538376482415885645370398850072045920073288850455278499330819744493368817859047805573710057235857468004833679678473746795662131917689939211318418896324761479668491888984266877330191455070399691623492334446369171751393449307967402730048129976463963144881602965780619389507682772605312942584323093169513)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37486702611429177889792,295012731564574974148908034,276872497779647279658537989,1911606726310358863196350616583,93911739761016083249263579582151725483728261747727,93911472146631842602857373374505457391613687501840,93912810196791595705696882900672285160235769402385,93911472070399286680781725342958028906454650065938,93911739761018078145942556345847943239575749137427,769328991653214282017846841280992784586022861095441430,3763492480381408751883483223064,32174472690159508329497,34535655966782998516762,33945143970446965806107,34535439789602838221852,27451890065298370401309,34535655962384952005662,30108185121534821667871,28485177916405778617376,31436639013189729227809,302259202175839138057458722,355439244482730615270085667,305885389230775280165753892,282918750245189330402219045,257528946796054668970464294,297422908529495076428682279,279289906697023172663088169,297423793973223807016080427,1257898213499540007081870234668,3723878398533908730530352501805,30911660032861337989466484223644719,454574852247050402700891185,113023030324,475123491568991181428036662,93911918166980330274758835358070477138475351675959,93911918166980330274758835358070441096484193178680,93911918166980330274758835358070441065697867600953,93911918166980330274758835358955956882810429117498,93911918166980330274758835358070441019502271763515,93911918166980330274758835358070441087688100156477,93911918166980330274758835360136548503527840420926,93911918166980330274758835358070441019502271632447,93911918166980330274758835358070441070095914112064,93911918166980330274758835361464714076834928137284,30255578934535570723910,34682797512225863111751,11463802732333134978680234821317532087062500426,11463802732333134820222700276511302325508904013,11463802732333134978679025305039977512596804688,37339633152164432024660,1257898213499720155471990953046,769322778486972757978219296665521431455374002619880540,24795342688717003560034,93911739761016083249263579583627537109000505660518,769322779334455526682616307230154293820332602612651112,4576066273292424304,769326433623826635049393334392390758568465210017453169,20447046011897116604632826269275251,308312981777792936201655412,422941679662419220980413059331737840406999157651619510256772060277,51628623005672986683605183002366298185228999630381006966101111,769322778486972756648991300880605558551566942339470460,93912854945284638754763550822034434128585827161214,308312391481982578569745535,2436525944407211570107343934594,264782796933714012697236613,411048357058066173695497354,10304702164988674459872449950356629,93911472146633836444851050748314813102204108018844,34535493832798366831783,36306615475246240863401,10304672454428764718536550725424298,2337458098201018016701543388332,3793181271361012626553894802605,3109858921414632362678089487534,6302322144247101418170983175421647148650161167067648758959,93911472146631840899035901241329174977741521032368,51628721085377004964665391597763690344069388594829742833276082,696982703249649489134464017534816590238899,275662538654002191240336568,259945322155253498645157049,11463927976848575210751142803639052548022342848,34831632655242214118594,2436495720228595419067758449859,276876482834883922386097350,28042438110221288936648,227305653569578170133058761,209169109619915558012523724,264782796933714014039348430,259947093583189105867265232,2297859734160186512993977930961,3109856503120091105275994412244,2991065034675804242282220557525,2129514395926921905593511449817,51629113404243139649651706042283025856767844724771845882647772,93911471983273042232165928225130499287938865173725,102820189406,3423140386208716000,3763488853161210035830299432162,17525824341162468728607610947966201,261155133526676654541411579,222466703393909317098968317,769331914656488945817525242328032026507772763381044478,233349840089919731243095295,93912676392307774827489709478822187571285080020225,27599554059083795338499,308304569143664240955299078,422942081396897359923193069825356511523080418879023058784825775369,10142413177601617588666006243120397,299849025120701883803276560,276872497851704879334331676,11463802732333134948968464657500868088769942823,93912810196791595380970343222550459548476343194920,769322778486972750002445653956912532094041091116504362,2416735833167915194939288622380,51628990870460251152080114481062040304998618099465782159873326,3819512132757787951,297423794045288006176937264,769331914656488943823683248650658217152062172960527666,299847696883178761663812916,275661653210286653181662518,285334093019179959473771831,2476113429296366249257584203064,36159095574643086366011,296215310875440560202356030,295005647204103770776638783,295010370201167567222084928,257528356446190115056555331,357850307612056555664676165,227304768017763046341252423,264782501767774641478079817,2416692306525116194132773705046,19959713518990767974763075358463319,25475914764209097524529881393632600,20852832821825578097031150231491941,1260165177169609706096111527340017896493736958324053352,243021246520722781740602733,37634835091749663348086,1911606725867618993231862175102,33797822254624552359296,276871759909884328860095873,37634654943364911502722,227305210955804592599897476,15416473566350498960768513977292167,247857539806734889492551050,2386996253282290156061313078668,37192960029470452225424,93912185857594467494724047496067977227091335320979,33945143977044304172436,51628623005671524066816242673851661090210515845325852147062165,307104350061043847020549527,3297028587833333145,11463802732333459586390963518803578059233039770,1399389981974259646996658554228387150960027,93911873598161029176595298916623431588444930446749,93911471983273042313295566639737234982935417460128,769322778486972750002445634141408684920891340125509025,27156868263103848158626,37634745028553745962403,6302358068323525454844181656334194039768110822299044287908,459410703171512495842432421,295004614078322860752016806,769331184039501978798901539653067974035999211015247271,233350725605710460357809576,276872497851709278186280362,297424236767143568129856939,308312390563164690628416940,259946208121428378947196335,233347625940143951204357552,411053227052551430178739635,3525804362961725590651708675508,3367328694677325181649181906357,51628868204948928000798262375611381544595302105786740782011830,769322778799237646571883267480480387505257697574000057,4090256657200985369275139724731,10304672454429650288379272804373948,20608176124192823071773857920718269,6302316157936127301848254003686917982634600560416500880830,15091123008167146522075523541243327,20040932297552012376965537136317888,15254224202714187119042071851079112,85080896432395979681468187071650698697,85080896432375420415290347995272287690,2047375332365407684828060050250197219022283,1328590646215161207247715620122427906004428,28485141944798668985815,6302379021506499830883433319830611818511512329036441982430,305886274782577213576648160,769333375756544065147834732980940873390874242710115809,265987294976232021960332770,101210035683,28485195987986680092132,1911609143571648241102979339749,461847149182795861154797031,1822441189426233095544870540776,430393531643407235837728234,297424236695074984881853933,769322778486972750002607933043201258680414453597083118,16308968923225959535192349040285170,1350389322679107626046644106750268573062650,1822460533715320677875035837947,296213834703536110908839421,6302322144247012215190853666798224072407662226905702733311]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 208509938290852222180236398309158130960717188302052336264145178377274596193112886473326323687129000402248870763845382804262230555857816017491745865228786171155413401764871279758952256166203803071670136735180607966488376640051442055719158178944316441201432388498290671385064109278240298921770738806187175162731690369516643634498262940998050320694434147296545632507318625386893947051161869958907518976419025319716326177964079474458478158239264537996484144215564854728483662416020327131113433273140454041759769987541386755948465246472052446463224071264331137412837185074250972229035815727982200340202387806754152595635402041792341261189796453534930577093256429000153059606711599193358851983373854566277775295264879252825035308561146073169920885368200812587866636860826578275565203585021884381726069352767117769209571978804755864189650489278857975077408985416441686506474140053561237892919902990983198904733495144411053811842552914961149255596512015413731221738399187993939604693212125566376160018635906570026396603898809065077499970525370930471507802833607129130909711118316661186663505559419632084990136432225271994302236778303881965359010357883335364986362683255030325083848629158934374299465908089826346654813026071461928735388882928511837909256122781888144724718132487306132874512407662422946636179605963504432533158326980240020649661152867962274254447768346129859730235374127324182807469838284269490679447297810063268418003559008153856935137794293305552861710390451778114978286315398895662783117367519988358152657309703940341971159034072651158333440108268029559327560662922646348551564223357054069723040802501226703858277326376225849598812327951054289508720859417499493101837182391889992535036317488773643947827236000800060202912353374314658924858449600176051910140357424161927650620629188877309236631312006092967166409431127088157836660003365069290678941849146310987520455704374012740495625589029277894621031912807881743780837181329264322379079345626750609999874591378421895611497378501722911099195281305151513902253889428144000766693709333367134885798478065918761888582218160202083513816639742196420309652071748477278704626029192711573714782975431755355774311994878331603749515320484103906963542642531021479625516016612145432925921956242210197964492625522961206958130310996766798679569637302493605933570011932444654661681737348043239636127945519232091910565309559937639679650971872285526737835425841690381697745759896438793683583593239003944274649316925711190064210229372351566909203366291170120775952736795209949789848884038303219139509125006394654223959768356452140716187094687532676798095942443788238762813492908415965266877970835586706524014887053200643653364154177687581378639086669764003775125277886555397543215107263482962302627653895619620353530392148982444600469930647725083169585603827463978250380343730376388646484271603849536661962375057524431533917187519332054147627844871262298297984552761292807442821455952351682626440840057148541074965207957819915011741108046522615980896675120247534216737781905940613323838274070676686489675895097567509380645333594322713387376323867039889661001820249523142437343554739592182489605152272008484139844647627654173581772953106449574260034078270362332901151173318913180543291094132218646483705122066112462868623746326101646047509061793232726680157745446181427874205362262905726383478161181712623450874952513922636558963013345621789154668931865246398626961493410798997652632059888615844716619793273248221274489358300783920587009756309583631426599816259862942000483592902242835991730322763702552281539802621818751958270693242130051214434388793077155672482992185561771292106625274906133236444539865296141406346059090719551381295719992060593943031298494964271800465143925552372500114537252552810182398107823847162241842644710685743478356581912995137146310439961827534963628)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2337464144601003531920529036800,1822466577016127052733388953090,51628377785423763265176352709807267961743963415799280424326661,15659882301934459951446084327216646,268410017024282097609381385,2505823989943959364494886540811,2030464684493664487332731295247,227304768017760847317997072,10304702164988674333771660383983121,2436525943521749829174854391314,276871169560024181851690515,295005647258153567937762836,263573280728146656814142998,37634727007558166058519,6302322144246387794325295134096611415315157458596507817499,2337458098201018029895682922045,2387033729982662174168150742590,769322778486994542031958434027474578870232693115328063,308312981777786339131889217,291385954105731089848112708,11463960643955231653953614696978203807290365511,227305653569578170133157448,1822452069906255648387078723146,305885241656822690489341515,257529684737870812538508876,276871759909884336914470534,301050276284162521898817159,2030447760270347919835995936396,233350430349677100989060749,51629137972071414923828325259853310165855962917197423572555409,2476107384224474260752938997394,6302385006355704837045824055448413523005006416201937196697,2525699947904559663630645040794,2079960525695456534581293455067,227304768089831635495458524,1399389981974259639743103636496615530141406,257528946850100063522166557,1399389981974259620399699488138705838118758,295005499630151179220686695,460619481345123548574422935,1399389981974259633698474538423469656610775,2832589371556780382288448264152,37931063882811290523609,1399389981974299265913618964811704049178600,422939670229704202971265132596033066565443070530111495320562407423]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 143899560164358131399692196968546445259252804355253999104415446616127654378307210731714424204108320462960485979503105150788555527548781776571022619231302713427989890238799645350992743104345452325806844767392898829228961921889388806722712246075666843797340123890739044907889604134244047903305292046778298893441047739848064228159553216112531498010868621870864312619951523931435879175102096759438801589554616807674330365168684001944524404015472564351324431578226587871859495213172710584578585299271985706249729019911719531625433252078080151727941493429556388758640148091274725118366563299828262435145226313362507817981167291476367336647409875709731720299584438151681183219984005660400893504916796135679652573459935214706066302569648117718594041589908197159930721995442425513966901912956208071017787893782723241395344727297794001688162242079894925100188756749594963915059898242881666750031511696538971876584665211513897571703545521032041482692729203174643055960395205050734216592771118664592432081116016529976687755999867232795806838451992835378617158400829546399231705259762032763297411210132501994374283002912286983676094998177270146367148762439658542860308281724667722250838179004841269470060198227948340910892064084674918759152030758539282968779011802860198467162608234743017281944683833423068814994243322222747179448378808893931976671201904137000718705118223669851115481204311497229152781717052042315240231563142612005026614817891319777665613963178063625834136829783980091267883214692251535758119691478912697359469730729830266289398567692738568329553712065897496530921739618153530836110762260878347094743671704314590637146578892963684322231402100777253740252520782767408701443416527819801244504895841488466845358351208609096959998226732513134572614760769084430089993531540699689984506517872927550670158409853348831133268973850007602463596685909101452027200339505356350775853015493477470418829162615508243791993141741587000652163219370175002342807995408134918435848137843204794718896975252534548789819053856357665597384958482190236094718615545102289433558960358034322211126946538640413729774532296886591988435302526842118222336439203902380130835096087133086063459816187108364706041329634389992918230918848412315083470783358040877728461086228971261551042744426564643228345655487432138649018924277350538009866621797224597788026410029930271632328692817493824575397613186979846574123483479889210647641202459375918029846689997924956390096237989793887165716004146384707039905924299343014395865858577219043160740179276519334888081283105242791354945813571436124443219509013829003386015691812033507603821910460952258246861204623773197064626819729593513780216005955873112053829901802531706171655562457420638714075767785202586669415538388262056004884663514655059386676410013225015134930884381405504085546219426677968481548696860043455059279795712374270690389269837027183947269100991371706199317951915544692627689702549220817225790305831661334555586534766604026012649919857078977088726137155807744832249834874202198926231481714966143866707739671045510982274034)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1862055270388235384555915581475,302259202175839142352951332,307093872184388361979369510,19959772941322317524549829649602600,19797969284462789789188843414657065,422939670695591825032518399385224999490261015714095889574113974316,2198811232685460106325556402221,1257893375287558382342231791663,297424236767143569740568624,233349692191672781339007027,2436499347153718307328715692086,24502240263406274219361805233854521,1176403965300683119397456684257956165737902388176099388,380875801507919947671625373587685017284546249711860189368075949151703594637374,3464721778521565098441248435262272057819715393181138464695083618998338,56377825827973983311939,20852822896543123141268934416275534,295006385145924310243317839,290168910709783553533024337,51628623005662389235453676379388743715819848879977451917678674,308312980876996044913449046,2139382853850607218198875576414,1822460534305670535827316447335,2386991416988733892787251746921,411052931922660649335396458,28485177951599009077360,51628377713584746363764211267833728328860428537531928864757876,26714002281350650697847,1822452069758609631605758138488,37635645818847963879547,33797912324418076842108,2337464144601003534117673408638,422939670229704201143451470971609781868152067595549961380532197517,6302385006355704700929554135924216872570947056047044040856,285334978318753916881770653,15659882301934312215355111972313264,36749301304219057395891,93911471983273041745447528531668306203534541068480,301050276284162521898293455,297422908529473087269968080,28383000809648661286430706450917703150482986424437331892547524611423738065,31436548934595548846291,252571494337902819915676777259990653141,769322778486972751996693315633400003550420212561615062,31436548886215157979353,252573441568105699873661650736127023327,20122368936631224314107737525557472,93911471983273041664327793637080687571778175375585,297423793973223808626890978,769333741131953397873239527634985321424122791157438696,1399389981974259639743398856549564981844204,3464731657776529652807818459404151023939356440429696366015685930391791,1911609144309554032844890478832,233350430385732287898360050,28485141944798668757235,31731696813386354170100,37339507038180726315253,31436620998791220074742,27747164064665387047159,37339687186570310457592,28485033816619727231225,28485069849815329577210,247857392611126455057881339,259946208121448173377919228,461828407164722774384023805,233349692371847553833801982,769325702873062414776316994837918204905909131094399231,2446402867910741228296811518208,1990840932863155208015122635009,1911605516941799369802299382018,6302385006356373892068887198552753299652316609867949938947,11463802732333134929171095730639632291413498116,1881891329073755308344841181445,84415795567515961472821514555293178118,37339687182169042688264,769322778486972762631653215701239355988075604946327818,19797543378680824523145540501346574,295005499630151183516178703,93912587189319669139545649772704543555038633138458,769334107622568772573416372219702445896107545893411100,301051014171944261736044834,769326433623826635049393334409316605522814353540782373,51628623005666408811123707439199555955107229260768071319689511,6302385006355704700929554135914310934405024784589501634856,769322778486999986550640584282578605461090934927792425,1285060426521840917223159052494453521684783,3464761276858071026961841807519984854127476392391370019277154918471985,93912542587829272159567666489828058695739907905847,422939670229686242211956418706093902470024631022399644603854231864,307100955878227854523046202,276871759909884330202274107,295005647204103772118817084,36602375751213969742141,1911601890016730553324172908894,259947093583189105867463007,24339961226686310358480019850041698,24502408619624691962260516243970418,295006385127916516320352712,166168915966501173867060172761350674889,93912720993790860404552813282684075258182052223434,2416686261896018120989047167437,93912051971434904404491215293880730081201963538898,422941277927938087786421426570880877505497585792116136014167808469,3464771149885929881681483988170439532248083589034434322415897800219096,151546921076557315087465407751392008665,93912810196791595624359258466370504635843358628314,6302292201365593092803641302068485489899270535073702222326,15416493386689754300513593473178105,232515751609368441254640179230382873712916734735827073366950640303299735722495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1782234527657891010504074377758610475821282344716636056778775156635060064919662913310538806787236595486342316056944177347080336908524219736303781409110457865054292884469936654748519235788988173626101446779369564022173301504203255971287630136979626295156562442502430467561828981078557673672777239964346914903658970561597469930266107975115953250882015318436599166603363693346030807005774968457110212641032760553881258684089658314445157460502887488685726445003396035502718015787304445687070368345339647908363287938330350372887322213208891136305565600503607256412288954082514653858033915366349250001285052173220020623244543609485602444406475102468759321971543923766428017580068637406943917246004123842120668612869440915209775854121490218326595842904870527845763025119691884034238221398112105278263513300965201581883832385368180888958404344144868297759712601997246099007249290459665408214071776574253192110992254196050467134880426656515051427013287032415222135969088064901898902241730046795770429354669984273321658245732928282048738612136462122864416073222528837654943443118794367812776712170813897691839871909756459975860886724273944369039600271743287280313963232051481466247742742562433717292347374082447958377951666437849624674739581339359672835164300643065452541779862945883178738148428627626948128086375033652899075234075665607189151102843049708525636896231842173621921811527188668888674170405263687050694139180261533428451859649102497920599032127620043132270732547059967574413842915777492830324466339887000706030862999508166021170182102758423805767128182362669132489589278460357964002314836470675097095879938436491781511581316512041372425408976630657026577360153334084483232206027852209914724542537534330051547320994114140351829339225692771345632448096163339732915990854009681117397071619157356504066482854571898685620480622330963591405471460694262959526927191352461752179958321323773799102593722038219973634867651332075445172098229522053694318442783073482654817550038282932568023380558265853038894117661824041517525630410070537282399546695383027208010989279088792069168215120070913119464443792632573689412793899281736722386502299059148656170074676800847990707796645494339565676297511225536156748479420714417335653820907414800264517407364676185171952388513906362512448040029894002604805071694302992124593962202635817136876277749924552650034847371795312190007972286538835692751395054928744192037194353070973626947740519053299640303820927992698547872625460136252672828635554275396216818945814937918420380671001768862267771528868444572173267314300640912395703226085765572389216283656894868135075864607772817800446706882999448649048521214833132592013161547120592954580724172005813522308167061203021923118184353324000443547328127030568687055703685381026795787545089112427423172574589974848062293978774010309278734776737796056271947848184436906404328797335707093874948314289454616898528412213357749079569814602264993548467929013461993189049905907066266010516858701695509334590501828996968669384734564763062341920461365769236755353773570202947219612081068620271599503145628605014842955027832019027268935629286099386560966645844729583370595409213198417323496995438887030013904205084943300199555860046673891333239600055831516219695593125761387745423271704765311576638734004767470974893524356698465244176905411423833633174812877053431994625388629210181840700609220555016808738852788)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2109692848188682590625582422540,51628794645170639544736500400175141758265974405228877766597134,2129514395926921918788456290831,15254075620891415865506705872919059,224886768011721136313637551,165507384944386073441750008495074450110,1050918240884522394712243288145301529107149,305894243776030252389767890,2297839181092961383599183141588,5442013464301227563433993512403014267075599070,769331914254906730256907993659004034899347241835305701,93912542587829272159567666489828058695739907906283,93911471983273707089740924574408769064046983518985,769322778486972750002445634141409127606676315563367188,37634672962157171809046,1399389981974259622818142161891808427776805,270830672514492581113633575,307093872112330767941442345,290168910637725959495097131,25475964284228668315058909844970284,297423793991242609478179629,170826487427758095167626529976769452864,31731822944967077960514,11463971532990973084367945530750528030693268409,10385831803403870842890248682511293,422944894028966175145426003724308197507473079865934812712344886207,769330818887110990419804797489365684877598774439582657,308304569089632041884654530,696982703249649497591336151901919766649795,10304662521887589036038032433126341,1822468994867730253194719402950,769333375756544060495049851044075403419253676604529608,2139393737577238715814478748617,279289906697023172663286731,279290349526967332749220812,17039076246625870066642097822866381,227305653569562776970369998,253901431413351854534925264,30830530399284500837738257286863826,276872497851709278186150867,422939670229698215199057069565181829804674192812092728857519856598,310730685032311701722504156,295006385127916516319828957,2416692307115448039885568252898,3464771155109263256029037795973116257789571085172029838292086355368959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 256358689946396037767666175630564909209508097748903528117301275245831062263250354722435025654635584460651354875714254056221573831058927304697035825718934179242289807411930237048369421993392477645307352811120513814603646412993530695035568392778862305969483177316809018197618553557260205649837051913418527315796034231416886711503128300008119843533806353373707720410219411587517275339727365660416461227543823912009262730408588191256628545177422663806161920999741459346461975597968687039900488291106439508741458885476701598636037775107552167839456937020660539778088610223107579636139742219853385027341253005200169986953225959971075870194823926737299750175225263200361426246899499088795096843238457032825609192495626803918706051379178953657519673096805498961266018630649526665463832926012581636410253127151649123697142655131810800416682509645272173661347737605825251638397495737228516975530771490678551375605219271577073566769021390560521882552907137523227479778878331119690169800510578662402110852898275820826511920785813242627641311123447828363680947655869795864621188421246768646041991299144719073688610415802718550320432615848736368425541724655409273269921715867128941109165800617370131371829148567967049694879405257376470416484435016066433520061029260727322348015832694096725318565556955963134184280938789397643976204025179400332118664978861427713176129369795174271274073397315227274137160802812604096715565151728825094309211007424628103669932306087289988468361434256402403219677268557364271638042315442118875133072419407052305459319895658112017399369936892847774875965569470375922075202648519816008760694545105927855858324426039496163113825143330876388754254574480553890893024809402641925037376654719690575144826164707686530217320907112599321127025114811475819479626593364829742003096618967545171446547680834634479167437868081598915930410420046560467844760524528606705699282590302972258935665512413961733454266252575202460107742112262344862039620745134287675618927741169972606112300799967660682696433202263717198908825849159273986964122339496132725631962686030995838285741297687353595739057296560782536585174489657581593152453142652796606347349237395522607322860786809495404284613802695047181303198922894471472556811146502513353684423591544562575171553130085945669618029700074586415887884096202222927235329959795453421913470693852567715441799160210085724056616211461469560642794669648850714826610845625703584073107183134115176619423798736858037461458212788067368982977733403423547543236036185817252815784869097003993012534577700686903046512421042263080481373820622556646937183761497901750766121466833090030400206305920037214423144709540988942411900189076238115141106687838905774320027881716810648847111599256109241933072613460658350163492450186315872324131237502460485750134001064251756024631855722396808588793726639156752019062620166147196863675940150381468840019722155366354351015954803870942816966829714974286529259013245330208397392967794026946425794319723314505301544659248501632)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302385006355704700929554135924216872423373103457367628852,2109677128611036552317822213173,1399389981974259638534177816881986356517942,31436729082983253711934,11463889865222912098753214315276039588717010006,11463802732333134929163842175721887341760617560,51628377713586938660859803662435766307496844308388336088259678,236623192436021264718125644604373081185,15659872394787220599589610325220655,37634745028553745440111,6302292201365325483857935945800287828404546343455019113840,1399389981974259620399699650391437725638142,1399389981974259622818142161891807085338111]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 20876820851571014331243955345149293301010047212955937205731331110437888937456040462872282051345735491226534149195857556310023946127753673007152304877071948467504386988642564217882509143089324888222466853940113471786422595235530085982741111865552268570048452386879233288903941930305065498984848203698475004670356620097609564045269922158219197414075297670016281976278017814438854951816117579980228207339243202185474792593435889888541490737415828815748570761422272478256648712306729225220358029247363766217435043449040750199174074615389865244784062591836270545291925059312690887575070207415131350196475304333675094038843284067940020155551774672362034655615159354088152459979723342703797655366918303226182484774121180058085209184489647794061865246640033175688323512769152014371082049329616061383490876776730987839281702939600797382032588660725702437017979682973886497533997547936300232567848444191828641959873067031417991259899126721042578539049861048146956903662818074732327217898126424411931899556031877518992200593072908660223797509385930694193937616598269509644410198375680464698186877800099022945536810579307550651808710943673206626077300196531027826515761847885435434911125702678981324333475527875590785011500423533408729603249709685659160112789361833015925041940970412616574593086607418526458477501640309293528692869066814555783398127975208950746178247153174733328594637157198533391035217093064321213242154108702753118534900169115501038347625351934550244834474071659389513489730094221564926158993828526712420091292261159166569185196957000203360930348513416052817791389101251395236776305481530293834445449258876689730596920563942061080795799592734661958620840930466400886676993273771694659763299929486198786820470393085162728259499718239545659387075754026199792273247388894185888071848505176896356020682836197840625668323611624585016771666039528473277376603950151071293699509332879634873858319036722014791033383905991455330492163167495980102972982851855355556351263617608226044056348733402267928644996805756788652983709064098829354338660648059236795165436933536697713258311973004115005688772544452279576666826758222092883548286653221888043022909830372632188378827800189356361042850829696438513201909798722204464454587304243826642715141605927603772661962841063962658976768951005188524152161215867572541903961878795393543554755348760242056836010038452543452152205979817120524405284901826479070395816336757871041311397876177786186169958194134001367542411797032812677406618512020747034996885931609127723441178661124407678346273087679483658443369563378514287323167275627226790747031081314339049028133135452424277839306423998114289374527752518423604089564702034373713598498259549419897792669659936231224671606346659166427467303221651614416957860545883081430867096185419236540100586051494657410623011348191114221061539910692836816986542352372852763204408138041996467642051330269)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11463802732333621885286709692577552954142629379,769334107221155359000189713856727408948950772905287369,11463802732333621845670210583806154899021242100,93911471983273042313325277200679795879148254535414,6302328130556603658083367106461257489456567839799144488695,6302325137401250415286550329328998456739843346993591492344,6302292201365503889819524271895251488128969242527252487929,6302328130556603658083367106401827904499602286660434665210,34535439787401395216123,30107680711777067638524,93911471983273042313325284454825369665252198063869,93911471983273041339769623479545189315784136335102,93912230448199154399607602587942781296982789332735,11463895309740782794147291375156710413641850624,93912230377396492649654625452984641616745210453761,11463802732333135008389586247907050322857959170,93911471983273041988806723542253213211180309815043,93912230448195829788155010420733569559340990734084,93912230448203142083594957335561492718163630366469,1399389981974319072954247530896102436249350,11463802732333621885286709692577552954142629639,11463802732333135008404093948182351419735940872,11463802740309314338904349437773046175711502089,11463802732333134810314342487864143964068519690,11463802732333134810314343078304069510850027275,34535493830598265839373,93911471983273041339690383226001643242439124066062,6302328130556603658083366538494359002252830416137398656784,93911471983273707089740902812858139849443492896529,6302343100719257511950180157011774022804265128693742313235,1399389981974259642160955275725873880637205,1399389981974319072954247530896102436249366,11463802732333135048018175205314520216507916055,93912007369944507343294449824015960283443763748632,11463829975526333973967142110510542030844075801,6302352075799429682152926266912841381263905401933936336666,93911471983273041339769616225399849716860816072475,151546921036939606610116493107076177692,165507384944386073441750008493996678942,15253956775020424180203468629647135,51628868252850740513554055682232036098927646081123357090520867,93912007369944507343353870945901658536638921711397,163510703383652418382148109888631775014,3109777922941762106782305296211,5442040692207817740204392500713620205674471261,11463966088473102349352527460353545540560625594,143603999670493544848322349152582539762926999969723,51628377713584379828590876389477730658944180470149161955073981,343795313888130774352295105257681493392401113064435985190432813673942396575687,11463802732333459586393381665662816270461575133,297424236713100378507419614,310725224795960330580271072,6302343096333369921084732047166541074773982515151102156771,4576211425201856486,2139382857244862179753859850215,11463802732333540716024542717426824284418482170,93911739761016083249263579582151725512315564072955,93911739761016083249263579582151725481529238495228,93911739761016083249263579583037241298641800011773,93911739761016083249263579582151725521111657095166,34683500108955326226431]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3025185913764465635198639831511530848000991777237892749901575501336531630582005159448597363634203671808858630418721415271958901693125974307172138809064301443218716500663948141926910920190869204634991472598083952607422589145733044058895299485223398173268329212569796398067671957684876689066413794342616482325484749306422408404644834630972861889046597967699783305100198134812073220208785067234843931720632536938029634436827563776535756593929785464576681851358139247423241113975509870940047982127608592035763347700525920928295884085449523225030647448927182541055236046691153700429704786902363632566236793011270116033221860342230880154084770449123840913134435570447017937757879488708751127775087617400532268288600863242032760530574459421299697289163818026986788819028750210188270138713204956589483794391707275831609376245905819527863594609625133441465679704935411378273578179801635994860934287720008921317807478527309114683953864027505739154029694810125625098180495133502957996035727123997050241810521348042690522102667843807998246479407265614527788261784322293284967323269897250522768467507394626998732768810803760112381469799018088028516017514056726192615458745260732711533311134442466915155060378286819273618138337019098954556976536713112672427003562783599876789372112969718603927951714911316857088376448680379409548792051721910203894182853158923059341683852945995497562004954019089324448424273974654429344533546345668184173431453130726169437669268632700056310017757566163055372351140565335217159803929929838493047335096658930039752440347673826370204265192698462777047451469091921998187003671903395531502327765463349249048527828125926066090866010817647505294936296396096152959522603938387614529924791029540385351451797024500529315496764609819178154679368162842334799797585766628150594719527572271776476515636042723969529824725888205774669447418529577564473226687835846808500268520552132680458732747711570582898571592464175376667687877249167970198507873362592490908329236407893461940368201301634842196565919731596655035395376744929814431560318146266808866360595425282047399068375561848763204847752861828258615194935910988363924108231337619171977504117154994267613911906396893829242035213195586369663738840644337594042755304061848158313381236192999967158534021801101293437868347185159787796025751777806359473089404649090728554241241223053987774980443854515119656719195687560751540072076276767323692483919743598118083523766245174797236810314295225797972017467575841458471125056154928525259096531503513552086082552882309455460752335134308553842735674675583569802266666848717919099119677149379682380199756496576874157981308007294161578732379043584483592610036971898021200612677320173039026399269713238884176349585313011073981163004590252541757514510171811607953214616223852904842881519322629552221481265413129805279142639954222788543755640155929892017784320562586875006903616471818876088065199395565035767808752169158501124600050048916802950739697107069071141992491449526778973321906062819945586993201208802374878482102602161715502966549070459996956311803173224052907858283946414190814938843551406702095446561504823544930503854)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93912230415532047175197510098115222277917314260995,233349692479940542497464324,276876482852898336198139909,93911471983276365545732485943673839375763321266183,3763492480381408760679576805384,664311607286418147382338440656557207494667,156867727846904408840717657774124081165,769331548879497396864860484736007830062011207103684810,15254214270175963456093280316825862,11463802732333134859836781533679475730044035441,11463802732333702975294118080652475137929912691,1911609144161980080254408761716,6302310171624796373608329949132208861680616744800759718263,310731275328139652614463864,93911472092170046030234076356594991862754964021625,11463802732333135048009712724577299192251818364,11463835420045908599763620554461880546305384831,6302361055265489459556668103097356860596562536459165901188,93911471983273042313364900953934141138090216530309,1399405270611398341156145361772339374203271,36454243479822439195022,11463857198117716097993021894295708132263469455,1862087911828140880508190335376,93911471983273042313325277200680030066328877801874,93911471983276365545732487152304439012225942430099,93912230448195830842840309810620431604598057607577,51628623005671524066843473240114803722058177250495135101886874,769322779691267453183879989363722504139927957903122848,6302292201365325483857935945780480787776250547618149179812,6302343096333369904751178029243979323109947062024182309285,769328991251632067786295279603658511702449283592233383,51628794645162966259721651745362631389963154881918147204096425,253228319048638126180440218127293555120,295013469470373315278414260,11463829975526333983873083818279823410718187959,51628745641238870341628496584537816912365732926983207638147513,93912230426417759035381694492308689524655086248378,93912230448199154399855202688895048413356045771196,11463911643294394999198375091375904501429576126,1399389981974259649416281152992495143625153,422942884865919489418330824472847365949074004519926428321549623760,1399406601137706025193267965724804368703980,6302292201365503906157729370719831315218041148424058184173,297423793991242603572077038,51628868252850740513554055682232036098927646171195349637931504,6302292209038922758146013766743772361761441805792811033073,11463889865222912059107696853970509610247397878,11463889865222912098753210773212876680579391994,11463889865222912059107696853970485404884738555,290170681813426985053594108,124962523350801512203106679185605829117,1644403916005246104329327014314133251138047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21442123586183161345348284158295039050836436712203696822324958880889681605973563895967072179701021078664254493412238602143484687565836373775520876315430119045059468526265658083295719480848657944935664532811161139808835587465797874147566356846019633090236531489573154105998691985450389183550805500514314501773865141487210102536344622677451126981191819508744109092837101643137768353130131578429377384107767355324242049951472995081426900156311431118868743222180947018805934594922575252243972264990623379869992739626958101957024545310242689144506088805976492319557182299698554576506412461551088899536907486060553714106445229134334793928098894041485285487733982606964033126163798385347162994089989399981778250818950865804822508001255837245205359911671324714800589330986683921167297975294077482473756562083668645807569026230324125982468594759041844176720259342906662807661550562914230536347083764184295720763504152072079897952151877044275435746256813317864161730080345506757012564431612675946045780615535635496933435820147045084619081551270728434750447176056588625995518637555172545062652436571234816628152907976335683715746562913821637900457362799006233354184674124973837065433779015711481357339245081906454826193548492997883773737827154105904730179151485729971903622557354061481951451206561266002977747667274555326743835402475451796786511501046074344360169646132369634354948325319701597188327597717607914590451998607068366690794198352055142903251894591308719029175634997314865947069916821697748568023523091059669218915295064428793078355984388300779091216562764350272059654356716257457691811380571217669349988406948266464058551686283778344152873144049819126000560426260251715294831341441567620517467276097797002437058211265293796225318784037309875465268606849840287207998810423635002866847521155751525840271128590689581383523550274616305866066378537963880356291013817874586729348939788600735972112802230994251286994562993517369343574243241668050942375517561076387439680640695088193618154076867960615389100419107105734731932080343772539235981047793827079867021851950449039842254349328555322643211531911810047100322099710377786386431737579046373156947522744412691324247209952524627749445566616035846615864532896085115501103345075219081553145684474248119198993176074572469428950723555429130006728079158372949142821748166411824709701845328971693231805410058557765919626479367895158809260908773397187729287604830168118281696243703033193695227939673506055623325114429606658917427084969129584451624761356788207831885672280011667459330564225814426503697944308996986286923532902450645666916146826754543687400585992107801298807421195980228762263003403047512251755610775872345650191921419693847023692334971153332976660043702837647562592258192501479384468646013675478291046240082585822518762036483822789839034167918959468190508357588398957974896414283477278364938020269402530002617934296175006408428835045193122517809537979072618679128009184270931518322212369938859512580416671169482336010329827511384941692606851633446330288007125043598857099932810532873378960353756202932534944107573558001782560540251658344008694528752848668060827482661721365256724481593630)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11463960643955231614337113817319374676052025950,170825270790203095363195193614604575329,1399389981974259646996658554228387150963299,110354346587033774409510710776866018016647541662310,1399389981974259626444919620817074576302696,93912230377396493055401869654122355122490611999352,3763492480381408793662777598586,83315585074506388480140939614575817447301956215430,11463802732333378456725951953434218102917571212,696981374021673524558879597248357961179859,6302292201365459293778298271805160746017351605909559321347,93911471983275701012884054657746160005548225471240,170826487734779314463420630449681736465,170826000956948826823330455715650872082,11463802745626226322050058148998412083492692755,233350282811779697685078846,1911609144309518004045992207167,769327895660834317822164830042835241986097070699324225,11463873534994884961381228906322031657314820930,1399389981974259644578806914955132230050627,11463802732333135008404093948182351419735941956,11463873538982568948735976525033452838155854661,1399389981974259644581463318249516503278406,1399389981974259644580577874533978444800840,11463851756923402100559822859802555011124831049,1399389981974259644578806915027716103873354,769327164374585407480879714301106925997943872338404171,11463840867887660551288739078763012591839748941,11463873531671328194088451583972339272583095118,170826325475502485250057238871671448402,93911471983273041907716706463049093355103944319829,11463851756923402229305586945482103600633750360,6302352077627689554709223629577547906492292468857089172317,355440572648303922357805918,297422760919493896913396576,1339502943121999288230386997679191204733797,3109858921414632362676747084651,769330818128716849686908404233005605405454234543596397,1399409922909314251626405352771065004827519,11463802732333134988597053319616267021349954440,11463802732333134929172304656459169938667873168,123633051867057685853338189656875246482,769322778799237646571964446643750120519847859545842586,93912498051697018896548368100528911263789861184412,769322778487010878909695521831088392611768555863155614,422943688678349341095213690138516319460027206033698575222407046047,1399389981974259620399699632377051028792224,11463955199437360879292681821877115514164749217,310722420656673946104112034,93912765595281257790347362994588462650889894241273,1399389981974259640952029456179430533243898,6302292201365503906157729370719831315218275397193438995451,769322778486989098179675381325763872171552105412600829,769322778486989097514493416528774102974223760200475646,170823972408967238818322691422107411455]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6606747695019415189504642383451057339073522979984149184544744640375347469341791189369970820951751423915470425573436611259322056089014533441229126681691954458729639949112497159287467105389740801844310340307937867002731174143254533339995394771913536621513819295157513832489504570500663722415788680896886758443252538293213179391431825054714303674246314973598681146410936388205778868124551393534380745928282964427972227512913451323263221124139050655280579376005051575399327755228370070258536998295583526254262866305693353268092582454023043485511965962890755099271711588774685146830003916509580097931527563595245885379795396669523573462982113771834398432716641118167829270371656451992408271763618808825087436817386293024678071317969815998566360762336769206169428184738223863330955712604309095856517389323112348009942278270654442687531447794182456570471013055261545286409388470787279234953346984006873040285805269629170147947795487590916495745146661341131994287556546976330312501433991435252446128212377024072933044845778133977373549400752650282086049067337589238305050066253456560431961789575223571636732850365688857511335512063949751376250152383870517150935124336939563850097502204696977725512908072736593995702085019825638650643694176090013131103657912539396618200663755699089721998451773924833729488471032126478126356993209354946046459327113668316345213305110964476572941158593022034282051047386172838414355928459952663606987622113714378177872179859007327028991047543516719284812054911847366795877694572127360797373649267888941056428034853687023684826513967813415212995116336150537277738689513958862622152267628022041450483876883610489686115728423153918745686788759484546457125232756695199358068865283848047790437575923497105150428655750148029084565744215971701536124409773264351967693552829998272486765089214389374655347646991125942615431705159860143689408715612476940431189868087695272703399874781158869557098240712115657878801844264472153177996528316505428837917060591335845992072383653357649503195371752447266696196548139544314153336375024266438120901920635421582319023065723633829132582484769839799769992221029528630002364746350731333694093822204285327601748374322667019764546871970095192563286053670415325001607952684731072714979924283621092315724352606738779232761329015432785070411814936120957874154101555284298503060774524338612727409412333057685821271422935105605230646615079399358908497320422262535103227523788130937352534178828481639789615337888922075143965627048433869763799178740908780602652532860945262548047553907581381869668067364706032195206551360347594940432960798693643559947983328502289966152886525860620430430176567818390459483998434741611918129688472814735192875058198986504612250284519798557662770784373557996246856604816475686905103194960911722930386909078836379890050626708572318782979938903144337479191579121062330790753479885165152404388194768293620223174425764704079692907708204060838840068316002732735116541674344590838315954662808199760317840234510895634769925241751842723391137761600985035527666785027116449428567362446669970936994184550100357196441666179040317577454259115879751313448795284)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1399393307559366940181535902161931400258560,11463802732333134929168677879000326051143754754,1399389981974299265913618964811704050263046,30911660040112826115123107255886855,9367382068550799675032896080811294645510762811500397208590,170823972408967238818322722224539837456,259946060457370807347815445,11463802732333134810314340421450397587760194582,11463802732333134810314340421450397589639406617,11463802732333134810314340421450472366093771802,7013468917780794388594475046959833076127240467573943772187,11463802732333134810314338206760209638276703260,11463802732333134810314338207570868570614703133,7013468917780794388594475047108407646671327537509933032480,51628377713584379828590876390532515020135201669724337736393761,1143479256414892538456164072364659843170960366701782051,7700026920088712597139014515123130486467846872141677798436,422939670229698215929807899119669192665534830154578309865734022438,302259940063625287484384551,93911471983275036317726784208416652527913523389743,93912542587829272078418219825371771247973891450175,422940474458909971980532405148330514462099065849869366456508622177,1399389981974259620399699488145302908872156,1399389981974259620399699704434633255200228,1399389981974299265917160811821626381968872,11463802732333378456725951953055783790943970812,11463802732333134810314338207552854175327233534,1399389981974259648205584373816628046603775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 64255187903835494741786203394282899550321035941016733600413882225207795677183689613617362061943901752749794568616528764022492682489336785365386893593025309050178043958761612136723662621403956592259688031315192600754016148196734730231394901592900898985984616430394772910392984054603942081524745248566946980911516685481908727648305984552886652879350151860349732225963432651198684809492571739899187998800858104560174436126099537461588605413440331428673689909769771709873659501049925977415918472806768936957123251613898833659833646764469659083454534320607638277061070795293583110261081404906319667800745427741387780145634816852221175863607861790599259750686303145345642736877829068436778872231738142597366415219190451627649730742990492141014487709605639116181342731467829672565909274952289913727345620429112209562402799058795845185063718031865689766135577765119938663458559648925713601143107723691469661030963978795821888362624398970210732090844340443661126734524649871786714368695217765190416823613382897194737108759827895920598957620970158923166271780960412479184618916968900443023297957345234054355998059336422065285276305488345335129202658656838648527727432972416474512104284101984641504409371990312514993678495367465159307556130429877809863610914766577304015200466193290139776769855790003048011810057896367739844434534445038438195637999317094205586688690029808748032796955941989764511869368196299273520637309102202143861033436594811165438763644960790096983783272914893911797497199626414501405829525718808687005178801019483090982658502255263357353341976970915512290799792255113079455267642030449130271169462912839820043791949590978751056727911647707602528328126505814398219269030450154483012263828684946751402442429868067461040136976874718363201397718762342514518860370410596311796489400592448612502077101361760571875912931666017522420701191877254633005806539621051615869463925649415098749646992677634889864240893536068035531198664102179980634033579679960949268251503269373944061775441952685005622890433480747245241637753945176208357078374414778212941861732154510428000270566046717501763523868310422348924203809675290191353712648407245256912566701962897783308969276966000154053198294806125381304445645390320974949455996941370447954335893060521026843450240570624199519946183041214874319231402100148288918769027574059116375981608105448198031655992383916178726541087502417108582735157600193758967068053564308264647696128799836528876408619533144620468796899100073170927407811624327419758269055481452305326449638649460393176350123650827049115040101477546031375809289972034705891082574698466186415414204726734166100894048415034103755484274485911319940867953597524739405516192841186005180085640790732779237068067606165820002075918519353233114724115405368514956923671021309370350367455078524133014636788089970772386699262968949781727628225765093208590088848651697686999664128856393163388252407682398804679591092495825493387731516637202202444096638862684651205265855871269935023838)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20852535694454008644814781667747485]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 158 s11 9728 (Replay.Compact.unpack 158 9728 592119821681143239694453554029143089049149205930976090581619637047130398842684151915689041581239390841056309392626976659937062759182114384644301904202702690586957277380094221417657534107101470815328257823583019062693385892973994937084386975400993614164415085439399821988602913639615887902995259553366548397883995402258162132159928140499751390375019754681863569651572450774494362127694614465803611713183356496253089817582774192675498874522429657060453977735271611253679472181098797927405914172419504621584177086113089628011891197353720444938359232645812674670963592079348804214361292880885501215828971243572440790950972530045373081881420639460960913144309010601401653498885757268714773937740445060911939873771630257486526070569729663431426039225789115848294119444851289782860302658779687326534250712124189309757813676133501709113528046260418088511783673463975295689726867183520)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526859073247337225118306061363671593233802165671479417503744 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9885
  rw [show get s12 9885 = 231584178501592337526859073247337225118306061363671593233802165671479417503744 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have bit7 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526859073247337225118306061363671593233802165671479417503744 : Nat).testBit i → i=52 ∨ i=112 ∨ i=153 ∨ i=157 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526859073247337225118306061363671593233802165671479417503744 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526859073247337225118306061363671593233802165671479417503744 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526859073247337225118306061363671593233802165671479417503744 : Nat).testBit i.val → i.val=52 ∨ i.val=112 ∨ i.val=153 ∨ i.val=157 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
