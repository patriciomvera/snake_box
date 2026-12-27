import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 7527046286980775231620) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 18143082831885) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631276212227)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 46730922074131))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46731190509573)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832446984211)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 101715631349909) (.fork (leaf 119307817394325) (leaf 119309428007061)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))))) (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738707987))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (.fork (leaf 33537051025429) (leaf 51129505521677)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 18144022454287) (leaf 52229017165847))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 105014166282395)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105014166282383) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592719) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 18144022470673) (leaf 35736342749213)) (.fork (leaf 53328528793629) (.fork (leaf 35736342749209) (leaf 53328528793625)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773776) (.fork (leaf 1335331) (leaf 21442960056323)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (.fork (leaf 98417767637123) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211)))))) (.fork (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 1368103) (leaf 30239724199971))) (.fork (.fork (leaf 56628003266595) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 8486322024707295297670) (leaf 128104447402149))) (.fork (.fork (leaf 101716705222823) (leaf 128105521160359)) (.fork (leaf 101716705222821) (.fork (leaf 97318121808009) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128105521225897)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 26941055131685) (leaf 26941055131661)) (.fork (leaf 59926672416811) (leaf 59926403915789)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 130304007577771) (leaf 130303739125925)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 130303739076749)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (.fork (leaf 26941189349391) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155307) (.fork (leaf 131404458745999) (leaf 7010555477762724118670)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 101716973740181)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996995749) (leaf 103915996881045)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (leaf 105016045559979))) (.fork (.fork (leaf 103916399583387) (leaf 105015911276715)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 35738222026781) (.fork (leaf 33539064504365) (leaf 33539064438813)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (.fork (leaf 1564735) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 34638576148527)))))) (.fork (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705567))) (.fork (.fork (leaf 69823216672799) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588751548574) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 5302198343)) (.fork (leaf 5839069255) (.fork (leaf 4899528711) (leaf 5839118407)))))) (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 40136939708425)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))))) (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 51132727140427) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 1695823))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026216531) (.fork (leaf 133605092925651) (leaf 133605361361107)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510330785941) (leaf 121510599237829))) (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 48934106587207)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 51132995575837)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701855)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 105785658228184424395685918) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 123709890896033)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 59930430971941) (leaf 59930162274341)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 128108608643271) (leaf 131407277777095)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66527500738633) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 61030076801099) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 130307900137643) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 59930565189677))) (.fork (.fork (leaf 59930162339885) (leaf 110016824881924623630630988)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)))))) (.fork (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 66528306159717) (leaf 66528306159701)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260759) (leaf 69826975260727)))))) (.fork (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 140204578824415) (leaf 140204310388927)) (.fork (leaf 140204310257855) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (.fork (leaf 70926620958785) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3449251) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3326217))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3358995))))) (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3375385))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3375389)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3359011))))) (.fork (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3440941)))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3195211)))))) (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3490125))) (.fork (.fork (leaf 3244369) (leaf 3293521)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3539285))))) (.fork (.fork (.fork (leaf 3490139) (leaf 3277149)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3440993) (leaf 3473761)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3375461))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3228009) (.fork (leaf 3309929) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3195245) (leaf 3309933)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3424627) (leaf 3539315)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))))) (.fork (.fork (.fork (leaf 3539321) (leaf 3219847)) (.fork (leaf 3416479) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3506559) (leaf 3539327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 1695751)))))) (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16912449543))))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11543085067)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201194520)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 100066161770526) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 138549069316126) (leaf 139648580960286)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 138550008840236))))) (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 138550143057966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (.fork (leaf 138550679928886) (leaf 139650191573046))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 27] (by decide)),⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 6, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),⟨(m.upC 22 0 [23, 20, 6] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 53] (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.upC 61 1 [60, 53, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)),(m.upC 62 1 [58, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 37 4 (by decide))⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 39 4 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 0 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 2 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81366276542478,81367350284303,151736094461968,81369497767953,310099059052562,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,50583172648988,59379802542109,182525104853022,332092513292319,340888606314528,340889143185442,393666775060515,464035519238180,85771840229413,94567933251622,94568470122535,367281180872744,376077273894953,376077810765866,499223113076779,393671070552108,499224186818605,21208797230,23356280879,19596021808,23356477489,27651706930,23354118195,27649085492,55572729910,57720213559,62015180856,53959954489,57720410170,62015377467,62015639612,57718050877,62013018174,178140481753152,195732667797569,160547220000834,230921334984771,230917037920324,459649822396485,477242008440902,512426380529735,442056560644168,477244156055625,512428528144458,459649820430411,512430675628108,477242006474829,512426378563662,28725579855,398961164933269543421546577,55572861010,58794086483,63089053780,55033827413,58794152022,63089119319,63089512536,63086891097,34536232497912903700571,204530908565596,178141553659997,204529834561630,169343313154143,239718501879904,204529832726625,239714204815458,459650896138339,486040249208932,521224621297765,459650894303334,486039175204967,521223547293800,521227842523241,486039173369962,521223545458795,21745864813,25503961199,29798928497,21206896755,56109797493,59867893879,64162861177,55570829435,32174977212080062009468,195736426352765,208931102888062,195736424386687,191337304133760,208930563920001,477245766996098,490440443531395,543217001664644,477245765030021,543218612277382,490439904563335,208932176760968,204533591281801,208931637792906,490441517404299,486042931925132,490440978436237,481642737930382,552013629591695,34536448719079703908496,244119770468497,230925091967122,244119231500435,512434434576532,525629111111829,512434432610455,525628572143768,244120844341401,244120307208346,244120305373339,525630184984732,521231601340573,521231599505566,525629646016671,552017925083296,31947657377,33021399202,31409672355,31408623780,33021464741,31946543270,31945494695,33020809384,33020285097,33019236522,26577834155,22281818284,3664450022650534889795930886317,66311590062,67385331887,65774129328,65773605041,65772556466,67385397427,66311000244,66310475957,66309427382,67384742071,67384217784,67383169209,60941766842,60940718267,56645750972,302267762492004626020765885,266113224183998,266113223659711,266113222611136,257312835670209,257312834621634,556419732115651,547622564303044,547622563254469,556418657849542,556418657325255,556418656276680,538822176313545,538822175264970,538817880297675,279308438048972,266113760596173,266113759547598,279307900129487,279307899080912,261711418069201,261707123101906,560817778692307,547623101763796,547623101239509,560817241297110,560817240772823,279308974526680,279308974002393,279308972953818,270508584964315,270504289997020,560818852565213,556420268658910,556420268134623,556420267086048,560818315170017,560818314645730,560818313597155,552017925607652,552013630640357,4107749085576597735,30507002302834934255472677865918696,379611858025047785011482858,25962752060549764298613802255945964,25962752060549764190503218990452974,3723878398533908715133967536368,33945864616760112255219,35421892403824187412726,2416744297419774144179768430839,295012731564574974149791993,25962752021863252519119547878772987,218841106616742743149580542,295005647204103767823323393,218841991844292096164040966,251482546378130106297258248,311907879299243541086212362,23909610725211147211019,2416152845,4026765583,6174249232,10469216529,36780085523,38390698261,40538181911,44833149209,3490025755,4026896669,7248122143,11543089441,37853958435,38390829349,41612054823,45907022121,129756600832298,129757137703211,120959970414892,120959969890605,129756063437102,129756062912815,411265941475632,398071264547121,398071264022834,411265404080435,411265403556148,391706724319651455163306293,31289353326164871090486,33650536567599693697335,394124871286943072905269560,33945864629959086248249,191337842970938,200133935993147,186939257491772,200134472864061,472847183614270,481643276636479,468448598135104,481643813507393,472846644646210,481642737668419,226526510551364,235322603573573,222127925072198,508035851194695,516831944216904,503637265715529,516832481087818,25962752060549764190503219527389516,2525699939344351588937154498893,25962752060549764262585005237047631,110874169680,86178107729,220047817025446136090661235,37635807919851809476981,379619974628471217820340599,257527913381994995692802465,2079954478262363281442927645096,2079965361398734984301899256233,276870726549865660946780589,3179184782133857213496648733104,421299992073447497243403944633815795367220755855436583142358422015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4786188066989526496613098436282691781908671769256833115627647790714952792437604762177193308779620004702359709653042477427048923468320510048408781594749129398324976882926357427238007190788997256654196249593421026867403197822484492069949567841491861385828672178596478549234393562053390394073657300673193105422691995235705422264964834226845555309195115281372264265831012445908495743109230910513137957558095261527218592668750491463854849550623003269338354946660021516974552001989980183411562290602402866807672484892132908141006258714032699683684112661812484472823057671469169083256235457813235637079274526371204033991405117683468008958342245399237552682920868213185801804959070987337097245609527101194463831080460816704285020177752747758499938231930506268945296666642046042768994554442064958104758185832998243154170781544694097594283289772455121022582104850362757552744050035027695412844173448773527262815052130998173150108402739827020046151916218211022172835079320840558169854726926502533689095779039912561595830051014556346209679015506436459189249120379942698846269686046436549730214482302114585118784156475437152258868462093915445069838280982320964047970815823386492316457494351724823598406636554901878613157178356170063782693370272785928773064463893546870140468809298997274656011664049967565998088466918370810982920091910825616617375463386901883454975929863709868260297247515471955379208343930041528279354723169401168239267730093723024971315123433018004935634589029498788281714526514315813583716228329843058470092860265854289686613407462104764460794248013369875923930724362513553394145346022095225557839805151565937327124398630607561929741149593169199873545112680581204738976811433307419127162708103654815145418003421994903740277748715445248499106396583217213478316835243362841096420636031682106972632677493842877415095602310711532907682743851889251388221337435011137086628123096370549119617460699404971257305848045827315921339633160859177565730791454709280311730450576449271226101719391958200367917071667722717023665983390797612242527197776833477298908973066505239844765657378697354197743075750804430371355507509375400019276110890826709901858386203970300693760262513992131148238484983255333866842832628483433464222882661658545437199026521811255669572366183145632588035945193611422692988239733228629685964958170700583752922203026868914309954527952044437644141644492553574556755597842707240320740880747145692069352600610682392600599606743201474692994303099681757546388799890594171312473083842452839190766646434225649498259623369581491520911716360927720233382034393988259477431486593916190432400410686812401782278061315061329454443378392433939645157700622393383012386472346071093225826583490873768892207040364583550726102096384875543875315405645831999787506212545841372547536715868124667399763783876922435392312246915103141137035174072610017867903136198787442066753197633513364502545980357617057476464076081258624320300335076163284745308280674713516763686719793640989775639770616461485568389821955465694605420038020506642226902861493649103110531979382153864611869258371072537035315895837081242663163913858463617658043420944875213590106362050348681240824831603326789506895791020200193724857685991265755903658599463948272855582651332954809959395062030502223822438699975279314703291421939998347102753940732536448087861124568525538380415819616931101717720730146239384176429176127601231578840975788117441773006425978052100290181566075340729168705461325454684711442176869067977801745357203668402874664170243092678045118183044485660032205189089443913413763768713179380495424333761576527407680136987180405485831233591639987463363318829444838718654826314681313310911301203030512151931923818466693066561817923775766037359824462977060228781551157880819191101988236358624366161622433806253635631526704390076054371670463413579761106450624083186064436933665056700797232330223771625998711619536402083225111437321330628395899317215932054927823371457041030044191757596578534472620589548835832014913682101643287932877595238557026162290959088741184299859970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [6277859087371523792868766585399574178529915929456284701187,111947911687,110876398089,295010370093067964573848074,20203726429766389912307142815322640,295012141304800008190693905,114094936594,28558900489821163078034899138744851,461828554846805744978694678,473913975381508598435877399,2476177510334555939557612818968,494455678061052546466845210,2535607095586705494856107430427,2297839181240535331792960918045,23041778044314926414897535674815007,2367220645020199975997378335267,295012731600610359648588325,2060145022143449308805405741606,2476152119350389026210031047208,2139382855178826834701491671593,116241895978,116243075627,3733781910583041524623104545325,2416744296976998214624686019119,2060145021258005580073207730736,220047816917339945770521137,291385511383846930658562611,20771653705709708026163038458679862,461828554846805749273662008,295010370147117758516138554,278084965896596592349352508,2228553225847193157073919119936,31288614639056880046658,291386101679666085457367620,84567364168,116242747977,2416750342639168027681126224458,113023685195,110874038860,101210362445,308311653576219430940381775,1709784646780773366659653855012440492937812,113021522517,3119763651097492908273139454552,696979375635865440794415236090395668845145,3080069778227238724361444069978,478750269027835068952154715,484784271504135513069195869,3723878398533872666537954611806,3070237586602510439716137669215,101211738721,37783490022612003590756,3119751561396466806824579043941,2198811231504886504404969624166,162185370026511246986551563982979011175,113022505576,27747218134252147839594,2535609513438380717716632736363,37783417958417406104174,3783299521305122794240196153967,67797605706495997883648211980384342644,3070244840157428127491185906293,1992894264339822927009259099388007521129081,17038803896423976533677224471531940460506321530,85080896402656397139494066357909394046,302266581756288517379789439,3723877189608053071708579172993,111948763778,309522645611327497235796612,37783526058004213338761,3783299521305122734857978090122,2535592586410618522293267632779,2139382855178826834700954407564,25151445801896717317554086385226381,4169529558678970041954773570191,114095002256,2674044785940832235261180187282,3080149578991026791500423828117,284125610047548079492993687,295012731672674566863458968,3723878399419406515654096589465,1881880445346907620353327534746,46773449806549502104435078530350984275945695023776,2535609512110035022419515151009,2535609513438380752900200043173,297430878405763610013012646,2535592586705838537843216519847,2535592586705838537842948084393,2535609513438380695726400180907,3169281252668854067275066938028,10304078169458791172989369094705837,309522645611292299977790127,1733320387077744297390018794160,20771713137710892578834817741558453,19554471362786811105982609728344758,301056916859763688808911543,302266581756288516842918584,307104350853677382243488442,3050406367162458202950262493884,309522645611314291016176317,304682365432396758632141502,25962752060549764298607202233389760,24339961175909654795021939850646210,23204007592449161808782309384983236,25475914766626949163754738743677638,25151356598886822673028004585444039,25151386309447765522154602164425416,23041728504950476403144989771961034,3109780340941191454815375233740,25151356598886822673028006196384461,86177977039,70456386216624323759461067773664432853,111946928854,86177125079,115170382552,461828554846790351815906015,30992789678531565930422283925426913,287752387290192786956325602,101210493675,285332469561573088397005548,479948568225676996370371310,4288379048182891887777912722159,101210690289,479958604479581744309408499,70457359891139638563532955323616924406,110873776887,696975387951878086046353748768250269405944,3060266366442401038075685769977,268405146651463656569279227,1709726168700643943845543476688374083588868,33060294644285462057744,115168023313,4139826251733796487500073276179,4612246824929923861,3733781910583005487027845075735,24339961175909507221069350174233368,30506011840789780536677421982454553,25475914766627096899847914417197850,84567102236,455783925748717205942375198,115168154399,3119720129029576518541408604961,691534197451419366315262964140858274222884,195868859424670205243167525,227305210955793596409877286,3723877189608053071699988222759,101209379624,2535607095586705459667439325993,250275096676392127540925231,3723878398533908688737902826289,116242879282,25475914766626949163759140548285235,250275687062285475521106743,3080101211478870072072065389368,3783299521305122741453168022331,84567298876,25475914764209097614608468057953086,23041728506161468258095874416710463,30506011840789780536677421982454592,34156776173469107190387181735416641,375985080566203897487364930,3367345621852282965716307153731,25962752021863695313052498836362052,250273620720460315686310730,18287738204281398575428935275923534063506330452,253892933046530587658666959617190630229,102821303126,696982703330828645146361929322973008728922,696979375635865440794415236090395400508252,19554293094585450660513369402807142,250273177998602546657006440,30507002302834934255441878655406953,25962752021863695313052498299491178,3109780340941191465814249509742,22717170333585490824875045145940847,22717170344465971189690463112794992,2050237874164552062214156882801,30551087140883816682362,1742383307688740362582105116774653260206972,111947453309,86177649534,3179160593728676871368181158783,374776154674522877107835777,30551086949545167262594,3109852885197285618142229107587,67798417171261757632956485501488141191,127895220370994013727906730510039206600894300590986,257527470516024240295744395,30551213305450962228108,3050424501787622185336264856461,2476177510334501825987165655954,114094019479,113020539800,86176994201,110873252762,2416686261453242189231721452443,3793203032468739777818263032732,309515560746393742102500257,302259497341767517918794658,241814238730091270764696483,109799773092,2416709232076886589510595154855,305892030166741407243735977,461828554846790343225611178,30506011840789780320504639868670891,2416716485041508486718147040172,249922448552422044946299815446302036912,37339633152170875229106,3070233959825105641224507954099,21156343287207419485027108847382823331461910313005908897170672205965258025024008578036249813093473485868508080245054527181818,396608182054239486254582142435701517444765969458430328234170029055]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 112007627986201743768606306301757824790324389883311839216559762983430355374062742250457202102799780459987390275935296891319714154283330225077530007941535401912805568704778711289365773782459055582471236594715310225492790666016692273865949946209666181554506372174292488286542869656197344228383368587776031930622315590946029012824737187876063340786722860412757431694287593666311291746193499457705877252516070394934060885261038589067159352494349929497993194544091809040380278951285012291144959975069897797942619618464427296269590149534847729341976722741994254507472344255440200122450154884578596467555199134162941000980778139042881746658884689347241043729510256171066454978089406411046458013407438382178713016165667025850465169425898517282691137948349466558747981264336951711957099832359141510424623175646651099822575516937605984291239073539208946588345976109931861161384913771262972594198352038809460505053220732054869486456292586883858819498228272608360568961821534641277212949886377928871046047746299169078917999840849325694951661730045688895810645504236710679331594288673713267571472156961950505659005983163946681288811701956737419152662206288570295935542907904806908502280793663863882748028762189100785943750963588795880155098058709458584556372837071168864091776598995128766814969062050375635865337450240530602340653989536967973987024969233841282404879970241315971360196425088466350522856464280332217267443884371745524329088088283094950589363900816298394982789357327412100822937289927541785602931357340231000911464410350553222539639162041317535386620774890760436703905298852660448284684081109122809436319074969747865447735395342725087692802919574397159059044274501775886488107596671972821056821044546304042984700665586982498087354092094723291416930743543240907383664948212422061700410814108462968688850485221777722681990178178829021277617810938489573026098978819373275852841801582707677721430101069133550413362365764550273163038070934025086761811373942386094234206910855190292263891245444451514325600870717324586276419594599520068435349291188192298033205596252541630465660295314106493860383214205493981153279972174087860013812300401782275590780963329184176392349620026304855544162460060060570048657029171911560392064040793021983378860956216779771027928141372095651818737515281191758029875261949289882244968113611948182121862691590437150922656921882275309366861226474235242722457011268179377660562818567797621580568438915713704087710655289060855607616586006599896087297908786179836399937282162184772672065777025158951669067148324896716388955288972432374446434314295416040007254323453756595904777330781820511509720141075540537353804332715478906536482311972501242529916905807481871350629486587579931163675308978064634343827256274319544980100037186192934177149395095401581327652215536207780482631851303500519007931512158454677277280950732539285337065615067532761478458974120223136302488707517574089673398266546338717806026732556266042070583598209526850227920906446801007577363407355996154407095576288378334136885805017578928638138197234798558539704332345987463886612401612256788771730892234901501001169789452146246418063979582642608324712782002500493344708136095146609963818927328418087933394056528683261613199694986513248129154230715324595199113776118282670384232483821017580908814559202733769131770548771557098343496173298771929683413459847007024997892391356471612053255521413030390085205453603790462078064103775626315080308183009968577995475497216704751267346592609918373420436713177258609306074272168853847120142377383500880460424998613220799588882477407304068842961583139832744259805534108194119727964319244072257090541777837484441270115036158728223769276038758178230044)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [51427093616271370864243990005963153403416996870963046111941722,3109852876785534289526578058332,25151356598887265412911167240442973,1687938129792211113576514060712969029588063,3179184781248341435964895007840,37782661243688307364970,24339961197672090489566137200579736,4080405121582948001594859328783,51427093616271370864238538841952439463422218358208836418835955,421290750904495070120288195884619894253138596336816635091270669816,295005647150053978173773305,388074338762350189234427386,116241765883,516739858092474968607524561859853572832214394592822787119516653055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 295360555786520949102828145313688504810762711509552217416127469002456704097848668460362568960581849090260197357887646774865467326188717737591160745948871406145061431203161068997233777716820535510752031131053740459063543570170944956636939679642991232501682674513675383908804676193148838219300306174564287680170455065725929351002162428326693931290687270504837023705033729832152201279333062758614339963824675450797809811091708117687139583278644381949015012115902331667342868860987901053727272833571417945989361158785386544659349087206137709697133763865282239020233902965387354385069351677362667871230967675175827995755071290222296760507488811071642705007625149614983553532254292266834287460903645133991407623154066080836451517149701462597179516973576551339796332566796883941141045867357519705611914323333847839908364903946371877164560744015643161845166489643592309717219485542015957047301709041135160394444559519446167099751274753232964826574583921893574948645419291370244830916159427133333069110254941276162672762649608458265637831527738058381920675300487388705268143903334614672147164022287898182605556404116155233993890993312193222328488705635922570035626397561211376678671721661340704943156641531767266005929665426049675192012419781231208197712144879808837263896716001280662480931884447682634619824373336050704477729732844166107078766196704162790089415311256401372043780523873403313461710158554309492231921203148706982961216428678574762191839884069523040276091266158390014954876355789931757788748988767182282783590070091571084968119244921755913061666298229239430447723660196148343190500376997621565061473852714096384614076802895438862462375801522041024510406770848709558498622957552410122814881002882958192296653536850974619617300612231770162028414263504065128384692900803085593889501725943609226087681663903904071282788976918437791050982411729857385278590634757782716912679220272274252615452299241146401029200649226741814394368426248832826461691645877480847752762803427421233286501304270245214204765056615710147089564989378204374416381414927284446040185094965390687489308171892172845758446454051425681404094188636460878981786248644604743574333148421357969419727786038348816694989215874359618792132619246297917885066167717596893972138377002583763751974784280226984415467519122432401889601442215075241336728374447080899152985241565229708488543926904310425422781236533870260438459173320068541426582779645768262218822739351868698227368285558073462404510376658887683884720919022021278450452986586299816278949151425138362496395320807099806369267338767087629877217172217103525825540300205257085380393963551523746621528780609774994832265191140147019637697421250468547370142655216064800157244408543475162367460542076246043102370797150968169440159003891914621273659957680681462947854844939703810717516926)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295005647150034184015812121,3179184781248341394178352879130,23041728506159402222755220095014508,3080149569840360739476367480429,25962752021863695313052503131985518,67797605706496000835523644320311875188,1897360154602034039918228174908133827538164141030705988830508138835105400329508471,34831632655246777521787,111949289084,3070237586159788581942008256126,3624823851101936661010415195775,374784271350003903954097793,489630011036498777707058821,3783299521305122770042350179976,84415795448678549124518348053125011082,454574999821002989960435340,379620269776376397172643469,23909826915584906827408,4576057476125529746,295011108088938300936132243,127895220419994674564521869248765150071068923041428,33649779844097590302358,35420667275173707650712,26861378024972473800346,26043812332008439020808281221011099,23909718829193849738909,383168100815253521239532163320635263188547134939371166,34684040540910610683552,33059484033738884519586,288967363785980987213878948,37192743608169986168485,23909772878986988361382,32321614270791040505512,3783299521305050712447506159273,256314707179050564649096874,24339961183164980600127593654916779,3109852876342722328979213031086,37191554706249824999088,37486702611429177890482,436437274973455094019987123,10385851581424081578169382155884218,25962752021863695313052498836494011,85080896402675740690495679971961870013,30507259758095331026126583596062400,374785156793719442012575428,28272977316672187996761171867395841810998041838545276401923727630797805254,28272977344649984174100171067810450587522287784100833164419899125775898311,28272788574005641654929270221179361410518886641106454360125402033714796232,28272977343003475182307844984094007625737278845847360035385319682047121097,28272788623376805127829282314988398488322563385836402251377951956775376586,3451292826676515478237557272981758208179070062191948178849977389192907,3451251682433963015518168512141600643509149758391219989999373228349132,28272572917472180737164251862169536516537937281378938293336511076644067021,28272802093476106630625423064976338205518124497682319353753736012572301006,231611678321573298295179440311729427819281031803053762857209506230510348572367,28272572894432304449810912885058665253473497543951074035545553204832802512,28272653787438149969410375437126655720327538010980475405553150048024303313,28272963859735917684469796819821753822869582840424576097101009861527475926,3451269786800914682900888080319041013409047418733104667175372173776601,32174472690159777060573,30108185147923100735198,32173968282603196323551,32174472685761461819104,27451601799733551109857,34535655966782998517474,33945288098829181196003,27451890065298370402021,34535655962384952006374,31584104809011551475431,29517529023204852635368,31584104822205691008745,285340291935891636538873579,406215605132538870822868716,360275537912893099765470957,423142632912737697581176558,442483380261475680100226799,336094069753274360757032688,319167042423459685991585521,442485446314837330271344370,355439244338615427194230515,355439244482730615270086388,423138205676134613663028981,285340291935918021595535096,272040779628476411782600441,253902021312832249476519674,406215605402765843581376251,372364058473490014717515516,231610794736276292385841309959669112926688788198735824190770246199452439058184,3070244848864345375677988149001,30506011840789485046408510727558922,493256788495342665231177483,4278468282136083506145896503052,4090253029095270880087980480270,4090272371908672979719595071248,4209143638755366494641562392338,115168220947,4248740792394188442878695839509,4248757717651027156438692468503,113023031064,105504937753,105507100442,475123491568991181428037404,106578024221,106578548510,106579531551,106580711200,107654649633,484794307758040261008234275,484794898125908214825686821,108727408422,108727867175,489619974782594029768021801,489630601404366731524511531,109799249708,109798987566,109799708463,3451258265255759402186447686676246854995211017090275936125611899000624,3451258265255759402186447686676246854346173909773422482559299857848113,3451258265255759402186447686676246853210358971968928938818253785831218,3451258265255759402186447686676251507374325902710437781146111885350707,3451258265255759402186447686676246852480162504789257494033182421784372,3451258265255759402186447686676246853859396079285782392384565826983733,3451258265255759402186447686676246854021655356114995755776143837271862,3451258265255759402186447686687144530799783288288884480005109309151031,3451258265255759402186447686676246852480162504789257494033182421653304,3451258265255759402186447686676246853372618248798142302209831796119353,3451258265255759402186447686676246852480162504791323637462433266571066,3451258265255759402186447686676246852480162504789257494033189133260603,28272707708975181022711379449251825125821124119926829233180354023556814652,28272707708975181022711379449474892467503008436511755969837745634116802365,28272707725433039031769968869477600188810709474029634612537394717348763454,28272707708976788255024714205221251891667948552250381942773017554413590335,28272977334772737882095151792558285480461711164368547471540165847821489984,3451268141497322732863353164483969280157084157148353547712388131624770,3451287887552010587335859024114159968363143949978741150670748314933059,28272707708975181022711379449385689486708885943945613096747152187556009796,28272707708975181022711379449251814234126926658326166659385302086144759621,30255578934535570724678,34682797512225863112519,4863953572553267018,421287737650459802261552127214242802815275664403983669962510079821,421287737650459800434184453259235371906815511641221351261197997904,421287737650459802261552116317231693370535338338573389784245245779,309522645737428285192542037,39845561740338169026391,32470161148247404025689,231611788709084803788006939858139308284145571081790084306143402547407007684445,423138205676125801732085598,1267804147680352996499180033888,9817716331555491812103613364082531,4169536812676645655879899420516,2416677798529620899475105159014,5709578821958819400758734010613032421937911655,287752387290192793398777705,19797969280834683930549271726266218,290167876593017188353742699,37487062721259959588717,299847991904976554378925934,494465713594297782285440879,424348016056649290152482672,1709728828617038356393683563682807192328050,231610021713707404424377073121827678946597559460390268298031284165817085630323,28272141490852386407437395595632972786882837554971070663226551117487708023,305893801810869576514279288,291385954105665107338073977,443690829170483356947781502,3451251682433963015518168512141607956047978620549867958245562883413887,2416750342639167902335458449281,3723878398533530386369204688770,3179184781247963065413590030212,3070237586602510439716138194821,249922448552422044946299815446302201734,30587141450182345047163192283666311,285340734711818994744170376,28272411106774304525942435638097529690159488662402601369973357515407005578,30587141450182345155275974572283787,302264663006639271734515598,30506962616218127946426125511301008,2476148492572930182314990344081,3819512132756707219,25962752096817538851023880478267284,2416735833167861145145346496405,2525695107773648276458404779926,696978712644490027189555267240234031290266,2476144861072528324441068771228,37488252071820866033566,28272707685935706690548463104397840402732328917767725552756243310234736543,34240327906621554661281,220051213280179667255105442,1742414542274605278140960888175974121740198,3070293205897184004040505759655,15543085424699097455101402708053138297861251215049542794790896320887101270813160511400,270825064199759061132023722,256314706512447436019898287,183777976401605026627983280,2525699944067294602927847086001,249913038346299138246847887147439757236,3070293205454462146271476520885,1897349296995267508197848592714696230610632735218559576676307275679997638346708919,295011698492852656843921337,302267467019820483630143419,69999967348293446119139930087057502749119537157909056349778608331563975497735082951337852332166518716,696978715322273227600782983254887592302526,208703562655783283247874723706804443074,478748793378407555699513283,5709682305021128525822782831440113041165555655,35569592490168375711689,1897351107571797139847190284158952809386393327537729620890254889380475220454709195,2476164203885642158507327035340,25962752021863695295038099790010317,2525624985795799388758018594768,222467293797830244033664980,222468326869541567297984471,960870105320533989594700417983228561342978776192587741,28272141490852386358397538287924529319415732686161176787426899207075567582,2476109802223759500195002423263,1897368296895957076072636717393805721269317008559874654710265913239448611573372896,3451189146832566715093508409251908157176855990185210585199499331672034,3723878398533314149815147075555,3070273862641348312204681222116,2337456890013122228009368131558,264782796933714012697237480,308303831273901288814614505,34978161647371867461610,1897368296895957064546672482488381517536717114010721946341909486186761950768044014,295012731564508993519982576,3179141250915274771736566568945,268409573888093128766494706,411048357058066173695498228,290175256011325970941253622,127329866721642175828653455861754634035639964450266930136169395958631048981982964440012794,2535592586705838537851002165243,285332469561559861776783356,443691420259010822885677053,25232525848965277569521101042522110,320380396290450693248194559]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1116998231656346136795021471710930483656040940103804649855309730710296620507967101653502920277953283551990905725574861735099966098478342020621215272534494877027228309595551477619352661108730470289381360637720047296491032817207864735577421363524447594850514424397126371408598641636953524444854667196234940473023641021833409897304084711598104325474290170749777407466406580081600803575724907957348095393513008460863104648940735575952691239924370872535539480523483249856906088212583716601575843319358612317964105100707794621600843186323771760152134841784853808583932149178391011915308332557308219060429257224214575415408913393988358148658370356602421266487462472113585220389371280382077823843456726035367572321646856038343530578282013582710168416483780431896636923632362882978366055486801190245618854947012477602684052648758718640683856911108185620457221727042418215580120625185563287859425506542701538170009202546777670303692415074200285492695015520460118409173884547632019192416118267145268151773179154417546215174510140769932267152036498447432594423573623617081140809109789721742343148574261174201511725160937578730225237612168687004415209277768308088500359890464484921258005490632870676552137872013673977186003032852375460706691213192679675697616345966089446976728518606302947846488259232436276589834023427728766465302674951781692076557033960800361765575988296526178380070057862194230663339466551233678811541392179283701010428481556804572475463230809483188203433424069065298916803430983244576602172598634078473391777399741627614227697564647152239229816962070028841360847156454152722568053859947292180018431902613434008484014569801946915194045700447617237857301970722075089982632753367239977622947335652435445954462772175229500858538957937033795354975310352170626732369560099029318427150620804432544208305627561539294299963711041229840651365207327807539723078852341154197741810670595452274371408838928661159098108642925604236079643300066701809490253531577005558676146384956177458621912704966763663081143388458937025211486889740655314634048351927794615737537074953821292555564226640809841023535942614963214512929869656223200151765212356458366544312523113706044600648985653482144569302691182163826682240225192335574175121094118723647439346978014352683072177684590118737000447495953662979335721985308145896760076990881132443179014805678309534181055901663849524340109653719775045763890825715945456104204810810567738668494381251244923789752950406573727140192539006441904655277098580590246646669953620487659221573035709551602214369802021821074347608054570452736545149212299961089784241531522882361324589592423464970418053577790927429378610834290322562048830316549571983497371843079684663212173384094031490663731693269667802445892300489360118240915184987610197752478896032729361376115289359363622871398201632539291134544577107961880316727025016011460535786698879448022363667264032791860956141055786250471575077599099620393210602145526209727657163864275793021831179216064041218886357466337098386251938430725250436004247538918645598887485330547105332877433611739468757668226046885400906364768468424134141641395065346285480767890310325999145412288933566496393404705414317974783531909271397869110873083186316248569206376119719552144534079565806131013161712250602389922241306848801069692512705706314530874366557283481775045593158823492866032687484586823792881577234039848589492986919054679951422756310688046280247817798685855931810014545820319677833219768505322104460800058864002487519976287280025391294559306554927056159826076618135983581371645470864629397816334649842536515669598347859964900216617557028544772939258047714232717200216580991060996491087431061027672977517265025933922450938894901339663009370654911160576461739884136989313319380414589808577901547218610988935879034797761490878327677996684225494886451090909955794477706510398)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2416745504574418062178744145922,309520579431788082558932997,2387020430027524740010880669702,28272572917472783338930848983522864752322565217354884119459179623957305351,23041728506159402222755218484008968,3921925832277013384419533461514,27585225980556892053241344731944973,37783490024808610928655,309522350535433726526887952,305890702469599640033040401,15543226264069497273456110172999423559480837736723912738737299918381910379236516861974,3109858921414632362678089488408,365107256982870868519884826,3724005349912121789189585639452,309522645611320897482627103,291384773153545293903960099,3451256621960987091123055702794599508434426255585078101645068967254053,4107742508908419110,231609579934539697454895397408856974410882850380862634061750671886164473845800,1897368297227200464090396446083101078216201592044249003056964404312299385020913708,28272572917472180197695889557933434374118296023631452305440276982898006061,231610794817167650717861313677249097362657588090200221922679275458187032959022,231610794749749684102455947521238896031122659588215667443384906412019193649199,2535609509748491449034037270576,309522645611320900167079985,231610462913188531788676108846426819369418067957490072851062397490381248698420,37045314008291889780790,28272748158769213625065330721903482345740846986757434910641492574050621495,295012731672674566862411832,2535592584787124932802786138169,2416724951802412882353000192060,2337507670653596706381431478334,295010370201160965587343423,15543159555158796828032788147235104136914397123139436953147812070957359677035711993920,309522645467177112707242049,231605383160464263028231854139848069224225375943982937857198006123926674905157,36455018197933184129095,231610794709309763499545089951151985076720880778729428830777352988537220143176,34831632655242214119498,28272492006362369485430105768544818530923819220736126595929243399748491340,35126023839124121131087,32764840562511371802705,2535592586705766480249178593364,295010370201167567220512853,3119763651097492908273138931798,309522645467170511610943578,309522645467163914541176923,25962752060549764262578405214034013,35569087794527936714847,13955308070362652726132898336479328,5397134272916944778554550091983957481145276513,309522645683378491520424034,193451598171349688572156003,28042438110221288937573,231612340929675678243636484674955380687417888916469061703982259531884241262695,15543241088171349110333859241076310264090182736428179863024920565124998471102055225451,227305653569584767202826351,272040040677724198036314224,290167877673984457310771315,15543204029274597004714063167962219874068226439629053738267137993079025041577786382455,2535573241531037006402480281720,2535592586705766480255890495609,1897368296233308528838182338792094956208610700855047672943971032300467589919709310,2535609509748473419229479868543,2357324384901662488107598420098,14929656121781454110424799922886790,15543100271420236247629240504154686805084750491950110507786111439629684837580121479305,67797605706495997293460516603259197579,4288335526114975498044570998924,2416720116099134423836301367437,2297859734160186512993977931918,309518217906306064357267600,2357324384901914691888170342545,19311171596153290128352630305921172,231608917151189436445667751811331329995764864425091249269691808051433768392853,2129514395926921905593511450774,2535609511667114973284484847769,4209143638755366494642367699098,309522350427382521721100443,307090477604956506113710237,280496766211043776005380254,25962752021863400093087530717976735,2515686400138556622119386912930,25151445801896274577670918630054053,28272653800602989897002153269504180161832512632143623432118680351230826662,73112570400034631188710815706995169448,1897345678823816612934095690174742227919115755039989131244828378297341938227910825,23203690676168195185877944975693998,15543241082743263616477667363931177124043768802941123624320906436777773555931769903281,23909772878988867475636,2387033729982806295956517427382,1897368297227160001130318099629906992861536737643012017094281717928464111914358968,231612119898521658402580147938034203126699098737493266774668969313919059269818,2535592586410672580881959852219,3723877189608053051911195859135,231612119992907800814860804177912157651915031416529622603787981389840794949825,24339485792427016597706669793253571,231612119898528242027747477021193098545391420480675800240334497416165289007300,80423162107667693217504048820547000517,85080895838114635599865756829499791559,33059303711606328694985,25962752096817538851017283140065482,691534197289001589638953642132495634569419,658843159579349969531205120253056537893071,2337456890013122232409830594772,229723357652873638582655200,32617194543530491058401,231612120114239074126293208139875087192340029798541821684814127109820453394660,28558900518836120726619945607928044,3070233959825051595825124317421,421287737650459801165425888326364609657481434248878497561796581645,28272141490852386284816798046592030808558145867987875767054704025027909903,305885979526585640750291216,295005647150023188899535122,2535609513438380704522493204755,74445287386268799915788224592718534932,309522645521213711166445850,305895130138592277502957851,2535609513881012525482542340385,270830670784978366701148451,25962742118343085810029934066702629,25962742157029450015565003040397606,116986019511631773278714811225905174824,23041728506159402168703226862934314,3819512132757788971,25962128096456822802563099775244588,28558890586300848794977315641628973,2535592584787124941598610725167,2535592584787088910602568505648,1897349296553420942269916560957474307285393783440037620652336004256188741230434610,579285906007988436431581652728403278976458865303760303301979674941,302264220284781517201021248,231612230582609031676962600835039326465713956024835010895503271494646435322180,34979170576848733149509,272040631477986096472168777,15543233657573553328028737071542616874124635315748341410589493950540466959603018406220,307102579966246302905309518,302267762492004611255802191,285334240503053958726719825,84415795567531677508404396564602952019,285334093019179959473772884,28272977343003475255867630945656672826937936149062200849084797546860026199,1043081790149563389776280930632256930904287797749208101799545041065099649540640033220133296473,85080490189924980418096507144166087002,3070166259093691409269766527323,295005647204103770776639836,295010370201167567222085981,74445774203715786664649797383481399649,550804898609266247932789832295062168526313796029454696,257528356446190115056556393,272040779520321841877621099,3723878398533872664338930375021,37783490022612004641136,3367337155682124784364033808754,28272963866321753029157813009999042680788575945932441363712393410675382644,3070196483124643542324197759350,34978125583382422362487,231610794830611420139033989588422168784227083057628336459613838525134694947192,15543137328506742635534356979467010372977234621188042045664295165018154928857938827645,3179184781248305345582339823999,307088411101201899805120896,30507259758094297918360070739728769,478752777568851908727478659,206050948077412309664923419522236619141,33507511276721658901699567054592390,27894846130026611874184,10304058361208794047365393947498892,2060175245436675758910058469773,243021246520722781740603794,34481304688683962324103680413309331,22717170333585490806856248589949336,25962752021863400093087526690986395,362693684952237913229597085,15416473566350498960768513977293216,37191897052389272590754,1897338438173685787888406712773876954878185717764189613813583256615746461823310244,19148456740462739556785849406527911,32616690140372225661353,35422018535405181606315,1897366486981738947886345918629100477748505689049879861703197059151771252693047733,30698553024673011177911,270824768637645866464057784,307104349142298527921117625,2505892904176652344478271347130,28272977334772737882095151792558285480461954553283791291585253214836922811,307089591747032948176329149,26861720371111921392062,421299589358007572158973183840901608985201063294326795237153741247,3451256622161927906441391049902545972013578648789480764174195972020673,29518339688731844581826,51652612997558112590275,3451269787604481784744998634998743707039131048518134610299471442909636,3451189146832566685158300542785991718099438849686750260634944573184455,37783526058003408853448,27451944108493899012554,31436639006588096059853,26861305789239030290895,37783489989615380240848,37340461887071689808337,28272141490852386284816798046190590172395240976363155768178438976463346130,231611346997318608388455521904268984778089056327505871351079025824961554979283,442483380261466868974721492,308308554216915279507200469,308303831273890294772242902,276876482798848542256011735,302264220284781502705277400,295004614078322860752017881,264782501767774642820323802,291385954105702490733386205,272040041236183747312163294,309522645611327484350405087,309522645521233511772428768,291384329711228145885452771,499298908349725261288806884,454574999820965605759785445,3109852876490368361153159928294,2971186667866548685143282325991,231612340767886374739817431847121519944820032487807463323679141423537892268523,2812711000024906160495431031276,231611125480834533075444109126161923148830528349525274455682872023365748431341,1109328479248702872074074790382,2812711000024906160493820418543,1267792054142494204109090363890,4090256657200985375872209492469,15543196610438371051046504003331817464148385688352219935872200573275014619010427689462,20608176124192823071773857920719351,9087618921352024811390322480585208,84415876746671973370733302711711668729,166172810535768285987940306368754326010,70456386216586847059251190246918003195,67131287827721168169719828957738572284,15612209523925131172426983630989572082039036413,1017711554404873293105251045721857102048736365873601022,305892915610443749014706687]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1565285721314444450665469063855591718579442888570485562772337235044346600418681569358809035409685806974950982331389384718481246394147358524170781292604769916813566346309069455708174110783867109005252754004523807018817278169311841346257883662705658056097451109455555356187164647442701198107834622661704666192675827174556493672453631585101352813904461558234796684979532997604833034757620951402319198941251560310179448657831495953369184964060064546032506090251767539302469324140086700404636335707398220166059244038089359698243091358096608420554099760859939499287860427041940399321565354264518044432369777189775895281586674963833618712219825876016539728667201009182126270344138561234947035885626473453889795591850665980838096301284762925130497335332023019232969665439592326057824457374098590501478016240864660625679453695552344333174433373772435348505021501070682326746460612022759597665159397871453284333166911034075898966193501491867199651045851211265474811803988029545746297262597409512935062691046418881368434234617839896551316500021957579661800303234997993389604413670373304477153640481670421158025726358608680566560803910999581286382794071071061930555112343762223025843208649047222420094600848935878624656968672851871734977848536955317566163003758352673366359263314475313555335450648379285121109824362413471199698140958580947034631719696113669167081793852489637154510426872064282422800381328121783858253609907060948115359445204317067735471373134443147735106064089803505710509638242419325663250313194879022634406411983991708160717807813942580766231403848472971389880099604304622346246927904433788176939765573200896543638219389749279353018597316476008277237288607608437868474215244099889561493640094584083349126449734497165506124965488999929519502852262264597799563821359142741391594930205216742415464336110074258241069648784879272902459432571320445060177026157202587204056941111787768891488619703633713544764099992576522576107940753561670685922675818768893384812767199896768467606301443011235401399348381863531493125939121715954023385624273965386178424682699967982569134440801694914073210162846929181971852639353394657374602984418920960911113335274989187290918928132563552824238689908034225125122827733085178787402237634304444826626909482499320402905431913520122865296242704405222909241947785809626332580446524481678277749902469206506446528435529954906369836229595812276383777281501840026918160967951707574258139600194088875849206908492523510087423383060525825219032749077042517073147282636715747635498304355220815587330211667142433044043509099743285528711460011390701322880149761977023689497516691777976477163313882932953728143318034990103654466099440876405883468412293583423681641030546424402276960754892007816400747025208974439058346088649848529698969890575663381535536894401419987555119665522630658328577051515466294018661221027164164800553269453782691420535384703449267934629439376006672875298477245562684867723310145856671808714222940046845447065046798099880624294711985362508160618492958568225280743716520310258115648319222997621687683426952212296429295023311044350486749719376470283837784063209811373702789883752457539855719806464021639171161888299933303847914735470410090053375727071762379470782316659464658557079460220406372463502138311452941008231819742999264836002506724764807368276020738731659313191861735422434179978504491817046268513290021476015551066282823922744723966147209771481824357116460727838807020430871877160332688326231415697267085097990899508008195970417333995001055671706688629347457294147917914057538335281989050363261430473239251038400352795101424062337187877645457693828908042031247640258042587096406210947449592905843384837601391087636200321187095923388700997318739675497314602996741159636411997210477459518012493075350709771720928567515303746093338243990312937804722464439895137371261779261072228480198956411069736704094449869920771351401509375936331578607394)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3179183572322485750752964516352,37339633152170874706435,211586961295173613380835844,226095842306254599969643017,127329563120339500224812508715176239502936188363299186989310406707080090202771650958498317,3451289524619456567293330305692119195438483425443237693383951743097360,2228535088418015971499210840596,2505892904176598281485359749658,2535607094701207700931704887836,2535607095586705494857716996637,2535609513881102575485661977122,3179184782133857213492353767980,307102578254860852318476929,2080014525801965732132583763304575209904777,461847149182795861154798220,28272640323920063030747432049230255541197105883370382655306464105126075055,696982698705854903083654755735878830332603,3070244840157428127491186432700,2228535090779487476296339364541,37340497948865331534527,28272586346427641005119062463576841706907734101119541642369934130389195554,212796772756690750714387236,10385851542738602978499239236574015,19797890041790804217986280237177666,34536502762275232357187,290167877169581299045276485,1822460533715320677875035839302,374785747035486605189782344,10385851610443466391306522017340236,461828554846755158048349006,15543159555158907296437293860784159669598885754622620411316708907354962771954621127505,3080149569840360739476366957394,1822466577016127052733388954451,231608143926406137131899606524993919256225333099281558371743153990308767636310,2525695107773648283055474547543,2525695110135119790055116446552,28272424586747638101271314995560362995443888569059843611505785752806923098,231612119898521658402580147938034336991059986499317285558532536112083058465628,37340209683300512242526,229721881895328943919569759,23041778062448813961316353404705632,379621450331966117467986785,2387025266911683102404143881058,276871169560024181851691875,302263925118853128749947748,2535592586705766480247299545958,305885389230764286928853864,295005647258153567937764201,160191284663678515975019082395018632043,25962752096817538851017276697385836,309522645737434879845342061,28272963859735917684469796820000230565851118420839394989450249111400782703,32322569069099636366192,33059411971728812841845,37487819466750415641463,249913038346299138246847882733287086968,290175255597014609049983865,23319422911065019685755,307094019776269566512962429,307100806844889060970699646,2307781386147956292213910674304,291385954105731089848114051,2832519253416520878227651763077,309522645665377289028508550,2971186667866800910915966475145,15543100235230569753809830414437593595361782130543933515261710163793195048687383780236,19960089892662723320120210279308175,2535609513438380717723344640912,2535607095586705494853691022225,231611678321573300103352539032901301129994388973377764898756371625476352809875,231612119898533178541934389072969945333346448987370114003240278711522617629589,25962752060549764262578407898848150,1053714924651991962367140609291533174364189976364358553,5709682299035464655925693517395745534259501991,10304424798714567805537474441616296,305885831898583260891945897,28272963882774990453791080913529645526736597094757726411290530549708266413,84415795567505076860205812265299778478,483584496656866072398338991,2416716485631804297076852038576,83492838321,1897366487975846495242995842730456336758178876240149996682033738310789178443340723,2228553225847373301059550747572,94229994421,30586745259802338931347782088924086,23203720390355915493850629102050231,309522645521213707139390420,309522350535468914121022422,51426725787409643786154383175196765001319567705638506892467160,309522350535444721643166681,309522350535468915193945050,2971255575900451019048085756893,28272909926677542588342897280031096791806856389070737048776405797821127646,3451189146832566685156107041330354617590177654762328583308044610673645,1897368297227200442690600589040735822258970531703481344756568932245169724206259183,421287737650459800434095097818646803905013506104170602318803606520,127330231038771996472894014308332233233850045323966055925361533721554132774053107288349695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 65791725596077323448067940283079230307579241720872183077023248421529425049605453313055714561580313227880971233885595386458415889647933918720150790451585191491830607953275456732636861517216977062104184142907990371421742152660567774654440962676559487850611598936122372810200065613364547965095230605155963509739318170059099519698681537575709996354421745219588577817753518809307784126477277577694640059928733599343828756612572186025006681358593744292288973769822860621142680245743200072112818465077296614627992696008123002841151466371164840371498478989987600769280451963115650837929427160078196835146250792872317345052083173604385792527876312256402499921736018957227256960305609588020080971212707503017192507991609636999210148574513918115668520281534438826259715504060025347948548673434852399423075891845227603178482057929830920154084860625326976569517868498542372092015787090047159557737559548351990653768434984449615985313252950186773601462609554475898709696920641906376683298548192595785233297350642220058442668551594188551696133590236596237067523418132156179661933373691958517050153763744608565439777265721311971983246691379159534484544012596498026171431135021337967775531262844292295679314048790313287189307450702187175838307461236319565119198092325159715872798397419175390909142443973089233375501173310801767264160668528445497975568556761995221010675873218950344039343916209323548312364808480010768647669257210091977524984262046695382812055820940450180346724808240805194953855871815146679159972047956581296770299062493163259802638327059708100046425444799713137585858865818274458456173365687454646926072366628896451942884437538656818684752224945680335520738620369959328425407285761479943694853476818479878325377932946034033819153669782514795641736621110270728432923133687433112849914417868370498831635394381127038076064416391580039396997399257629496380881381588105162925246821459756669860669509954754060980673533114485954083772713582504229007878543345204520073323705367313328178558863984808935812816314516905677435656469936820162778547762386026394954183586949807508880163218389741395485095050663001338184698549553403102980658559908562037294239029413894414709264868909384556311012131069941077101776043732703244967047427795428358519569235688146515157568153466072703216741958700007048535533840041904392730193564015755610015235466594694533028220129722702983423122835904748895273344400688320681018952286366131818235275783573423050235467234272632273659502334697860682139839696454095593263807406945350403844287726105020213809313531107904753613868047238379731251730601862585020057172547153480033435823096395579552624713585897164562638419101509438287757230609348135733656700178871815300610285179051751223514126947014734642394111105773550361820217110026481252832784823953519870752942469891939364784753124379386639520464677959596527886761069220225425331748205060675073193853124767079867138235170641498292822937608646476376606870004908033381930652466094378151986499568399142523759424943984664059385059525701149175403227478190411166938527934117327695965208002262184122941011875146971602795419626252140363975520447348981642703359644477621758418871719740629965492756954478398681626727803994723620005032128617616743271589593121625228472370307737686569155159018576472129124310404246625575404111923623409931403431148717447948954039962716678)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [276871169560024183193869356,231612119992907800814860804177912291516275919178353641387651548188004794145839,2693850619857224027070871641137,4090275999424091667344141687859,1383067061293505664172038543856636641680441,3723878398533872686337485446207,2535609513881102575481635445824,1916655063575693999298098441904903649041474,309522645737417289002294339,3109815400085126236027799641157,10304058361208794047365393947597894,3119687488328099291270843735111,45749042318667342388297,15542774155660247328866547931148446817894183113827468956789402060182047827429861563469,45168479282544281991658198469603762614332073313073539965345474047228714064,295010370147117773816503378,2535592586705838537842411215955,19797969284462789789188843414658133,191031531319292801675959382,270822702007711306288634967,231612230582604093556229993314653314907535523869985435431013877842488866020441,23204007592449162097017086804532314,3109849250008075445639591140443,28042221911050895465572,28272963864675645943629795808053410463645388796783619124680288946617228389,1897367391607584417166069917583978176585123253922924781472948285892026645869403240,231612119898521659406916425599903125329515102817839237596789685776163407830122,1742405238327671947866955514838573896342635,15542774155660247328866547931148446816432503032419364121982674973619543363422550891628,44285055750155089826866549719232303356416708712442686442776604925086538861,44726767516349685909262374094418032985373579686661591182307006475409693806,44285055750155089826866549719232303356420035334653417626286579577250552943,44726767516349685909262374094418032985376906308872322365816981127573707888,43401632217765897662074900968860844098506293386215608147225776476604243057,45168479282544281991658198469603762614330450660880495921837408025732848754,43843343983960493744470725344046573727459837738223781703246203374763383923,358260048219437831977957533698049157695276565420017757257854238121449801817204,15542774155660247328866547931148446817894183075714513741163061923827815184091091967093,231605383093062748445071994232363206442024914576146449967540931721592822471798,28272141490852386284798827420942774223878696123359614660627382059307801719,15542774155660247328866547931148446817894718358940140119771246928016923049482587937912,5338490727833477139144503082305926784087121670767646893501100443212921,11348474186246829731091752082465006531308181101446500108717244877066499057460390273646160876018810,6277859087370141141213960553743264619473377182491064835195,295009779797226828402891901,127326405883168746118074765589084570759728885800875144510270252918281795125569005654580351,56377825827973983313024,3723877189607782855722345995393,290168910709783553533025411,1897349293681943944847143811328888707482309880988502700071796002021382712665316484,25962752060549764244564007510252678,10480729452903960010118774514333625984750832392231534211139965786525395506769290857329387007843465,15543241077314073681554916513113146139423150127413075855426913408195791317836397190282,1897355631142237411138176107124755033642694646622469112220359191976969748205182093,30505942512520507732433790361705614,461842574390338143584492687,2416686261453242200233012403356,85080895838113426231216180445368458431,3179183572322215534766731336897,2047298245255517274712830180133924450868424,1709784646780773366659653855012436197448907,2416686261453242209030447602892,33059159596418252840145,127326405883168746118074765589084619826524957599250815444727168983566601478579832376990930,2139420334092826162652007111891,1822460534305670535827316448468,664292329748109851069134687919590429301973,642511599809138600658772494793726065515734,3080108465919231488580385447127,31732093114755835895008,2386991416988733892787251748066,411052931922660649335397603,4040782583748739252703300099302,28558900518836120564490359022722280,26043881727983313431868122499685612,20771693319791555742423152992591085,92966700533734029157103633059553333504475614928004012497317095327211722425706166813077385680311688430,162184315222353895374032518914072780015,2109665039205212408040506629360,25962128096456822802567497016450290,3549170796561997043,25962752021863400147132920974187765,2535609509748563508813944888567,2357250631572120734163748756732,302264220284781517737893117,22717170333582096497840501618285822,3070215825937757376390993779973,26861594019615182003463,231609027349935235113935359701621487301099782851516393042192456428506273291534,22433835009961551109393,309522350427382523064327443,26861305789239030291732,28272572917472783412490634945085529953523222520569724933158657488770211096,421299991877156352002955473100729697295797560214020848934108175641,15543100268704481436247987805163256809404661742815876872098052084911056670058775223578,37635321559668350360859,309522645611279106643565852,15543241038411082397704978653648171137171811335955795778712692824791229542997104172318,31436620943808122166560,302264663042668083249224993,3451189146832566703119790423994262595731112095393246461016727721254182,30587141479201287606885084151323944,257528946742000473761553705,28272653800602990411950586919886071460218551275217378213145950891736472874,3179184781247746828859532418347,162180582872692704464125499089056636209,31436566948994058132792,1792741509553738363145053379901,144901268014102835470890397018098179390,212792345033652725940264256,20446778552776890724535598531353921,579274657343784501690655370805927760746330578144090486994442526020,1822452069758609631605758139717,231610242556103946169452117755477041306616161933961294308877187639837568441670,5351970701167052459041836589849435269465312223904270533691817750306121,17282643431280419404746526927560019,28272977265654314689396085135295603478924835879756967688084743061148441952,200735333455356435668879971455225830753,4090307432528581474008064793955,3451268133060015214223330379173583293479083123273601926704272977599844,526859289203391141149380447996189729151819044812234087,30992789678531565876379096182627688,15543055800921392369614157167847266674636478936315342142183316833955422221401070673258,307089590593983898610048366,3119749143987603480730615815535,3783299521305122723869572930930,1897351102933419159400614064262401561933811295232413679955429858243216791919566199,231610242057300497976962947317208887786941138551147840870515086667981557505402,5709682305686148389784761010693343476439620991,22068053988431322295070557187775876,1260185640645902907242815131148271986925610843676155273,16530282385046878002577,2248733440337309546491374829143192973843861,15543241090885778233642175983753127409514336235246846579867658674481472013442239864214,1125519959678420549609092000493950363319481901222993303,18256347675284002096995674394074528,2535609512109836822241314643362,70000534727999002437745649164510912354666819690908077982271644176703059820586700283929310390184222133,10299076483595929992194182742428241751295347992998760291767,1043089251941015593616042838938527775376872186900677162507538794359357351790732775328293232062,127329380913579748886247304084838993428609662799821541647382840874604038762210309597732291,309522645521220304209157572,31436512846421143690693,170161630516309693842702964533904842183,69998431895735265462586634209019025412787150533740251514265242510711505605103393655031636571069816265,307094019776135425557372364,421299991117038563733474599354989571829244205139126244331041496526,421299991999755995272226581769397459467822294903519978708796349903,421299991705516851425975920964594830254962931648722067249544732112,421299991852636423349101251366996144861392613276121022979170541009,37339525052583531093459,27747164064665387048404,34831578539479455079893,272037974534283957713116630,308307963849053923833486807,26860747342885236350424,308310325320560923475385817,499298908349729660140625370,305891440447448977056439771,28272909951363928235272526737414709610595018086187946692441192034254888412,461828407164722774384025053,295004613916182279050862046,285340291827831633759870431,425564321925098646422986208,231609579786253404548683835892595374959442346475568700025652354987167518203361,2535607094258377719380438392290,1897345677498276855910127422715756573426473115869241801808732552129693012953308643,231610794695811689414555112535946201901836535621339277302617750423208977145316,10385802025136883935279261779664357,10304672454427731124352693495111142,80425190378338619327539685331330440679,33507134947786305012361049418702312,8276074915343750101992632363326953,8276074915343749669611879468178922,85080895838114635157125884663571357163,253908023169185266345754480522927447532,696982702518977619131554384447720158928365,15543137328506742635534356979467010372611859211866614754077545741758766533956338621934,658865096222756314784053004264524372418032,2248712171553710565360928662068665895329265,128627310138182612593645093906624390137673543359986,3451292826677226556168519045412036481118538167238540592106881575460341,231612119682794360411408726652862107642037668045838985980604972936292283096567,3451189146832566706112945821849442834617699275505238527257401011117561,4090226434055945436083524836859,1897349296553367002630125837312345161797419875796275836100587421771627607362543101,2387025265288243516527308447231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6062901156507208956994843670724886225204936720326260867454655279743676715909725859626414615788621356472807228631309839302878596964124846483870193879192278295303078004501092203654809301172790036991299039612100962555672065080157414567374798657196911598760290115232694793352348569356061100279240405479985934736734108691826659196384640990843619355377452212371228042259254635932248021978041995776692247809494626398571037743714453612365755327331932106044969889332296670421358440970426518281145174674677048918730700652968789993605879139319599658452777809328226568213957919879326022185620596478050947063902928306220195516847430528656515236931996078735459191275088096487433694088717716349858065632332856347480672418373506551276807191223814953930157932114390969979641504739029204885153222613950295587384757930419848218390057844786807229824308291085699377776898179158623551520720530215228191796716248441193977126190595887916163766640986389327198428348829086367192042873160193459639271713439509050310617523418171623377179163757692763408415306884240139491185500283133249717113602686321022298555181155522352821646006597446617045560446398827022188908564543435130557530355035680899207741647901480712916492568229633786620775431939915576875335759856504650852716619130707169328518466510001078899285609382615925094479200302979362179701080518238437662088831765899544937445941724909825110592231776581290754104214780827193963653577389090861226337922310195678153793973447812522735382299835847907019134213407516370221968531693141495291888287677686694162384595111047470300931648705748685785402386482448708659539121136952968356661274570166738361244035745681386787951968384496456829932855937907022369956023101402496586484152370408877080277751468152424393865262025912245504428785393781473765814868231921648218961065455931236432585866007214545531649684130353949975173490825865731878154656916811836538962448426938551541792556053773462515111133957380946203992856893448712866063945254223373760437074289429749272641694695255479957590462496513290967989726458320160926812216973431594436600935527541736578912612339664747643807411365856424194930625133392004172313383213879343340961406165800747115709030000208469608229120441370759993192382857027575350888300433533532077044453962177648563047553034701049931295091879029023398257801721297997911659953730779637991259070810163182177809037118193321647409719355756362779385155223354732019081813240065315985261025146818951759596276080630175547931193242299851096465371245127278290563336452066687979015070558182477278602269530772598644759892458669085889716733765989718784980391794172596047246189887496146977491396146410996953303864858599142370242428525249051745547564279072313557949379905878668283881490827559255366607630051700652218296403490380972793462203860997738671982204819140209394479921366678276248037362777356589951561481240667761185467503308915645491804807630259744914358977647377789819284420687448265882114704598668280836366234733645818658900353053726747898782910819121923980199013437323540564107285192388272517211953582335028656535515358001431527997649508038232083934017412862680959343530117007981554218853334947916173850745842513167373394265325579337191271083193596748314360084307525615601202483850674671287173935689323851781466723543540291897609083752844543740255366341139420503182339427482128412834919869404943698991126013105745031371804122632979520804718023996068277627676394587112138449883706905624973157311514327399262117505933210275443070956432933267809202475650137381343267696383043654922367766754590130677499671555247717900275868392473537296145799547722154243698696851663024501260125568561283805890673705065161292452134550653096393023958310908461518706452308479124081806041206538399402115382673532671060938338024819408)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [7850815194895731525790035860021832720237731329,166173459780906357072363864557716839938,307093872292432967836311043,309522645665370678268042758,309519988901836724865342984,2693923159686333793284276035081,25962752096817538833002877651033610,309522645521207110069624331,76734430544409790058003468433990717315016251138179983305022989,2169089789344289188200529370638,1043076817342224801089749304337320928091095224601907124796738144877662283800189711240278220303,170160981350517068493349113437782449683,2047287607698993388079977440638156289023509,286550102550648480237821469,2476177510334555939558418128414,122303742949633672072599960972804922911,32321956572955123752484,1897311299181807067374226918827666110331402993757580213724624415088623270600023589,19797979183146072394007623774641702,1897349295007214057977625918537355824610175825898535787225720541135589648578289193,28640030157253531367405363609247274,309522350535431527503633963,2337511298758770801000992906797,85080409377227024261376313574648880687,309522350427358332196888113,170161630516290346602280474172166970930,3179184782133839194698481934092,3109852884902137712962876284691,2248670961509864946656350574660313175957291,10705348682628069184328885265622877148153913140,2535609513438380752912012746551,421287737748542512590128599020713320305159931353032364260731035515,1897368297227052121846317523654138678241262256064657825061359386456515100298616700,37340155626895004639101,231612340754376777904836454419182948286379741495602221047932651672505557098371,15543218846133921233577295158256721617012794472988696706885423340087734363826418524038,28272990844369773141804926716382038466851453598522895264170960074067320724,20446778557612594255219891671801750,231612009564964601438489037891440911998704637039999282879430937585272545517550,573443559872085480840239188736572583405516565412160117586032220573715145052063885236423043190831368577007,6394109366900762382054712902285825270857676220150254454139761762350489122512437212409746715108271107016807092957564227889875974594202214535455252479]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2408371188083112937412645268163274406310665222389605185039303506071702040406827517147486504088585258019946197557176524529714208271234806715998559033676754233754424741345143173654319303251664455670082743662452413948296033983641782258001462119545109974792641181295434650925191310711583160774265706637836525573641518039907109554026854391103003787005775272809596290024487206214830949940686232628042257097761249617127327408149217877726529786025982037508690992065098777291379858889884116352301710622329579404670898865097544104605525902706494615248906905831565579620665903469500822905395466234328780999525890661418507938333676590710034389363735856168758116533391222352160807845439043051118099670667453595655164501723793674816189826782581803589702477366198580610327508410910874495632538632861405793408761671853738308692980005556397162203932204961194440576253174825016061828255188688111386697082614337137395662564092845302647319618725731236808761139110979715834992914015848990196039182846643707931780351719088767790246433131984396199546606292173239679711164731193697651489154126630069665117220117972400409409268623682366845405255881759256829307475752152154295555362316868203914408860852665640118290027940832678308990728654706280667785039651655914287496318246684557261107196716727660029912919236360491586356390405473535692068523688035130877640158416054946487822996648516933901897311479249508484485021736972039197227853956079166314497550579781906566040104491243400577878121704811727788066661732792011860986975310110431957800838132000262515714383635558864770777410062588320540291461056644947362803897075839590642777714038022541259874427658423605874140757709348932798893624305055339344527161991768002518695136189067981512744993939502245691213916479786632645589379305548980800709020737957848997480470396552950808916682244107824967663488825215301242584449027182734934583929661839804723442627880461206188643452418557077196080411381492585848037186337517042183559532110547089778337180645541718586437876619799902513634441417357398056206036185098255080603454925623031119444765766881548953393619062380043971536425096997788205421597061786055938006975448341752012407917352833566761158516002760748654262864478440309691465605774048908770788163104635365955664038258066191054621744138716643070665630395630625309720186061420731718120133641628001595833924018590333854325835877946646338669455702681170111796082575060299832493087058365337746445464467905743123410741838978625875519953640521269221827927812632327656308863013839709728600039244973518016392691702164901649287571058214419393834874654467906345768858930325991135697877856475121956495078473463173648219924947635007322174610513765301383701131565722568025013728706282061920300674065688424548430592740543743130919086739039186666707550530215996938492997158762784416276731031014555736857644607270125108983789723457307434884574326555679188679070942361994295231927179822755117441997475133995032097851535153293456798)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421287737650459801896176723326033402506518545900644890998356222119,303474179122051077823406248,3451263201769431365804574151594692202851298236496481380744699354980521,2971270090094052291683153223852,2159197151871067814095174738095,2535573241235889101223127457968,336095397918854265183117490,295005647204103772118818995,295005056854223827994550453,2971186666981141018193452114102,70455412472758985807693058785398694071,15335324126938416855334203058036923,264781025523790604961161405,210374344090879685070069953,1822459324789465032247671529671,1897355628491373629319320656467193689183770992250517385786313764760590356554096841,2129514395926921918788456292554,2525695111463303382172450365646,34805684582175295042088001696080079,15542774155660247328866547931148446812047641297609790351138523522156391679197649707217,229723357652880235920859346,24339961226687048228242968230928595,2535592586410618522291388588244,1143500081296681268200734430683144867527111684697956567,28272734687024407491388197968197881013555346270605643471275045108648419544,167502525002367305317672434099403530459,305894243776030252389769437,28272963785681985523934592104964321360582149832173863285267639124425089246,15542774155660247328866547931148446812047641297609790351138523522156391679199528820960,2080014525801965701908995551081076813111524,3179160593581084904376504983782,28272141490852386431957323153361004642704278454322254135744890578727248109,8544987156376283667215826396286575239282284788787578851342729262397630702630721826383608681505011,170161873994424329635343754962667839733,1043089251576683655980895831926119178264503517018775949927007332068978147260518198107731566838,2812779912781481237435019469047,309522350157131355680284920,70000367886608870643510481160164354058075397581100352519439542527783964733799846138444064815353602299,2535592584787124932813792485628,2561494450163569367174283991317257141059123297992482463412265954484485,3109852876342722333381017641223,1043089251940934073271342676837351250991814667574085087826995728858856195906995291826598879498,28272141490852386284816798046190606504618976118795721072492699358698414349,28272141490852386284798827420942774193303937003428361249440728180951490832,2387028896198043255503705383186,61149518437970387446862592061469237523,28041933645486076698901,2535573241531181121590555877654,307093872112330767941443867,14273859983483984968069845238240573486512644380,291384920277302867188097311,231612340498272094107774129688619593204901914429133736009995227416827897225504,231612340916197349411189475613907155294850958022805673150691301170798853529889,365334154385286648304095013033708475901851125973458740893111066918,261154690966963866065609003,2228553225847589487036609437996,7798531451871453531607854820221410340945311477370045635045258931140300472891929202454538265445535684061503830,383170292175554483747653374970550822780598038802735492,28272950305707647538738327882273080190903712436391922198926189112501117394,75530551249010418939026973005857663329172721016840963967623644,305893801810840989211927005,15543226269498135082221858253695161200351447402846448577691966992609087112611923665375,212697088056339299059572124836590789088,28272963864675646041796315582513414545208935510420896547545812585377866210,2248712170255477894402193226260854725124580,27451890065298370503141,309522350535479910310224358,1897368297227200452569654392025586325147003772927015509475671868265140127991243239,231612341010557154911363882197283061964366130808643742690622169059977520390645,70000534797267178422871074343397740742016269221132940447126523684638239375824329064609024828119097855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 977086117381695628755678199680347903548464700651486562323275706248961753205528923995503052731909166377451887736313849063183384200765297292477545536512626765001704676420534576059438825811502589350791073114511182390134608624642252578035575415684912151607935472146742232495570503346557081524774629559638632355336810724161776504472911197982519411699966917530814978826728617348925519220229375860968268089125907946384496535549746013251061904759715616328585055454442797440994916476918657754118898619903740765270443339280597702971149622952993309192325075608655862100291041611057350940747446467971484064957422920573425485276104922490422549911374026719234056167691799505432962565953961073990578883661611605172818780429356304522053532377265434979709998765341227907047621842910889792635880836723025470545849450153916126965534160931352920534613903196551930568064596378382145426429933091059386827906412070896596445676888562044300448921294542030387581933905266727859748169483673278903276785397713151657995339560003837558650999667804642722871330504947528721282323513354299703232154327004132497924181624900170199212709569094391705311232837957655319150186451191914611208563391387349055466387216409056654406929101155044129109228825230344368235854119867578953208328444715470610561947947883577195151084360395322808784439010291099667439627069397831169056324983890372142287944491746562796672976306861669408395041169295411144996216151512427816936669387510166364212873530278948221522533755905048267808858016107343211839457899644501247062717792247706953515712644181281839951405518925480503304232560119391714217045226684608658215994224515633135539202592733610245206986658440588428020034918695662045030844693716985870295575933851087480097490595726623994546363914364907519299950243101970263862786832110352618531833247396701308685429545065999891116190716248647779981825249796249656923541187683003718500958034090748409684812474988991875745336061755759712137674307739784603587033707552579800679125615128355059479364309630939711204785533178653973547492908142384577228992626031213184991599209040335609990992622338902278783879337201364044302632133517905976313204434041822287140188507471092652681648754282040754228281217125271557443058377417448393006402174839541331196177650537389024280504536740482726430966805060424588453747988024558080104041450548290114784640673437563531746630111227773111302984907820173162027463940459151817975187053175174236428542454713215914169113048656783929498068329408447540237721835337555639468801783459999295408298535244847103057576906625137535369771585117626183529936881231447869012254142025770804749283166871007364316652663702275035928260073455517642162511059120626000331203583992351446736998487398372464658752946260242671302252193508486654988456958612342406104793986185924885822843499498257516252035784379126124947486296248585218315537551248669994347904141995140119585733427201321036287869051666504204875412168927073480048791258091131634449870570365563687856284640242040610582493103700017499335268851389045996696939167488778063134062555327308536360427647787616319044088964)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1897368297558484213033692055704610469827644598322866894796261533565113000818287111,231612230582615615302129929918198221884406278011406459604988844684259680494089,302263925118853128750178846,231612341010557154911241279558665917482622374675019972631716932677142150292011,2535607093520453959427827049004,290168910637725959495098947,2143526408929644551391941823808252248939592647806381515416499120382571,1897368297558268533460354850586253133706948441279830586876353014063965020449841782,25475964284228668315058909844972189,76734430544409789924253441754222616849304919068897402350707368,628645820816498926459479030371256463540010294772997507065041396398,2505862679259589916954194649793,2505880809309907299473466860230,28272788546027644634899559880182558073119670613525386955491302490839622362,231605383160464263028231845159285749261899782530216483235527693625375088091913,70000468035447103121878833528581139580367747356799102130441410740985498755862457946870944841337086757,231612119992894635975448160833730162007880883708413930600183226462531190956838,1897368290821584442035455417383833290515291586004199768404186961283844138878280601,7092333951843760006748444892360788031455372193,5211402299910501662660992728633108215259545555956335793983859427658598211088834375014731373109619389748519851,150909946456512418366079723909437490481805225436079,1897366486981738901810209616524157387583760988974410296866521137827339543616857028,1043089252669553480764621430627788511303187279595259104126933689031657456574570440625893581807,4697656369637070660667896516667596109344268860136264415823780628960193654205466890385522672996264231521756159]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 896568835153149678044761683805182184937945803622766600557011812008102640016916345704033517635843704799442572070863586514684266995320465191600542003220035894963483400604552016838064581540014999452405423429684912796360216609211004239971693915278495596259089266770563142412104117165543227083891150178310766125649304798988770146610770110009428157799733397060985929620858752811946073966052549479479577317744973466817800580655799742143975240270407973815041470354438699769245213750976945740146717062799689363625849209904572331121055081034582400706909526974740374865966874603648308653623038438949295389704622129484846372815760155203394725577597897305496697415667660193895841778504772759661116636599294100505474066190456803326751366102404977976509360919595808148684341854863007119913737457788586133034709076658872082488563120691336936872238181558154993084657700178073561181924320204636566698226288157171775197964360502933953285048156057927040626509845065725587300690474069805196518925061051556782651130220311990619465240609744469051934560424476106308467148829092961255772351549758074481174665957434481576560086696566528737503937319144059814254726491031183489244161219491823279761026394006738652372291064524296767872456247946905220508472119480393157856606724507779466869592925409802418518268886701962274028670642846420557544259829042177059156457312130970778217340017477132588743093786282072785098147836105530707285380523572787777596856189654841659808741865413740270236079864003809970559215763820896623614339289478549985440863518599226350047189483800332980903465791409883350202596222414133468411259433069549678382881471612116566243319510154787137550564938059835957272915741053391760795799003697938021274666051941311066539053958057291137592145294255420119579589346364333299405629665710947272608102936804725832292557852832780104039267928933214749746526947244167075120522296418144392470974763169547228807069880240013108956874480646905944540402524069992627527154492427529537309085244300262825363103983492299192533609002484771697087843357649552301119012963645260054520094959586296919728073122799466904778271163519465900616719474463601616088086661685173426914969916857868442528150912892421058529018120866995299790910313489248015917473170559787312722011141286381755545566699045479089808975062679863315493448040090321852515640420716264232388083389727441838686867579922002599578716810549108160593454404437819526863695336526211072019500283800057098893361499624231151049578905624979529586970716834819903802216107462530757643284532355843626613379915142786807255674758144208285791702872489522257221900069155486956870962158091262359231489289392078203763034329189471211236794585288267138539166094162572576693717273062329965714177489627192882771464149295896507891629091116226261046207223760889496013693832327646023817951367065072165123837578764755690181)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [13827790605758859800289282011033138505514198184,2387025266911773189790659454126,10127206492516678355345433716326323414672706189822327006450,3451189146832566685157204416557976925317360670863950125452099039700311,23041778053987071111786897221494105,305893801810869588326655322,275668145761639055732286811,307092838373989921058137436,10127113704334950619196780080748165732237146098005663556959,150907136388371561561617567656981333697367911441762,1043089252487428282978384948703972723323644589356031898231831290203470640541640047546151642470,703349847475726257380499462729081356837509684897134245672700811597785670958139499261426861340601373369704,302259497341767516307957097,80426164161791442316270599013317649771,28272990846012063823052580920484413427008747032173381133371379799064225136,421299990798273506749584901148269102769917524695028818776414922101,1897351107019590012489213772476471620450334887523137090706454561495142448770229623,170160981320802880477821166983538058626,231605383093062749650667980989847151661228490981034557536301549684150537987460,1897330296542330409253414639108307266052000538852837801225137073796654088600855942,20284846164660682256897749648844167,425574947808184233476793736,18499736590530773621099648954541450,23319422840687685445004,379619974628471217819821453,2047347418577496177410013833326671870895503,1350402616338675437877422097699664854394259,8631865044590599860111704033701527007841442046348542911894,1306785320121878921490908452181842803041687,256315592190391944733566360,19797890041791246993900453969012121,2971186667128732985183248459165,74445287366444833145047757908405855646,19472975300166533287449279930705313,2535592584787088871020418606498,93547167271083262081574377444760550655173210154404,3723878399419406447471489754533,274495966981184685871136544758338823591,220049883060782391560119720,2047287606887389980288792755624668050531754,15543241090885226026570772192765027841957545173441293734969863331958384921561170617772,231612119898528242027747477021193232409752308242499819024198064214329288205742,15543241082743263468247331054116140557879136787793185276252643073326784987703834224090,1897368296233322008809507241556668551693320796465901727025149524536811902290798048,4103816290599479792122311665905450514641462757,15543085448223010242753957644551476122557318395364741011301712850984963698520625161721,573438638591451751589325675256953927337601175205049920981784548998616537370703929082810087205083714037247]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 113773472106944034613259661519784940281547852879606875769850177678252122022072966969353790237282060019655518273686031434226502698484762746396995515593451253075246422854784046849753057672556700498199072871140213911322438029903788845143898161167245185874055898425227237607061463705758656530233628382452014345252019441671306289165002031661702049582520364609350936282164871446142023769180005389011099535213374791352086996095965961585297239177852717316919233925966434333813346375639742375375228024864112632496158055395664846321808007209320258185392977723770950326822156525282249364375712930752883251131319831625865783635787270416501788895252061313682296080564279725445571805488222381189836091674425263249307855435995804427653811020250420824283526410961077793980415857296060340677065708097144872576537390689648123308637954692973021382041366177038477079677957182564461862653095070856443096074046664449635321374592732371838805024158912732284595064137571900522062192205132219989609880288678489452146340161039068842813639794532978102683558179611306403826514112304606442865278743151548903766926024100366295945071726381015365987425027204102671663457400737627294483314754303895838154622220345999507496026994850519824572615905176991631892794147217977316588943691578553750543178963712583273246879686415669435385615800782324012608335116919371172751411491338382306245941447381979137147695514007193805183741434487658669579102684308786542369438204305920150554069413613805837836909023387077384551444028775621878772076648007854068445486907003772183746967665473483410589556355039207633917359959682855279261260736295880841904701874365781622900841904252971398428363664308512228414924476992020999268260012578439009153435122358505301599297864404095578716502046398616385829789996440907925803103592913454746244631078208157471186509965875723826820224172013869459701258523638641217924765326556311489237212513895108033629837016291157909959240967565782826143028067477453498717130584310255627120822475548409813184903805173816806527802747289611817904062138459240549565238002676293255818924653663338269323003395711255805180839412841385178635732305390795385714479829468692945350656158949023646817564982931108360536598644614363840975376631459382706264909606923324977090866693177676624650106135259019351111086874824359929246449625875548989312611496664181600110698816168473117913935101186762565910522501207691429764055716184733223183754863126217200136216696285774327513336134464981170492789348948602115197527955974839065605520000388382516897981089070754856788162490872296212394145450941529873146548822173740039837448212926961057740582806042408581529278537386693095549957689080279399560716666564029406988037072487412961331111937087971747849056336827342202583220566318300164978754013902830025285400762783454833101012403375015054664988075194229752560054969306662752748226858015820969079324403370556474554461214260614354369814185201086760614845832253631913158671993465330153471907561078031000534008608)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [80425920545087977712797815902124680865,309518217960358054099691172,31584104822205691111077,85080896392741995902466571761204635309,166172729059506660381316098211758024373,10304662507381364878620179015968440,766335836433808616182557345210467535183934344572708541,1897352011203508012960726560150435969157054011241993608924325974241621204836198149,3451292827881522837036792379595916022236579809988515457320631808206599,309522645737428285191497485,257527913670269359289575182,421287737650459801530801297638486169339888690465519926542183868336,27585225986601521151314490605479857,1284127959085864535948227415447436523768090393555314615,26043881735236867899202532417644474,500954137036049502311660617508715479312317,16772011610451488073078474793501454906436495295,1742386631569917236439899680326274778933186,23204007592448571530990749651609543,64472426158248702742460201314458150866,10714353034957809550380730013499850516057923301436803243847630780763269081901133574969326099965922,28272963864667208685189929958798518068052783936792369718679972423519873017,6277859095045790350861621497056190431456655015749390477311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 568892897570671526000978716975236254010349774621741759334450006290062695248946329384918997021889503463058339221494925778911866119668726554934370318105609299643000066980293265681603520680353420748069937862250719931088836239437745839449332239977858393172350006676332677174589015951060103820001613872985701169026384123352624072257080183352949899879685995483204041872230415269812937290421064049506222062354371896126749823397609985522907032992718543540032604141081516445449407700420512916764368460149211695695287863077867380726830569923919296563616489808080982819276406625848997422046504146994286271529106589466468335531010720855218692147175771339564807825499133728389488196728874110652113652136336320156451205644672078635864669916015873367545801021620950638522057225739878200635927364939033199459100284023329833094373483362999419355744878465869502505614996715922686991047199629283926794014320182037078060983543422069304703648332333644064396856422787252369824020312222191886575149967857501461904327332857349336856933718726571610886669535826116283079625919033813583099404002431142867320234804129139786225485781708511146342320708669286154130057122939409478980034025282367918042708872719458706842182215202699466655668824555476154134015748685451607626592516894411939385857862786381943797275792289006373773156544355493542912039697276729696156886519211133645705659540300354592636188160999523663057386850729448656972163199315868559698973494324103027105093523759235655395409500745406006496154740590342165901006486508427589093165988217531216511111038278625364615392661203729828153532331498974418478225443685954863874320354876382608550737308152973418364114494765174597894825052720508092813617956151744461193747361756657949852971232100834529156899906801159454388343205531811558433806013860402958489449141866771715646939143396732902431117995307520115846238969787913967910387109657337024877399139812204510118923666287767492247517498403135151216316196507538693327684869720454561316756179269200947842748902196698476113317123961480244269448364170192642900014306558470267197103512115215273499820131288915842749424322344169639531123857554326284204720606031600224346390110799668412212818286892875475985007356898230326795399059507163062545506994871709177416544776411207022417155739832614355555905876980132106109369415163531426509503974166946752214207311143018592492100893987006917160653779517011802048096767667703622624047064720147567370813337053756093654940070379333932371314823304265868565953224880239173211366976177359462545272210313380357414539879717577242490402859791716506980617417853822516174523892582328852341924800958949471147501188098887828119372616958356605518938166660807492140089765722492891932023916012036968744407428019947372673017648876989509833219309709189548931619235925750043818278566141569939857802322066249346283080757664656964995774772619222145942674490091814016490380901668013898546166202825660712836830880)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2228535090779595582482363754704,421297379523942604597405670895456868969249451173468923388738054353,3451289532051594046881594566065199260992705340979189002322756185794773,3109858921119466405711731140825,46773449806549502104435078530350984275945426692323,421287737650459800434229054755612417641279378767572036797009406228,51426725787409643607677621586740814006232425533044193648421228,421287737650459800434229054755612417641279378767572036797009406318,212686865177167964631703080961911335279,421287737650459800434229054736338368224294351562854694570114853232,24502240267035117929734525308840306,85080409060284147959775593087632189813,231612119992907800815155073253677851536718785899799343633556710507630434363888,3451189146832566685156108156367614544121166371702456628105573001243132,3783298311493643198924087732735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 391247788406004291010400332985866203668850986711140401164136639014931039393473171079249257648394519695503254848512664288810555751138197812828045792982996887187673871394843231047627113937226224050937452239822681566599369130348308777497845178409876945536946232985551625556322715642968357028142228703065784852193678197871452944924560587587443073019050968432844602204813152520374548668834269420658821210083905893378977246618708778266488760924035230111822033448184090852465315981235621840143988124454332649991298656819970195885164789251385568954261776981838702889997092478260760969767871681667707349794288674639999931236206015534754997409432018944764505962080829302828395789259461033870193290422507423236140975650764485011855982989625882343524060306984136466399918693926698790417636451386834174677497011853408761342976873868213217925419073754350610259005775230209872863054959376572177774577827530326687260106676199358629709587946793375679644197274544851081253356904089454139911515395692251792402897336811396049024188820759426454204801567897979643225808489445075037016599738091755175530562942895113680092491889598786386769521460861831222996327340685328544186341094557684287236988304811659012106330141595806344356880345770005387384152816412594185353765038523323871045735672415482843639283874247218312605225619781715191701709596245008731086776314705727545852709702104335709242065473392995965284985072446597474264223333774986419997729182140480856188474079821832011839542852896310602698115595784057564346534182123749542229031932374205228548881161930892866012088665826884557780279901901145056589552160395334150733232988655998228411152311932303018549944095035732190114278453857944675334014821753124107241772083403681447648387185342553779813413907654054016055374840533773860384859420050720673679297763393792670213000724627638633210637979163327498826888300298623636847802374575305550397002518765948851220275703984093673001174453275745394342474611417843222892296392702508107079509077688335970397669756606007374450003521249892649835836989805288728497170145817495014363113630179432200058027360445477463098758261722918143066377050754119734323512602885807587410491912108817361070670385212914987814058036395137761766192913433898284238473970940526543501046039510689813063581078600640004932201810237430712134536844941983247248242132493181403209852795813509862155716393566874995575418171382933020811223583815122382913540510159989262675994049442129075754655197845016902592176846580781133638243797358865341575487085921849381365693460978089905952733942457716391211230298777502237770981751872116716851972386522598145539809199898892427000983210098977880835610383295940867988372202209134716550963644777659585009372069619089527868910326001654587596596499964845222064659193870184745560814632323590230303979481240291968417007657775593721429797928817310915222048038663749010361868607458809477)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3109852876785516261938224769862,51426725787409643607677621586740814023158272505442923006831431,304684285785520988619189064,421287737650459800434496663678720735701992780182126474908186618697,304677644146914148392282954,30107896884559181425483,27451890063096927398732,28272802026000978210243406110270180867461186233485580285529381515905903437,3451269778564572535430103284945076480785074239778569647584423982312270,28272802026000978210243408303102516128673937825862327588973676390165424975,28272802100053303506309107958533475998076051209236373005535787507707194192,28272802100059329523975079172066758355922330568995831266762472980839574353,3451289524619432032397802979018423383257525089473186456599474509622098,3451289527230779914104623739439312983969217533412580020974377679891283,3451289534462001113270079979378142399504449244762493492996945438747476,28272316746960969498703152110801625502823570781435597188337725384059431765,3451289533256797580075837272721670830248577292870841247659850812271446,15542774155660247328866547931148446816432503032419364121982674974505077175145633819479,369115556585436225298917313542613649056515972967372887214571683666478893017944,354641545430771700870970940416527660574857224884167816709639485665489751812953,359164673916604364754704182018429531975375583660169401242430797540798858439514,366401679493936626968677368581472526216204957701771936494896896541293429042011,44285055750155089826866549719232303356416708712442687328310416648169466716,44726767516349685909262374094418032985373579686661592067840818198492621661,45168479282544281991658198469603762614330450660880496807371219748815776606,43843343983960493744470725344046573727459837738223782588780015097846311775,28272802100055914780631028817731231686476105598465471585400684546064558944,15542774155660247328866547931148446817894183075714513741163061924713348995814174894945,15542774155660247328866547931148446817894183075707202500378690540645422994730101680994,15542774155660247328866547931148446817894718358940140119771246928016923049485541485411,1043081790149563389776280930632256930830701071927340062529527948322909260075872066580215933796,160191284663678515975019053803954940773,1897355631142237412781270012177288511091807369180911172474401251876621731264113510,15542774155660247328866547931148446817894183113827468956789402060182155924818182712167,45168479282544281991658198469603762614332073313073539965453571435549862760,231611125480834532673685069150005392487054698445488648375535120092815529257833,421287737650459800434496663678720735701992780182126474908186618730,5351970701167052459041836589849435269465312223904270533716013180136299,421287737650459800434496663678720735701992780182126474908186618732,369115556585436225298917313542613649056517968026390376223550446839272982883181,15542774155660247328866547931148446819721773876899571461291547695003015385922187209582,1897311298298370035262029776751519386949908177128871767380722475905085357718678383,15542774155660247328866547931148446812047641297609790351138523522156589861773731048304,167502525002367304874716382547309669233,1897352011203508012960726560150434872450990299030780814166708076718979562605554546,703349847475726257380499462729081356837509684897134245672700811597785670958139499261426879376991726578547,27451890063097732705140,28272977366039534231688280589819565750530311767263519388793068186032319394,1383069723238527350535207828031382486985636,2515720255670090842814608714670,1157163760963871265746595225777178763553566239308171175872401142622928203224687602595974163378,127326405883168746118074767234589128098894225941277843709503292586099935017949267745483725,168831753483491215922455612505720826835,8544983069371680566567484764190452425398378808638138181227841227344586288869941821527062544821227,1882519764297036108338655873486657934339610796266865936681809478785926286436805627,636157505210392131063776194312028028493860316565081657443288227887465359070528623145288199157039063968767]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7561121103071153692601729973632063534406697669876768210647158674171262693002104761825771342755089280880301929812431141161934731936169192715154035163910484597171535056094897063881042949461531489425000995972147199403459460996997706261779820202589199325723895657218517289275564710344721016407474888410382578995836507931803413637361409491702602740695154875480700922498258608149113125022028429276626428544587141767412875409004223837202215181956842475219933245314850665886945514253463872185480759897071615637522936371541886476228078042999515335605545476455651948949874860345718271317922509621377382166300273509148259307031685861061051003230097404017446646145569805311458077394813311089702634707781923847024659373989157520533908498838097126891929325656892076478754843138801991925827017597633112954355929877836640807474863427216691182927825060235918448697551927654579716761222266584999031866996903088771654776840601549686225113140542313959092710368944773881304385631878863974001205105759840680718645861365231387147907523225421508599436702209004253869087258070123877453598874379056251533635053759026097023139460044386287464380292265830091499260526435969836181506110681233134931972397509119983395133082271787401370528041605817928396548662113180412452427784212288387533633176514373433460526603474230004530336549245416725455711937071538808624694531544131665347411581537206955227604060684499507108685856697162174343022107266380994873567681410818086432420907963852344948579553412257772543752591354450858663874364128190200821787148022039422501054654486645074344169363192117002448856849006023436881756985262981800513730537800768908120283285638838033694209744684191558737028115198116007732414476508253011292940083450408041575402048282752993941484930008397593392523038186038585992472819595691929144075080561393149757945814240905010385961330368512665761800221132851337346685620504168395070984176087556729904777239135909731349969019817917554094624852172910756413486456826102240430401422105814128955429337445298397943397561091072346487058540387032810608734936835122571430371373493873790099059222456407141283049661819040481586374099829463162343610189451482020281064277891257418019774691933319322885850371153495140988158189837891383162971648087969478191623329504538977215698961324288268341567758287021971300466650195809671979658196143906347837921317843428212974440619702377223810795041248791055177529646402849606028414701160842989879627314888087379535515487051546633836250567782530721796751480312979955928541628063136316684069108849201587461851778545134886231698823403606669312664920021979685981991183363554876826631791889250888194879819384665674850600173469889543120531628312235076226760456906002849631703641606919589569139814459434440816829843419372720294964899063476253856149245439828467452895429677390395793403425607089380137150997332796839930349410119609219412922591567719951663532085803778761038877646660537446125655860312811696478944707004458611702534638791312389124249609016861244883309061705925331398156622458337734581843566499885632691771043234244)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28272977265654314689378121453027987739183503836507289714820104781258730556,231605383093062748445071994232363206409355148733445891897137387775129421786192,1897311298298370035262029776751519386771545776336377455173312363792036693098507345,45058051340995632971059242375807330207094234981361506058266571083613121618,43291204276217248641475944875064411691266751084485887100144964882320501843,43843343983960493744470725344046573727462839802259518024557966820224445524,44285055750155089826866549719232303356420035334650998151225778840038976599,44726767516349685909262374094418032985376906308869902890756180390362131544,43401632217765897662074900968860844098506293386213188672164975739392666713,358260048219437831977957533698049157695276565420017741540933085348346345729114,1897311298298370035262029776751519386949973518654561371937091511755713338872573019,1897311298298370035262029776751519386949973511343320587565707443829712254799359068,1897311298298370035262029776751519386950038862175310053402386176047386766697475165,5338490727833477139144503082305926784087121668348171832700363231636574,1385311790313333707408661142879029117591330700860168470293757587502369278655217415785719934048,1897311298298370035262029776751519386949973524636979838416524637769934695821913185,1897311298298370035262029776751519386771545776336377455173314429935481334153522274,15542774155660247328866548533823800141568467504989641501552449859351965052733504793700,45058051340995632971059242375807330207094478518846479554031896246969347173,1897311298298370035262029776751519387173068100207467159966355628804336451790482534,231605383093062748445071994232363206414775072559646573115913291441028043549799,1043088257840977655677181981929855638449903538178804357110372905335531610378818797116131814505,1897311298298370035262029776751519386236273441740150356820749106022844130614455402,1307904423212623236130460206726055971198476965506842435267449274230517880087869302160549882989,35421009621313155247215,28272963864676248741633647853223868648398329744404421282395018902897601649,304676167236186241733864562,25962445012733952538744327611395187,3451291170123817711105727716287077222586979503288295417649888706178164,3109777922941762106782305397877,4090275999424091673941211458678,2535607094258431808755455011960,23041896886558697577210145881336956,2535607095586705468466754137214,156175039006828665884118892466032892238361124418318514943273160649270802949494519835831423,703364615022898152623367240154655827267140582333968514638929373827736624250646621680456164037950075481219,1897311298298370035262029874849197319660436729997767422270165516244796359719169194,19489294636437643112696114282698273229576304040971772339989420549129481823522743299260,159656301661697172379206568203864254296689082703471976961358553983217662323205907583773902,208713946784002256839533280177427557584,1897311298298370035262029776751519386771545776336377455173313249343860616742218969,3109834742898240070094595468576,10385792149422749001145461331373376,421291755240772731988764307564760593695295712387334155725530115467,25151356602514042871755054764567948,1897367392932719715750862501067072468782437555639404055485753484602902067058486669,1377629194755591236724185251129220162792847,4090256657201417730233872264592,28272977366039533716739846939437674434199532892095122898891487786367364527,279812878904908067903166835543838961074,231612230582620552618633385548198201783101217945622030841511349819018373410233,10714353034957809550380730013445920748089119299161170470097719325559232200383905659107069427232198,309522350427393520863948231,3377211657200935615718815575496,573444107652847683331163737880381725583369169275254590596231936776474016750193422249641202917673490361834,3424281862336556783276571881443718221871238297104823282860081174687226,92812401692062814001293970308208886945561164000766,1419778842311472193290586289274154811248122348148437052849971274984713801813699131144199936521101315144073065509233803100320474672639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 159597103463739230949283928251447376302786156190302760405282012717284676545587785598385210829561757541636479588264971136123157296997346379778362645829219762451253542809909759705302362789850600090323309880447791615137499156337980663606795868187071593992502601895930398895651346416988011013485191917312028948376512457183538999019837677526690515873065403467484784291101465025575637066336788348594736469972869532877580038602506912953060925009236255190909896470430028153997543213666562023848735211083897434739541911663552275781839059991543799386231196770621011167711360876206758909061651600903174783884860309160151539357263882705202914821979426963936452377687715982814194776374431482865088984053703612927305051835172999950714934646958511103112683103477388845653300033719942088692599357988734163606041054734647079551563758811095395955751685472958957224604416709394803548028939852102940271725742352883789750710149831511172021058913484432400201562598499608107113399498387390749120319428435362985991705958247077154253855783389853643496634960444299841858343942839634612802380556277961454174369456682017756563780284783698669497998872650474985117366406961246088687577261302368836619121057888526367596940120596439609766878820786347503314864548677037749751200870402865290396372021606598018338828803905081139082982317179428183133146300079518263143285045129431890926229246051549135162971047242639727422876851037266421694701141811796850159282546945584092939383940247126838006232285140892283254424155574164199217752226390297016887456183204612074372986421888024693381282041829492792687506919760593078793246656637313975378815929932108200318523427984589186614857026056749638149524708896128328476788293129264913378538454488478836329412895084412818424213924411011622986562083817200170584317442905154025572040307921683564504178254051241878160302216496831862721847214769780286887185433232182273260709890121026533777944557410022802746630397480906279392659881571474429952064948528167704668512987777102966669398970663685628613660803441613103397912058487574961915052287020000798308387190601983267818140202325349127073246521825996784491523900585567418513212033651348540484432115729071504760082488337953084232308739810738838021190620137608446065303457008820784761707531670252994626415138493437555558125409491439329356920586282834906661004692534513924752152997048070153547079033691880538667595724575036840842789704972207182325223422931980938768983975292852408904116185786441927881835803088338244802473363971221156471859218156030961908882634003168026785676330458459104001918052911491796975092607022830111391518738226372826088635262736281184284874211840638442175288803900484020555420542961795915720426022247178529045542038227919982852429918861075098952375594503836385816671799160350874474727718034213969936639981205404347640039992616378329179956055743194060069376547614035768680182673050321111287922475253549304294412657043162027438283446820251850045646180045587978751463171631698868396936955440309181598814162087257142305219904539651050840663553144083053722820161378259539587870926310889)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15543233682905391484928915992398292026748891295770053006370325558366359223613025725986,1897311298298370035262029776751519386950006197062252234773924145710363173633044028,127330170330369114087360971445025294204565319397068215866563441284032323495461523647540813,231612230420808206627154526857154703966741314451635707593568309205160571088467,3451291170123817711105727716287077222586979545601584601955830732861013,30506011840787271437119665581370966,2535592586705766480248910163543,2535609513438290645730796744280,208709404069020828218577145408667954778,2535592584787070889605378649692,40530505737501023126502042530153601510286632053790307865217365662292160093,33059411797997385592414,2129510768263911259776335064671,18421281297408637885939644489377604210030030432,309522645521207120807571041,3783299521305050683868794793570,24339891873029890508270741239017060,2436561008569273250905637695078,3451251682433963015518168512141600644563835057781106852044630295228007,3451251682433963015518168512141600643428020119976613308303584223211112,3451251682433963015518168512141605297591987050718122150631442322730601,28272653782499025023124836451463992483590006782805117014209129029112180333,28272990826267215245983628626703912306565940635249699393591920326421163636,37783489987423336541813,302267762221753456221335158,421287737650459800434229054736338368224294351858056669333275192951,379611415068972046080716408,309522350535453520957976185,25962742186043669632272903409806970,28272977366041141292332182849366216381290658490806020101331068120571227771,2258268626773776076794390752892,9817617250411839580625432478527101,28272977366042546725590791844234535764343169127404994853058131836531551870,127329381009956762294506753459065065714015180144509997425188985095268386426014587629252223,691534862308865551617132895362930908638848,104449766838844841760059269752362638338364625683967708062236115350581436177636899364527605274597305987,291380788206617160766238340,2535609513881102610678624530061,85080409377202842645930999019253575348,25962128096456822802569694965968572,46773717306586240529583034647882011863333064158929,28272141490852386284816799142762860295802518704420890803145369150303416218,1257864355311818869322107760542,2080014540567569833150925644613477519568799,10304662511008142319449672326229923,231605383093062748445219209594392913246175816147279088506965674767329080029151,2582563900855865057574467966385256663814532150891412001889098683055134449539436534826944713459783441389920828036461015039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 72562499527217309741798548934002340274246176029266825293784397197001813824243950763590263244593111053000064313262540860319455948294685386434280890274217744051311247096068763952281096609108478920746864757422104750868916575268362437815054621205064478464682581482020964027144787870410518943456924219220306374893065955337682451971209920855201833656465482984534735270735562150940015094255450879910600265380705692762876725889762262869650221753891068672130270904142485027816027272263181865078069118346073984005616767767678917186858381535852318817743215715378364654215379128249659756379907953774022023662278469826207365858153378553341064977177171981890766964322376775768689931180114666022480332252373335966467762791951942096819755186704004070495423755939833517045961455661224986466508959744962995238027611902872581663878714398323852956565752008200502366370445651901487516095072960296314916272260911063476082646004276077889239647865575611838432051094305300672279783568616284718263580039405676149091065807545101035609214760199668380219326898878528284564809945394013844831336344923196281226102390345117590112259287636035905471121041501904422263829764978348161963617044633464408170956395860596242410333417340093167259002112686805021795188355554587140030445336970272846370462169292641836634225355383486084445866240369457969945098141362551310005162529753131005794486851754558473190699539761060248679867038657184242341294645611060194311177181253325994509180626182337035078675848427061821917603788619636702083736948801705217739290915362869553771737632134250027530379821717106849802649934592550322568053725412035851314997945532689849433780143359887624890974699294949393951041541877793593622058918838675476254864340282675856877851600137073670990979454234872245388515307511073812012449043124644546906789276120732109073468900617872854274198638606932746155649514062626409690952635761232915929872834253599219761568218411378425774404235730691069159873478759980845763023824708215916765214009294931126608344387380289905461659703178392996029723375238503580485867620753846903116482380776729509534334676721480101483104271941718279657956752718528131055205345522645247047047723941196378529746452991616728951692521536066955524027443782893486227838773585657403731512609491579885898555363886219501991980933407750295090392253993552301932193699642336978345455066899106186029631131373345335974881036817229018799649648140024235473065907306211155981027112040858000694833613677507292035328290600374146865625111583934344369648878747717340469128700384658821265765584498298837278084824455908988330116678221226222657457748512550744840007442562801432407547113966435786609351496315824520919918263554526225247404129114103174103158259907411864473251603990701595220923551925894210301178961840229247350623169800524534111361358318163100942147058923697135690965407654358048454419019306352340171554247759599857196667943634511337813885562389653555970411305577318612760685099573824964898740655014978160121612313395904648357933224878713182072137717230966102526684586548273535053533533923003685150538798047842855936064003222168447093088)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [231605383093062748445071994232363206442024249799849661763430705799169590603791,8544926032862698613618289928392895913637177797666327474926782276703423651646469311706838571331600,3451189146832566685158300542747868794566329569991128609050377877106705,80423567765763286565339722536773791763,1263089631733264542232554401574466427928230620233580635767470244709405601904900046354952138774,305892030635161947978444824,31731660751601301827612,4103816290599479792122311665905450514641629213,309522645683327904588476446,23204007592448571512971953095618591,33021405712192889725773028151996197818019500933896351906063128837307150368,30505942512520507678364206554198050,1385323729956419434582593904014406190498673453309733638006654104707415557328977891118560096294,1393964741804171484878103256286036161998888,3451251682433963015518168512141600642697823652796941863518515812544556,298638475717465376837382196,309520579377813059704041533,3451250032509884680954674243634277020249053682818652851417375799423039,15543241092695139826758889019847743530970269986566579349963625925701969297022737363053,231612340997087056413060388970835547665938123707835338794519862965795499716756,1307904423212623236130460247212049496854095064139040675171648720231123060771901496295798124716,82030446909818969535241121923965226677710772453109582038151346503973729688129291997244923342966665393,15543241093599103158460918356387594546501258336749548028742426147814736399390443745458,3723869935610197326985517904051,1897366487644306585661516191476470188348731159546156221356260935111632697693221044,275661947133089577313349813,10705577368328889226589014742394657817476444344,127326405883168746118074760651968076332193167420973841315367818823444477981513513697882297,2535607095143641321729660596413,381752031742676021271088788930222894480354389478612639021526614527061368821058463552124841449511810960569393929302206,421287737650459800434496663693342487133730601831680492424099967167,28272977366032101383082865030432927128274305187428346508341594084455919808,3451189146832566685157204416400083912493419328002905838062365886394561,231609027349935235113788210197048524647397356338600365975175037760015428235466,231605383093062748445145649801488860953612707401084656511379033341438894846192,19489294636437643112696114885986597829005575610429840405250939252293821690657744138503,3451279651591916462663432765470608042524705716934822397907505339347239,1633519535644618195369436559016635023110518,1897311298298370035262029825800359449364585345381750592100610644950487876385026423,28272882905840979662138841214735226528880259968145480497652018044237427140,488877739156499675577654887373182695625231678805963982117521208807320599090948032173625321785217907684328422991081943,81091264709727376477944521111415108058,231605383093062748445145649800392645522631073820488310292862428228891641295327,127330230994289735948772895139715998792813031497701063912478242170119775460903538532037094,203097549895069752759934289049527555152693482368611706170781378036679849035462235001601927524431110755578388115019055107632706045,2335779257080151823543102940027937972728319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4501287255793135514048676179243914027562637875680292160806057863508234641581586179661022727066772792419343321707646045206104887493676335487723137232775327703275434046889883808659944301360779043159529709850267898209915505746957149892686699689635997346082997589438167667082143876492804282771598034834534305032687668409694107623583023047386511257993929151988969586977428631361445965464594118057305846183688600700494454382308361760662174765384211892107034155240021648693714721111668839183587490353285901187993905698212329980208155147051408465369374800222551835171134013640043191272126912122102831556441826898550979157327416992599701701237096817280650374712353473502086540102266047564399875837942087757787329514035530511633415689468229827917376499733093418688412058634600346679313710077472500707386335969220143557114159049829373696607683775558668716662154702062501212916463367072438305420691206704047275322902119836594157310234424370192282753304336459598972480159373669326699466620239198158027722036405847569939289643754349862354313229213944237098267457976447894640798411457326708675378067322066681039379434016472640188377700036757668717337499040105271520697374865017286604057604908508332898779301106347914335813314429991744078526256521258617280428284772796379576443008095271264384817608539788109071049629771240822886402185423683169946225435779238142415712015693800800745823280165858277932213759293866677110105455981722379248758564049141688297686935162053531596482197286632481164108753748931120217255857690798142944728590955649745035274491792043223577929656273633466967592536852029998702961992977908048481246224296977880208270893391814692642174715606813418054327136797405915936330493951965087081811460144311626160714356106030709776073866809440567368753624185963173157628098913227899187314361951054977389810823772143873284423125229937905524529307853751299935942490480655869482126848323445987424085424946500345966467803752042700917179574465547887729301049770212008556870531919561177577227900966773205035004323346731319372441133734836731379383729779356059155342793391697151932366800822899458683092571379195070453517756365081445816897773999651249645428283137023850040267634799931571950119334406070636778523025760805352076952705801534618855993086984705791496680919120426747307563745934678486634769482173040812312136992927211241454493120810995727291196293873932948878959452485519498483027549363309918335251793642177882346418638488046964294146598065244224142843784710200178724186824631781244337565120579167424850071105969598618167193592777590008124351427258094584309792786350761837075698871579627948399496728959034489916863047295314970163204969809832432835521248697625526971217356985154011563983747138238603645011749510555704133863722089688450927917287585856391009749278167681152631574308511117551644439209538459717995112226931459562432640014349390564681632416918441563150007119505470621124092653553409169832189807843571787107527834664088248670857)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [5761944996277629229773235899154206464889270790066749827633243869575301628551636629392382727708471196756620148,28272882905840979662138841214735204748814204402188004803081495830755455965,1897361053816007109773241444197260382384998773037975359304768038822230424892126175,1897367392600842686705572828260810886383973679800700658671107696774556201958421477,1897311298298370035262633163164816186612179957473311740940588619623635475554415595,4697638447029289457196704533499610512255690574549510905552650972802577399538729187349177648274767393833530367]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1240345695105110275614334609030289310528004513660005283736907657428266090289244231078595092374143335818610784472401936318278227473922721917621346829789022178262649369295630624790078347691415292512367451513713487514577502072003522448194503671327187871066831336940575607723736369238879400939045798952791657669955426600773249597336079889305427137892451035269707259607390442776166111792076411332083695936623055261227309260045159552796067390010420226556785304019224185942720962674296877837974339053102181639296776213179033997794092784878450243389342531207218589779948067255255886208231910932634493659603634812941757651242934480487704496792143610007159977650616449610346638680775783140663952480394744542246175152481851884419282027173582586771346971687008742020354574422815935534020219962041221160418526430450344163701603811398359629609616754254615916820343957894723516582792748068738679592531158983590910150045743461291542710744239409066417473282176689013151280405450668565162915370110378600409753791907095236790232851865254278260884781206864512640920811466646810356257230515863943208129081548632250086573185879089133642194170555770004244193814366095138533927863998103934050247872715812158788346125377735996779624995227714801067701185243552205219942996277028768847752095382608007443437934040242185658690509547497046916373224687288323402836966654836409176260368627810825734197823319220410323878344556390127247957257864556648214728087612272720743971518890210973818691319687583005174892451099081423947824288139175637784326630246637973151242279349997510183043623185384347611657114680476213378358660236436067519006785609522552969575489113931380608931487817834252082959823034461666273772527893374455585490162720159739591354246964248476980400747586710732763330301660299635503636851480290664734861645649365049766827348666722501932392371145215867632798722220743030180826506995379793957127501764849451408714054330194258966839989692288201117763722950300679487984666565321714415517205858569140873726109860964752990081547576658792365765175213214102280957670948511103943428468315335882114659708111565330122496663308870875830344296586568913550852918904282774435051128213975521463516371506517349492690150977037301135403319441832005462598135946112350730013076057805488985079396073437062316455901249413542544145903135554810165078861190514586949197023217192595487647858850326645643270766365242249127842660245579948028047981904849516404450379589283507938917666308212543237307636511640414996465232385458176970472913451486833005939504266296256125874571793919657180430909865187043774147409446789366063169318134838664186190368767410853233634937795759502063195737593116916745653323224502228600623188389914339737478717508982976938708663962277987222120164926382466312418814966815573560781222599617)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451279651591916462663432765470606048439233935813965430063659159041188,170161629704165412318558749027980489893,20771713024061091267226200766690476,20771415946257989897001589383050415,15543241093599765901404167246079057921700574745326456948203550408455824326271240680832,3451279651591916462663432765470609371752701501850695301714565619693035,15543241093599765901402521741521736715658419776143899597698605150176096560844918142445,127330230994299691690904731990657102646120437125320312947901631198972649641853563161196031]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 170671506727955296483115438709161687877092076697743615732564185278825461576195329694629715245880308715417483301480704852947412325105314106693961259114430391182667422097338658337857442939999788883891060718254419992321420620970239448041267032225080319813674531076542397568275011633976918900327373791254613923759262785484124570556013675242383072896094376537570640334213563345361794525278946375047461327748229405276528619371407602251494016656129024618154679002133865861642682117249712531680771172762550685884905111174012193149166286335063053522717907281825545704712988093007285221075609771824868555575497615167020021925002322068592161564710128865877496917866013478715802973797047877818995313617302995349400324109076905242943476557204858660939716778625179465938575425352303772947428620598311177873792794370185952045660666461412501868299991447357672364998444116291017295018135080452270853993664351381269421130817936910423342625410106814877784530733106606071305588486489521580789463031438159089378880899204585047045586463314432173162537417827761787128214262777940122513076995385576964316847766972720101931526861251717470530488784346690865863526106631335606508167351680099365668049442020453145016295509411272783639178260957057831025845288722984586524632298760288298995950343024513516938454998172171310018812136231987435604459390224164188472759461832095958972135221409111761449954983552597304638892817929008507647347937091321541335244422344218346077022026720674157482788416474501048566770088598597267969363011778920778624115872244799497573000428421991869997041892874324746922516919296866497709300864161770040098912745518360402104719699969858377509231998579705544633024250469756855623858420887079317370026985391350904262561010805003211259793502320419130064614487692982381591071734692802391526434959305485214698956344311045400403572633834671687069538409889451372646943975604579137352845454673861128878900500628872679046712092363313700022107307572415460718317659325006992308553920970662382739506538519476045241915798702420778713513135414878201301520949260447641933225213544775893984292209865838845414169962476275356238809634882773263039115019652101274639018675146837212472965343788631327247325604727878202491119278265309907262508870901453900899862166367029668371908981483553863130423066334614235422655778333909799896161204994453013656723497829027311563270053562969923680845949649990824657508365424442145464856188269738562721267975142543888615148477714481461928479149060681807360300874679429387675390299572227918983822433624111412888584288388105650998996320076467022844665893976405751971103193610988942913686084524514728481193593015805905835862681496620201183885738755953228956178461874260942161231005012388624675897470334540922437775848112265498241296561731587964)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28272963866321753029157813009999042680786709934527457198723867296192706052,421298785594716365071219820003736089897367423805415701910188373659,2535592586705766442863904208540,231607702214639942535817189746704294501115089450489066338317733393785479411357,30505942510099851485480014347810462,305893801810869579735676575,159158978662438630862636150366928575667354667408372921078007734208890120895381986857629348,127326405883168746118074760651968076347160771332001355665061989420928472862789912052545191,3451258265255759402186447686676246852480162504789257494033185375172264,28272842465922184164268193628766747929680646893569809438534056402521863876,691534193151132532921064790478948058085062,1897311298298370035262029776751519386949989861514392199670792022145871172443223751,573427154089863294669509677793890177315675611683576230977204816240322274750583298846335478365172930623180,43204940484966876809023267388385048328,3451289531850726791349220781622453999450060057977202812397050062092227,309522350283216752083875780,231612119615394493743409524525384459302984517261401541923356633068736829208522,28272802100055914780631028817731231686476105598465471585400684546064562124,1393956765138023519500501265801823294076879,231610794709309763499545089951151985076720879967403323236499226507679804340176,8544987157869528638292543578060228947413959391059613468188775178873992512783712703481451228444642,8544987157869528638301590055887777372479467072175604803854627704820110794657767146088506116028415]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 80856108422236300758633594635479858206252862940303786884927800233922240106776878897557306368141827896938872293750526465526406613068551333325245722702284092978028203012261515457317933908457702821869604022081831439621346995922790698000432264994553077177722554906048274401220490976210855648231921295106869701329435399804495882443697413727169537004530010729926306209600919794190622788958655583962654148196106877547820588540831172476892206016001258087111638036428995892045380300382903355462531690267122226706967152016264762621296979894597006665384623659866335403988354886116763213467324818169061325671404949079639473196164484718714731177974092993874429354465096833264114439721414546955251670718666937687167763960650174714771898755273126342741848613682953991097029571966570605892562263158154840199836547864960899652620468692794566171240966210244452041249872949327195887681627424573198774163611790084023797140232377636088665633897658807908731483294039823004855074746210165798988449161358380262556411946111456983447455448694324192767220798163823546686346317234993988770723984918913117006995600021275222458780569828078010808337897123776376341648887644811237092128464135949484289909857790462777318520788235684128181945890407711469914526662346951791981918063013114497123055792019692249229707637267465085776478598719205988903844987124097092648805520451544014550243953410796821171060965690714463225027652278783421191164026374165757838841345119340420925274706850393766561478595568129700841545151299652180917221641682475116024400886757411705635713525338856157569197752577610191589923187730562297153591132250953269472968504688126987543017111425773132767307562686258543721384718283732903140652823808232417806816625909703880740238015031127955693090241132439777365847611443428122555890185583141250690447198761684314348588106196901103589945617722835843232913437712201931947099290806305412881808510068106032814663974380616560459074198600633532197379621333294319810917945091242719100636548091759537691863719590637692237190876052081243619606543118239225719490479030377964469695732973836055274700125909462310576079886827622702196798448142977052600223540388358610149788236908106847834730742055409998954710417214586330202764490590141443575470481184121327981011777571995194492468765956587062036089732355657415505431300384945047521720658494373564887814249391224079510329772452276070166576792293616733470253265315901722410545738009054271752859119639613211484758190483072709543673940964233150632798015777260353180762463387274486763041102545310105284291096560193176842577973995359719605261343934644428775540707803050678157405880969857376934911060470736897877816172782184431487503483430455517925902862111286557238942643000117674796927191059206781289326279838042058622592707517342226358216545419815795154346740592512279237385910398538081701459656558294643916521369223530410334262492072738269684547456239845446)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28272963882772981781235757175685218074121170641504568492351868427568068685,3451189146832566685157204416552532407446625655448536131722192679090283,25074467701586614191589567868104217679854108575196837073807263994720029962871337924719,309522645683385090199992433,5709682305021128614982271691762444252172269682,231612119898528242028385025098112751534467444698027190525167680668076163905679,3451289524619260389899685561459452129875584921353193620761640933538127,3451289524619260389899685561459452129875584921353193620761640933538128,28272963871255855656506965731397637298992399473488364815890190154897209682,1897358344025167344751829504729947755983746641676330093528577058443417272468814166,15543226264070049574888976619951856017360296822346332980044319916304131485938308004198,10480908743899171666571082431382176278250720703576317602459701748301314267860942765211404941048171,28272990836136827135488883563525770447542061939796998717293834861615692140,2535609513881012503499825985901,3451292826676515478237557272981758207367743956597670052369119973390702,1897344773645858372821935360577557494072038828142038349146470746994254926041758066,4209129131350365186308995201398,2773112635984218767575747279224,1897366486650509039845134695738082010383827284248080655933174841105088361794550137,2535607094258197599580035004794,231612119992888053756302580619880049244937924847553758853291391787461401033086,3451274715078391621614769730074065907599962824930662571896976329062783,231609579934539697655566463580080481844868261255186044338159590095029846063488,2535592586705766480247299553665,3451269786800914682900888080319041012597721313138826540694514757974402,231610794641898378299350373303154397570511175951453144034854214936929688795530,309522645683349901532936587,15543241082742821823882647224396876699597018770421797384088124101884174634022714915215,17526121473371511968435389931469201,28272653800602990411950586919886071460217739949111783935019470034320669077,231612341010530826838324140261991437975701457066940248857866795399328572553622,127326405883168746118074763943580013438519189891698289185216634149134451116824050212452779,1897366488086072283270992000181745449797918913873939923926779433544644735580158384,17039479116329450884118891165019729992589752753,187013026184716215093536421418090622475600518275413174257368411045561798212894783158663602,290413120931947873721958918660679427221500509645870618612591775498478111472054,15542774155660247328866548734764624442658297697599521360767326601479430944278941841869,8544979003259146157872458666302510946975366611184396565314304772261841546575375380337039816571363,127330109525608214108235518132187589212885000130364886519407084481084616068244765173201388,8544979003259146157872458666302510946975415657028014980265150592329003431275146428499649387870702,20284846164660239679130973533747695,8544979003259146180109065247474627035065197904159019924730352948787821023681866289247493548718584,168166814848183510614015715874495281660,15543226260450221475727396930390369612644744599699315300031641646392828058945140472319]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 135083496727781324626643695632029439777940373829673068362894106782673186311657918868349482223916892683058799288817611844471877035770599757959997800122878044369517330294386125619727039103027905199250822990195492258191567190547652435885158678290503410196535624858076458892757548477317322505896379670369104511781169529117411823199732759161042236284945241580520076033930308072348548712370186700686029335730879416549383420688733950168057262931505365974175260796246076350775265142758578012835864089942483609367439644385194838373278670783069110965398161891818789130277494122639119754702689254546571695013478261665808994122404164694806724540891484039800337997056860971991980161468734423882572519404664135811735631889800085452834430186730841369412199378368503723310126616367966098607338957042036745572408670080426515638632445883004299448276358294515124652117304272080842815344575283646532843134152608414780241058737044432929540389099511085518129525084648959714752805116501903769752798347371760569250846398517767316068863525557991603387935611251781377255932210622274455414518188718621477499069932689618716223164033818286340664020115909200362957445227663956485401063592156662760272876950062504986607009728197127689908858411246842767918256017718664674323827008085664698046077222397028025990426989146496816683310166440200439378896473161490461174569217932204153464564327095077998212095480851581727196303152559463416106996806929217234569327511906666770542659856796627054192815959924787301494412010337878351611878200323658425341000874929449539758625093709271064432126788269187123581144483500000475924096494495915111152529523845911865956730708660214977292203545234439292268019846815528370308722825550241561816991634044910741547611098477830645503981107079926709918017783225831771751148757632228632895297276977626440739852466128331538677931155232962367714754090019788868371638443414570600401935768845968807297316993419983871170058412655687855434131987610084876186855733665970949734405716386135923737712734531691178539717258289632872945148460878897370621859225617045473103089021701826498476890912194809681144725542611202713227404406900601603453558578765918191921229266672823794519310973074927041625413899411024051612692085289071142251824271385901718342066930262816122648980149439603221114692894480637751077136238030442928398192866889436039791755770829293294494311719933745419584701554381725947117595980781356648536115487687542518323244120455246444848549628070230091624417705671727768335390239683189298429657999134327250896176130670710299483899774730311118067189191796055340908965423592263039140412423076497635608670879219419386244780358992226574400587978161675622637397864706973333103115314679420068728739640563729877539546413029655006911407244756653760828948561966078736183672079611987888276734560315243235828571163036761106852556466933038066686006994652282419143898812322670842996899460479738421076330315416601924176364943538025719743736996517125030919769184022372240112748660)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [275667556979220712499296875,127330109599728717734031003653546830865466740500342328083967420830991674887890927407250043,28272424586747638101289273927412259852572953771862212626642670197454846591,77655945460252945686496117469729983947004433297069039868864029498696916844368552379244784271376136852,51427902773916948053555750052744602998581734572966543411297117,3451291170123817711105727716287077222587029077710265852542376794307422,15543226264064637918256348840163281883571324370873539737542023998442709037820826008424,28272977346292675559863244938440273262465156251001031409791638029766409173,231607150074928908080438030937340267932697477081672572041759676734600314272730,15543241090885226120943751171188881030619880953155659955602803828510870383002295122910,25475914766627096899858909533486047,2535592585820304750312342207456,28272963854800810794402768191063610660947401958959363648497611928312396769,25151356629110853625134670737816546,15543137328507515779441106899138832728220345170359445482810337676984516033318612810725,11151712112845665367448994356736367393067908073,10347230263158903129969085657698028977588138800739454130872317445316753905645754879228629897624555,309522645737428285728439276,231612120033354301829479788991510408154690645045249355657341794072387187031024,421287737650459800434095228487075701545383475597243919968867466225,3451289536470967937669583517701309073047052912174791881404609444363250,2416744297419774144188091251699,15543241092694477501734305982125972835599030845394208928609245953089460494421518629886,3451223704436967541657999630322886905299228787204302433959983606316031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 43796167607559771079645051116775970323823929774841803734022461794488783118469055811443458448448743362744035322905888396091368673837985078421846378563020924319707199358866588805198849008034331977893848611309827202280903814053602906376422311397870501466230593451795589233459264921831341069004044747812431111614583690925462000822213181948135496245715893309106170259644129268681428449718272197864803805659436373681995258501916878954391465358068057122456538328593681321384168136277909795265501516492997853355081492210847703020937221389586143620770416694791898535468282295431471275729792090583160620548929826979013464040273033012094461915946313636874230810829463590704534775641465992458426654256248951058682766209555880629401045095021074284440091015616640250127715697119131903465219345721505841708014861909694160971186763469061525247080909947180105072816678844399931325874314314539688050662484581292422942876293302342765689819160398704351108145455425620301071629234650507430291229454134478374946385732610429190543398587116224288204424031957918731701703274045716949364212120706164613567057247923297517817459148038954650550017631132442770143009040906170197960049725966519790760643296676387987889407385059019055429078101518434693104028469971766346998014399401039714821986257686455351384578885944638693444929744997555168058317726333122374021158838224838368741411465596010466277344908073947394985855170739801125403827418560384350208622186736748595769300810038097956241941533654549950487753894987510472864255582149391266218082295296270325081283557280847387058659875644674975362549456964536460682408666929200592423656625241015697969981706352274981409659180870981625936504781769827850176881857199187121034858319294439535199667126056423429490534882817892105628198108270198398799191998929355237978724581402380061547883685290789484930625139022779443849027381246324614947358207834558510495024998853211470610506428675423770143934087306827416849987488289073700448192046532105653988019037014313764871907767442253092202234572318425967545578616267128534228234723055619788111207263675888015102300364914309944539201022972331543606123779281125221843148796842736320460228248730753515867252232789417922166357794799893221910139576225969285954754373997944488520344880741503579474695353144216733037621921698991979929890456242234481533661713928928094614433809398006750522245490251161090806949810341589349122673316197841801358704561733475523949965604314016969437993444265833328436800549041728236171712085329886962778648252958447756177900366780142808719312196922467165401287925305870144023283047192350335909307565408098939562414105911652918912639312972879552556683142010891793023734494642143435078529062377064778788340067970284400298859534230313404370723901687376447923153904880975304910332479577030172506434641544901896881076292530344821208102305318788491772629317309560819242254584863053134574626873520047422)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451189146832566685156108111766124147059781432092622192387162523843584,11240566564731913744013162069471795005872552966,3070196483124643542324197964807,15543159520779817547935692485734169008524082292089397397295655923634741320592699341834,23319278725499609594891,5709682305021128614982271691726413256130051085,3451189146832566685156839040990751186763868406794726587163467077041171,3451243453906962731469358086190630215994244137275926323634728235613204,28272990846012867978647678500306661396480353337672081799705175877026233365,28272761651906382595509982868901609024407555854426307144440310769048796182,28272761658493221638927584008348111640913981362164817215955978600949136407,28272761658488400824794807037521485754636957874357250606974630222443232280,3451189146832566709106100996637261451496162058846009877290572300860442,421287737650459803357678344302114817094494731360873701112099552283,3451189146832566709108293828972522664247754435593313321585446560381980,3451292825069381244617416988110759373698612120833689274889937101962269,3451292825070435631481451895200476789361785527218293552494749955308574,3451289533659586478004620016376621151575484911116011536889325049265183,3451256622363089401117611085006096033994906874825419220999233824799777,421299990798249559313926460120483842153610668201606829462625631266,3451289533658850880145004389724609145002452762707874542110676920220707,3451289533659439358432696891046218750260878481434384137933595423456292,421295974409446061257995487740117021126452189562063852436815002661,421287737650459803357946024044497395538055961376136880075274370086,421295973673848201642368835728110448094303781425069073788685958183,3451217124226788758909273783024313371513850837137103748682979696622633,3451243453906864651754742669303695281784506517488174724330908485073962,3451243453906643942464938538073196381463093163433156879743586109668395,231612340781387742042848804450338223064157504447407960691268518215639970528303,3451263201769137096728808457688080466415527038737309748593602459515953,28272761600893531778741739450468694167252721101383027280682883665093377074,231609027754396966504084648729435337821526028984782733596630446439008012516403,231612119938956637671176575547979896541706488234190755191980538278903091739700,28272990794994793877607801828676027983645928280028530364638087297691991093,28272990809810964224039087423905346665438919212345684716369701532001549366,28272586346427641005101098781309329412341575503374045646146189232775806007,231612119911980235958452723695449717924327114414512906883854386735278961114168,231610463506364953134193519751534438033495495384176005526569426598942563286073,28272262827068036956490478793161434282640481291081823512620448257313520700,28272734691958309374081461585083141569123581444005739937541908021294054461,1043079802252940652453689961525183912456030106432776959357819527220660682183151814451900890176,28272990790062900201561285606961747044456462476372467977144125146922925121,231610463452445059799892240164393240194731403925927938792504828045595375483970,231612341010565388460290753841976641201303435164528612473466583275736134499395,231609027713950464485129404213266061493461608776363190558805436351005292674116,231610463506364953134193519753727270368770665273202227637585973007802595982405,3451263201769137096728808457688080466415527038737309748593602459515974,3451289533659169639217504494607147681184100027018067239848091109473351,28272963861383631781601858973917874417474106714737512175394078057409985609,1897341155364019989095579515211653208934251283643936425356555941561887075794336843,28272963839988859126246238787713357737457211326161488174306459419545615436,231612341010530831458516219788474895749252900005406697813360658538662082821197,15543226264069165598667806920361443361650736505127428518973864575270095557963992185934,231606377079341358747570023227493265540691627992287651388039536912178353192015,28272586389217187517387627185528350079794886325336848712285926917141347409,421295973992607274142473718266646629741568091617766811202875210834,231612119777198603172830057986020005590275615741552999827752384391652341365844,1897368295460205094917952804842487809106588735104387874160041073990109686842440789,1897368297227079131164750062402540252768142201074122277980144340267886598257818710,1897351107351035633018272696289815472629597127608327737316278353929348281399163991,28272963871253445249458536544014544508403450080989866010750762279962066009,1897368297447921471751305547395616658762339046758020370897908172098448669000252506,231612120114239079751311990837876032202347818204073692571663924311459565059163,231609027646524269744335665432116876560696684269902859152595362414040617761884,231612340633075118452641971074038844757555119979076282876107998226080198474845,28272990841076756090234982429119082806798491982184398629352533895064501405,231612120114239080755010738382123331636240347629419640915864902929477316558045,1897366487975846564361218339777568582115301085689327508666096589692906128584654047,231612341010547289919225124689631624070654529482871528348979338429759881133366,28272990834495541329972287755636977057615260543554716268315105838087716151,309522350535468912777805183,421300392532760624061495361965828431059969946008409484703023676859,3451289533658532091140584841607161353333867985814681180402692001807804,1897368297558268577895004700595431675808422447610740466803410910955879518752914881,1897368297558309027687429629247400503671426800508950951607064751854894130662391240,231612341010530831056781708723727059184039933005087363437935816159757733903821,1897368297558268577894602426616004624003423924968064098674078641280337325100809679,15543226270401214693832086064288964771486183779628400147041062358919254839506678758864,1897358342258037187369001875792244821803462801264909728664180743749010155241389526,28272761640389055897794734816211199999252855935500109998544227119821405655,231609469344797325765180638514385776045164770821000593279782695943643042069986,379620269830417386161749476,421294969116861249969315391488945276020520099606435555377996021221,3109858921414632362676747091430,353934872452848664491367885220452628119017,1897368297227267837620754891759314326354388049918866233096131311255617337392283116,62478989842477589834827242707190857203,231609027727390943700631921954264031605268639835295294591923129088291661331960,231612229760240145935385570933340050288089997926105771253542796348354093432319]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 126749518533919746014764234512688552003818309523114868886113505353910627823359494096528811545057106013991227639105196678604229444267002029579510845870553341108364979964105579313249842619393335565126809866168641397810093937329554857910155270697741998081110187226231288134782978600851574081720691110226383527358038450256247317397868158407095174646379226291625535035483248651227127114782806317752466146549953665866691974155215504431652542793836376114349998499814961116687532618936658518544613984759666116199479032661131501511687636886857473266639501513926737143925955081027550106130018907459070370492143479437554044739469203390112241221950983534567013574531278288233288995156235707498952452317492296716357531873021013682801577942830230670767611799469626272951024202712797048045361042783465075033278454178880335199967476778975308033040668236430091713248673701541893703420845868624549716173952766568481957629018537051236629015768959487053800737866923327201602462754397146584911906832121567634878045344033084001907285405814927225923376754375794212276363925992727027093191655971695941535148143897561160153292409987390767291135322132540344567089467819443356350431722865423097224402454559750622493434877021670414987852935962087306372699241057059046348165690932573843022887879297798645971762705408469365405051851867311437403940387100290423913297068819855038126754975674863338808819120073939492607001307917192517283047106187666785470012215563010163390112429294506355009179790459026125348960493651684085163320570811873112036191939034426359889999294555691840480991177105369065116719039768363643379738380348952407379069484973336069331689614223599154005612264727362490026557804240024064896363195853155362402590267432217932635260682665987053637295292913262739201262279866975122434037827063885968158189873441175195047053080989915846042689594082296414247575302006352690986800010406721887728380979339802392400829745031253211780132476260114380266021956323420302368100568730422685683102271952762103514911339051342101023283342418344613018137838518398407474612532940179497163134946504908042342778243778914823296660320074165667716733080255356884941276607270429295936528103835231562215218599497450079891097608988489465930819759596762626912298481591159090935968690256870904847568302159345674942134094311916966377782178194531979884271982592539933343334437722922938405272087385832788973938970334281391705213327954505809400698340315689229219115049490826797925653672134513483863864662703496598689993706028939341536608329310062104926742934776432717978030018767966843071534252692637806013487968649999596633716587323116311559693297119478917155318451361467243502847299597688482704309794060608815216229986498417557203254815404830993980018160962906908416864582447005547480213990035670373106848460284523300718712064201365016885513928538540515917103379849486650806493904147406685612814026519374482687446715471787862209579284137043393777217200478410181151215779727859137858375244101888720713731989136470964029658853676982346672930379917461513706178630040907425041709423223961273462873149883724246646318405249734276369865513088031963148758660101304864104155614456054110405648912356978693217787291098876087711072308554565527459661370255847061254357951537702367707216583365792079050316231082974)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421300191665505091687710902867074856272824646397496999224839945730,3451289528837717976322912045201427625872731541219282366003484833005059,703364615022898152623367240154655827267140582333968514638929373827736624250646621680456200073344164216324,3127258456657668022669916315828587449439739803461883508882058724398812660731714268351498087040927525874188221963737939462,77655945460252945686496117469729983947003629877089768144831392883340474627305362037634234325693709833,231612340808331232258551632819117429696623457451678649147185645518171459730956,231612340633037269839126472160794213270239851139755439726165514466525208034830,1897368294465841314522124059941226195109804860536876562236747894509783303137967651,28272990846012063823037614778075126704021806099038640162428068991819759146,1897368290821584442036861880533328391499492689399501361471070307592873481346137643,664274385007897570729283539275122165595694,231612340633086642207753934361166270276306526450786581400240747862153281584693,3451189146832566685156108111766124147060098351996677177535448235294263,1897368297558309027687429629259373490995139559419185580307263769951708699230649914,1897368297558551698474431618722932712817937359954669826935869457773737152066010690,190000304995251390914337036386983531295062489100376242095260164929492667627696399148039765,3451189146832566700126634936761857052194661227099434576827260479651502,15543241093593691623149699297651760736419184851512365546478028542018518244214770155225,127330170330346493033383015286705398706089975742722242553400821955444364347470791569850183,1897365576944492942438531640585369344563198086951600724989753224495512477563273095,421287737650459800434095076038580748339056029966860199147596595136,33507808469375222360948313726894019,1043080796899532043126574153456614647441257994624330200991692071685470060764177549466857816009,421294969116861249969315391488945276070052208287686141924057464778,231612120033327975363500693953826204189731819778332234405694650577366444589019,421287737650459800434229054736338368224294351562854718759370670060,421287737650459800434229054736338368224294351562854685771068882925,421287737650459800434229054736338368224294351562854701167184625649,139587412267661287622159964683000001593496740642802,17355015952438286471300492146780175865818486168428454631576892533077819960655096478369439329619132766621650316614274999896262644041826303]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 33775427315144788700117916779629296973355566280938327672891611470139446110504140335234058433310976585347418859826408091437873730566349855365382604388506332134949539130475537725649688553259339511907444796137732869036459823594067425053472227277458518415672574763718676124659315460932293235338060752025207459126858869044831221883233020872158948713911207593101380883697076663005931143245391184823277644554034984280151137388975105265942106178766393976140310945652578314747140450963231612006683946816220586051064929679920666524631773871156220721409173093072529301270197739919535080766107372416779315666923743081636923898353228095713973885845180685932327906290906613840338098931737252035492938647802186884076094394612989853504577298800539663723048917862022447761671630427600569522346986317567164322884356453594425463584315351261359176016664115887350864256758090337956372131867718030829514036374738666247510164608568702328300069855958513217357762253592525257799666006557577115211603461512273069541228017160087764443941010549769886188122094328687545311111817645096745387824628367400824303968724885783329784689310820321139823634050452238824901430165505183735950454385076885988169760121343563734634746162253186768382742214777811487902592248852936683696151388832402010818264851765490894147465508846805099376151893380134259629852565479966996963850633930158380235653456493475609900382228854336494268648631088401013847296286840195920712887609082562796612637617095645455159970107195747105710766545931780925887737168099661441133273356777693403203041308836172113268906818913298632994333063071612443244452689006608805865209441023040723026892300530029968264424245343238257494583387306283612431452202870902670555424789235290719286993355848957665456132325691441730108725768911363633814545129162766957447348733771474903951287000544036149660901341028965092200196450631941852620927000168046012196628570246817543395967052700003764967897840269900751694094192753217372768456808447109857539823465947886298285162265079766422154828708101215602763073783067985586240181814594136979573973654764684004540582175272204675905111706722196369245397182504901771800448457090697510488269000933970606086806760816860732901253616511380368490359730253692702191843894425829532492928644103499356532649681020145271993456622704476885331081710487716312298527203715310407703748362377911549613548670820557925764759369027173999511533031060329967290500088904070799667924368086780391860029659161684098462121778669774648377719349493901993713508752491706274930948679437980873823774145590876926405539945815194000022806434807878369538644405372421079494826805967894645150158277674625705387557519428049365304873039321190423580209198225776980843013299275040727068838232848464728135641597652159216624902763300713272892721384717616528768299906600610704392294485791856264807008506320341201871833900391060093775134156372443909298586533227441394069969)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [43204940484966877989668929101764444255,231607702214639942535817189746704026848616564117131244586386511862181076582496,231612340808331232258772312177002117692227059423588293669626743951765898444897,3451291170124038405434140166143847604312957212581531992566862355284066,421287737650459800434095184943560645103320600125492484427075207275,3451241804987098074924463067309601823745060298689778297194338566717552,421294165647839120474177620507899105439176525215754358040625594483,28272990799931307353408993183601480542423475145703220142635825829159813240,231612340970125468459564806122963174603805803175687665088244564110732166086778,231612340633037269839126472160063328603533108393600779408472685201276101640315,15543233682903624637864137608240405115489409614824163190555481023698433362768981147772,3451287879114703068693643406337821077571873611171697711536349301751989,51426725787409643607677621586740814006232425533044193917583858,14051832809918995437181543755022964291056490546986444591862823621660093384053598959514321423352319]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 15323333924992679903104465535224981822196988959260798317621230772401727781763198770833622902095107270243454912243150035215497125783449776822296407499069705192336324803156556718445793257074731344625406263816462421970124679846056745731229695349436162167442895958168012511468918459850624719691342897757804453805949072237885301673722504133419946329226604714298457716037664215437688136252895713090533231679583604310238199415179328545736666110046221847976874656043437192518695021831109520279936376289558037936712277626231846164909675235146057552787007010449474025685403507587906685652789477686849716574256616064649799130647790055579524091425289712191184583924657122324792355009519511719102251488343279536922424446792657654205755121736031355157354448350044400894731250736725814590173052972068615308817851536643276748449975741593184486207807099694792057455629705660715691654514653084681132352045329941124932587589032734744130424952200274059898726044502128829729504530190616341740679331192470995978663716656292137420108791922728969131991267616750093997900489644137687850167814769305203220019583623156145414728017415588795323678767780070894279574171436737795738523379983820455743722611248544906174208067738107046822850109431107715659143340965431427416817529530830124595205632847459352917494701904304158268911069625459818094158966192272524290997112956450090625590834317058785227007841706436145517424700898087204773469876054704275670011148400610543277502293137766867484900545154365678454610782046075206454382531960977473057100081881973594646493260796897462842603655066524125971033231374649332454096819138358137991730228571668911699062181848071046581245816589225069563670967368308644769907313185854748500048888036538231654991897099856008527971674675010452677294701474332195503051346370884164493602622860162763137924880087001109700073325264732266851728054264578550577508442957991779940692929473672861626844892214701242414998709730137018951776501238244122002523820895450822993222979515180002824259643427478224112678213587823233191881174635940729741031747704792301348077655347345865908585835593724078183492051979842273720831702415918585082798824419339748312414579394477754250828416503393573464149709855841494653549350712941238330243247555658834337324727435436841138855000884883567526016306021185208178600413584283772335260398849969973338498398176678647164396791259750337757111794717860950504353915728774205495004832083650528167934581397591225352232345016336269759427578555067664334486932235462573810192443197463459835848083601944973471205737993488524215827682483994334323588284604638910073639207438991501424831834970841740074396574448475936675204485710667900834205634381854182552206398467394373432802424278527997421585964905589723390049925391228025193231577334204404214406922691925248979180123522398543083395650388724388531012891801792581219354140177964508577846477450547145819528353695197)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6277676487720903760702834666350197022245169132451683812116]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 277 s25 16896 (Replay.Compact.unpack 277 16896 37259072129456717582959052189810486518418867815885057341964667502090125287563888793367647875089295077589387557487627994519489955605362853945802464817699811600004990641628928752531046398101757976564492645890977839977899595934381454953314447035175438606341420437148795774541320024636831233446943793331372156315794983590194440534349302593809920148767979836048455328231798076601348668106561339138911673267619997086473571681968938569178641115759639399565585390862372885010855005865846720152923274575489470534631674575798848830103477950830861982556376157213837337917145268682765204506292169475682536465780930844478727218118708628975567582683499802544955647887000577715483472027772453355753985290632571151889682651585268457477709853466762098813430034738994575641737515894797190916179945788883747612570618852362984651233231219204493645902283541763303354352594414924337855386407003501545670576835686657668779512180404291365706377009312200971317214608637838340269871143136022931379389858351279494982775364806523249592013086676973547719512100873478948048515438431168954711224763056641782539596221222064026452713641592533183909069281204849028083281029977807326241900097086534135805245498131053069445845719497314859992355007137295482284910082854638863324293143460656783565492369019396291774131058071461241589207139423920237289200591806224727470963524483452177661466397338147191788072615030091173743917730195465421958510831104538895381093326717527625445894116054567336466941048582584415367513650628927049523132228283401773)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282465699966116035331019906483984020764704851407929344 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17172
  rw [show get s26 17172 = 115792089237316195429857282465699966116035331019906483984020764704851407929344 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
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
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429857282465699966116035331019906483984020764704851407929344 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=112 ∨ i=121 ∨ i=124 ∨ i=156 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282465699966116035331019906483984020764704851407929344 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282465699966116035331019906483984020764704851407929344 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282465699966116035331019906483984020764704851407929344 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=112 ∨ i.val=121 ∨ i.val=124 ∨ i.val=156 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
