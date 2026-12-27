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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 84122371432581) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 12645793161219)) (.fork (leaf 14844950634499) (leaf 83023128322179))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46731190509573) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 47832447049751)))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118208171548823) (leaf 118208171532435))) (.fork (.fork (leaf 6715326495144419672198) (leaf 7896026202252887867526)) (.fork (leaf 1253401) (leaf 48929945346069))))) (.fork (.fork (.fork (.fork (leaf 48930482233367) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 101715631349911) (leaf 119307280507017)))) (.fork (.fork (.fork (leaf 88520954912905) (leaf 101715631349909)) (.fork (leaf 119307817394325) (leaf 119309428007061))) (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 51129505521691)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165847)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 105014166282391)) (.fork (leaf 105014166282383) (leaf 105014032031895))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 122608365592719))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 18144022470673) (leaf 35736342749213)) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 7084274890716363292816) (.fork (leaf 1335331) (leaf 21442960056323)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 98417767637123) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413531813))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 127004935774371) (leaf 127005338443943))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322024707295297670) (leaf 128104447402149)) (.fork (leaf 128105521160359) (leaf 97318121808009))) (.fork (.fork (leaf 128104447385737) (leaf 128105521225897)) (.fork (leaf 128105521160329) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926672416811) (leaf 59926403964941))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 8707655931444491223180)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967))))) (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015240155307)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416622097))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 91882494582086001678942224)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437923))))) (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 103916265447603)))) (.fork (.fork (.fork (leaf 103915996995749) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 134702859493557))) (.fork (.fork (leaf 101716973625493) (leaf 103915996881045)) (.fork (leaf 134702859460757) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554)) (.fork (leaf 105016045559979) (leaf 105015911276715))) (.fork (.fork (leaf 105015911211163) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (.fork (leaf 9371810785588751548590) (leaf 96716463925156082222497824)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 117111747322053)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))))) (.fork (.fork (.fork (.fork (leaf 6912860231) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 110514274869385))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 7181295691)) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8265082710607389065360))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 102762974726248130400632852)) (.fork (leaf 121510330785941) (.fork (leaf 117112149942421) (leaf 121510330671253)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 119311441748167))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 135804116066455))))) (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018337))) (.fork (.fork (leaf 53332555800609) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63229100073059) (leaf 63228697403427)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66527500738633)) (.fork (leaf 108807456308923179341512744) (leaf 128108608659625))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059))))) (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 139104396091621)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))) (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507192074449) (leaf 132507191877809))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 139104127525053) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 140204578824383))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))) (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3244303)))) (.fork (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3391773))))) (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (leaf 3522847)))) (.fork (.fork (.fork (leaf 3359011) (leaf 3309861)) (.fork (leaf 3227943) (leaf 3326247))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3359023)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3326257)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))))) (.fork (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3211609))) (.fork (.fork (leaf 3539291) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3178857)) (.fork (leaf 3309929) (leaf 3457387))))) (.fork (.fork (.fork (.fork (leaf 3178861) (leaf 3309933)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9663807495))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14228185172) (leaf 15033171975))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 1695755))))) (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 17046683659)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 95668115193886))))) (.fork (.fork (.fork (.fork (leaf 100066161770526) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 131952938975276) (.fork (leaf 139649520484396) (leaf 100067235512366)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 139649654702126) (leaf 12214460470)))) (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 131953610063926) (leaf 139650191573046)) (.fork (leaf 14228774996) (leaf 15033172047))))) (.fork (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596)))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 139653278580836) (leaf 139654083887216)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 6, 30] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [38, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,81367350284302,81369497767951,310099059052560,327691245096977,433244361363474,327692318838803,433245435105300,362878838411285,433247582588950,50583172648986,59379802542107,332092513292316,340888606314525,464033908625439,340889143185440,464034445496353,85771840229410,94568470122531,367281180872740,376077273894949,376077810765862,499223113076775,393671070552104,499224186818601,19596021802,27651444779,27651706924,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,230921334984762,459649822396475,477242008440892,442056560644157,512430675628094,477242006474815,28725186624,28725579841,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,58794152008,63089119305,63089512522,63086891083,34536232497912903700557,239718501879886,204529832726607,239714204815440,459650896138321,521224621297746,459650894303315,521223547293780,450852653797461,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,32174977212080062009449,208931102888042,195736424386667,208930563919980,477245766996077,543217001664622,477245765029999,472846644777072,543216462696561,208932176760946,204533591281779,208931637792884,490441517404277,486042931925110,490440978436215,481642737930360,34536448719079703908473,244119770468474,230925091967099,244119231500412,525629111111805,512434432610430,525628574109823,543222907768960,525628572143745,244120844341378,239722258862211,244120305373316,525630184984709,521231601340550,521231599505543,525629647851656,525629646016649,516831405510794,31947657355,33021399180,31408623757,33021464718,31946543248,31945494673,33020809362,33020285075,33019236500,22281818261,66311590038,67385331863,65774129304,65773605017,65772556442,66311000220,66310475933,66309427358,67384742047,67383169184,60941766817,60940718242,56645750947,302267762492004626020765860,274910391472293,266113224183974,266113223659687,274909317206184,274909316681897,547622564303018,547622563254443,556418657325228,556418656276653,538822176313518,538822175264943,538817880297648,279308438048945,266113761120434,266113760596147,266113759547572,279307900129461,279307899080886,261711418069175,261707123101880,547623101763769,547623101239482,560817241297083,560817240772796,279309511921853,274910928015550,274910927491263,274910926442688,279308974526657,279308974002370,279308972953795,270508584964292,270504289996997,560818852565190,556420268658887,556420268134600,556420267086025,560818315169994,560818314645707,560818313597132,552017925607629,552013630640334,30507002302834934255472677865918673,379611858025047785011482835,25962752060549764298613802255945941,25962752060549764190503218990452951,3723878398533908715133967536345,33946116849130403926236,35421892403824187412703,374793864665728548109258979,2416744297419774144179768430820,25962752021863400147132925538177259,218841106616742743149580527,295005647204103767823323378,25962752021863695240977312612389112,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,129757137703194,120959970414875,120959969890588,129756063437085,129756062912798,411265941475615,398071264547104,398071264022817,411265404080418,411265403556131,31289353326164871090468,33650536567599693697317,394124871286943072905269542,33945864629959086248231,472847183614248,481643276636457,468448598135082,481643813507371,472846644646188,481642737668397,235322603573550,222127925072175,516831944216881,503637265715506,516832481087795,508035312226612,516831405248821,25962752060549764262585005237047607,2357267556681259372349974155576,2525699946428766109927489311035,110874169660,86178107709,26714110299565811962175,220047817025446136090661186,37635807919851809476932,379619974628471217820340550,93181881081063554290827707446968378520659747344713,257527913381994995692802379,2079954478262363281442927645004,2079965361398734984301899256141,276870726549865660946780495,3179184782133857213496648733010,111947911508,110876397910,473913975381508598435877208,2476177510334555939557612818777,494455678061052546466845019,158197117715687752731464747466059223391,2367220645020199975997378335072,295012731600610359648588130,2060145022143449308805405741411,2476152119350389026210031047013,2139382855178826834701491671398,116241895783,116243075432,3733781910583041524623104545130,2416744296976998214624686018924,2060145021258005580073207730541,36750364204313750999407,295010370147117758516138353,278084965896596592349352307,19797493857452180194914308276294005,19797493857452180284986300823703928,2228553225847193157073919119738,33650536567599694778747,31288614639056880046461,3268312835528038054057002471807,102823137665,84567363971,116242747781,2416750342639168027681126224262,102286266759,113023685000,102284235145,110874038666,101210362251,2476152119350389037211321176460,150217206283132452946403880950904787341,30550979072081988686224,1709784646780773366659653855012440492937618,102284431763,3773395991840173693419877044628,696981374102783336584288512231770890441109,113021522326,110337495447,696979375635865440794415236090395668844953,478750269027835068952154522,3723878398533872666537954611611,3819501137640591773,3070237586602510439716137669022,696981373615926277934134157719443315626400,3119751561396466806824579043745,2198811231504886504404969623970,113022505379,27747218134252147839397,2535609513438380717716632736166,37783417958417406103977,3783299521305122794240196153770,470287788290532664729211310,105505984943,67797605706495997883648211980384342451,3070244840157428127491185906100,17038803896423976533677224471531940460506321333,85080896402656397139494066357909393849,302266581756288517379789242,461828407236833154376339901,3763492480381354750471275680192,10304702164991478401066422056653249,111948763586,301056475002715806500065732,10304702166201142054406405964435914,37783526058004213338572,111950074317,3793203041324257920268678074831,25151356591633120091278263918105041,3783299521305122734857978089938,1743223907391919235605163545043,2139382855178826834700954407380,25151445801896717317554086385226197,3525797111177821447951515521494,114095002071,112487010776,3080149578991026791500423827930,3723878399419406515654096589275,2357267556681259363553881133532,1881880445346907620353327534557,101211345375,46773449806549502104435078530350984275945695023588,2535609513438380752900200042984,297430878405763610013012457,2535592586705838537842948084203,2535609513438380695726400180717,3169281252668854067275066937838,10304078169458791172989369094705647,309522645611292299977789937,1733320387077744297390018793970,20771713137710892578834817741558263,19554471362786811105982609728344568,696981374102783336584288512231770889916922,696981373615767788967665741560503438676475,37487819466751489380861,309522645611314291016176126,25962752060549764298616001279201791]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4412248107608931120647170692860651077082210599253174014360883324480375806753161935789689912907617345301158100122979525620347309103079089998568683494566693392887450840038883289893430927122887520258852892483012247989281475265337989179857583561489448232539084462064458321928428552136394039316165493952094243694681326672341759995641425109372311028637083670378067934948956948336698345421813286989014166556573831247528448498663048503678863856710972107332480831826292553771054556981398442176874234225383754985259115040438602500298688070240751809046740400070206456699537097786537514161586285953655889069315838315138942099091824968266727302916792276123586942834301521289948868763253750872655877045752255146180701643049082351202320513173133712498027912239787280091621003746460771599639409921561279233210720470871808048626759239556276013479101186079492989196231433908278983779329093013440876587995099584614785727645554096138308378270695240238057518778202759389726555301953230432611563378776721036654116116628743550480182794422308328345438891366763521948761865689552278867788560064562994110679869741684171509951877594767760730759501869809932214370844079809353676270340278955057598864881449738984768925570863009409264904768598162814143710340966209224163737505468498335947954427197722867595704383756098811722251250754626792227515203799884455754161865347369785224185187620254071197804683023113634004816999313870594048729963193968325020928927924828915668772467098989975498733929008895513847493019685717241221630186502626297957316778351455222190613142811584784236274938255502258619454441123077553304060307083904358421558055076517132524226037552520812342746294127070318052687374058344905277022341129105112746372480067478693841256159581412930182106632835696611749452751213590967149635565224132125526693276085081836693470021747507473577873616316544493837878600820200064138727972592500799645036024098644663160317651659634529550726068780634112267519488353682762323937091084270237322620003696741916445793249963966414789829323426884782522787182271586504453522979335406847014954407884201519498035426761452570767814779647653639565299698132431544435605901948175112313045980405336662865458672110212947938539299417997009739931004789970070373820398131875624365057370861952233853618120273359465088298813438236300777706061695586705650954002094162247026175460791035800347620619813300995475904853410354515589143383778347429762901064457683328011420668133975713127771093257621391820233257887254997585076433744830423616182877284794509197973372130698245011708372979363641080980672134633947508834317450221010951134327300594719826639171204791809177473260170580842007315970078366432120058246921781179315373977930830458358450160406009196784438015793799587881604497172706327615141421854503665229141855201393600979389255638656969182470671984489754853781239405126678589237368621102571982951227130591116695304374780953034586972636843104322687157831746887044230790780107177375012582333270113013645033784508922454753390755287802779648177914639072947155454229601831046123167625150847787774917049894652668142557154243307562112976334218509617972945344992478136794818553743933410059939370188961732640109187844088175955485717846826749859058373910946474499883437082559040853034192545685309044533100547643929982703291247953221814190262922325604148891163414270278752833302725429514315369308322893580727928790012070002731858521810511020514820192336083805859947466684924069545797745317682179921683632878742538667711489558493955044029731595834274493457117610455668789545965060956785677904742208445574096780764185773949022318787261596331670511592271782297804127386541545107070441167749477644426632469550078470703147882930289950032520936907238362790856120676797830782618670861782813416415519758592780659826177477461100205679932167104043362300030009467730634094924292835447253744807274682878578784701048250729873632477358896726539008805469426145082845428412771727128742948583594790298284141065355736691359417721376160057980431109591219944844317326163867772902706634965099339285724794892984340242398974220756838131805755310841805840449119209183818454280164690400032791254053856795739421109542185482907435672044527455844321193630984067193409977263353309874778977402139491947095864476021512944720735356786714678617132740950135813227436752392250488679078558596841809752351836402731643223473651714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752060549764298607202233389568,24339961175909654795021939850646018,23204007592449161808782309384983044,25475914766626949163754738743677446,25151356598886822673028004585443847,25151386309447765522154602164425224,3109780340941191454815375233546,25151356598886822673028006196384267,308312391481982579375968781,86177976846,3773395991840173693417729036819,696981374102783336584288512231768742433300,70456386216624323759461067773664432664,111946928665,86177124890,115170382363,461828554846790351815905826,3367340786149004507199608328739,30992789678531565930422283925426726,3783298311641415349487571767847,250273620774712451441103407,479948568225676996370371121,4288379048182891887777912721970,101210690099,479958604479581744309408309,400169500385016218778800694,70457359891139638563532955323616924217,110873776698,5709671416650001142816093063617878126127649339,1709726168700643943845543476688374083588678,149813151374939005244719935179436677557074437509713,33060294644285462057554,115168023123,4612246824929923669,24339961175909507221069350174233175,30506011840789780536677421982454360,25475914766627096899847914417197657,696982703574227489305465605738508566008410,455783925748717205942375004,115168154205,3119720129029576518541408604767,37635771961429442105953,4594210436187886179,253228318989209752806616308309103350378,195868859424670205243167339,227305210955793596409877100,101209379437,2535607095586705459667439325807,276871759909884336914338417,250275096676392127540925045,3723878398533908688737902826104,268405146651490075718423161,116242879098,25475914766626949163759140548285051,2179035628556287330485604749959,250275687062285475521106571,3763492480676610742045980365453,3773352469772257303688145932943,25475914764209097614608468057952914,2416724952245134753316167357075,30506011840789780536677421982454420,34156776173469107190387181735416469,85080734083956028483959120700346536599,3367345621852282965716307153560,25962752021863695313052498836361881,250273620720460315686310559,18287738204281398575428935275923534063506330281,253892933046530587658666959617190630058,696979375635865440794415236090395400508083,2050237874164552062214156587705,36749283285420354081470,19554293094585450660513369402806978,250273177998602546657006279,3763492480381408725488492253909,2337511298759113074572677255899,30507002302834934255441878655406812,9244632747415318955923714221519045287580169900499756716781,10616439774927179526499474772392243822866076398,3451213831208805401744220794884614474610077845573295902029837260198734,1747775317240073441326516306448485392192348,5076131131606797299671546145629865375048857277620972065638,3451213831208903487445512828976942594001539587660815211450193935242114,25962752021863695313052498299491242,213351479155282403686396023352931914674,3179184781838691271915131999159,3451213831208805401744220794884614474610077845566802540022896123483068,1742383307445192957154036380741738002027455,3763492480381300689674971222976,2823763812458155104959447677003024416558666385287859689025770668444813644788569040,75639489855395952942401962244116801604782853624786,15543218838899345327086825891333273706761485364425276389601641754259950066210964411391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2825519436348468458957353910948213683690181449641166343426057324137413890252859197572402947459264626972315861085007405570435414758848107928573374163561131969342821353378971573168425898303014837452187946913021450632872441157707221170307906077292851151890202727565700374702258287447354373160603490862363276353647243868748817436176058373548300363212850114055833532257862060615844821234295187904766932837835412798489082560674300335999357992152605503817245211903542975256204373147466722163097441845011754799767185563467785553476520901548346635286624153588204578806087276645097806655296932920613671214399692865342613929124068159750871433980709127822857026988839527664806845686551179377478273032039535182017207403956215178938597499493730678230186650131546541142073992375760324043752679883098497019256641438284229919452422848842999054389170802363978696447463026529528132165159995665847574637523256908965010866929770787682199791589926491543694858681757027643869619807011021186105277912868273879171684369319633066974899986272190198600082330512799894234793037867529094482696637138098631749519013690219011664008952588582055060539355872021487053436998250490371490030923976678598716396771485771890736890908539356140753860660436570290693255800971077162657259595301992841408319273021111326974041028104639505486999195896401691959879684017958647058524063418887745634076876783304812569936987703505796267373429018514468267749882385215616066796851279206316286608014070854193251438768553827979220196554153066110838019947634085702755608343967827574167736933527848061443539512619239536889256638086396930467560467686395262169714045238356864399525895994141036362771763478288183799600768814620517757294229638512342448384482180093808832746077753773914323476927311252440713659654679782002618263109312047437258631250003139682365983145433371142908688102758991208311801777213537085904375865023223822720654892720545910488252918595197909359147826564491930601923980803844916801775709073852162650735469680835376081228578873430820909971225679780959173759212706240920541330394115142016007851861673048479471443862754055141089951383936686175459424758611062725200875140763815100552346080856090333613085928574842243742260206669586897908476043745447071389695309636064639078500083269104596154739237908500451028180149047181289806290933988299957372221694095132338412485205813519114243212693700168785285348476751103918562063825993066053961223323574954017908476680126170119249115693258233650770245434678866377761401245851821848029862192477740241174807338823523986282272026774518877216371670511761160068953261553309669019040389807304217926090262882404962379291723769619893148206494744341937720602293632191523257777017825817937335292163043311741745780844707269800994406370942958909425109741496816257714939757962171048233932250437492285403187532601631167871102546345518830035999913762745436986733423106917628154742160330893300751395216740838218097694251621222628728655082738865276301688985867170740137745581188584288755711859897139187376199936979631996120517700174871098463875078197069010112203131915754194936477582409286094031756579873909245420408897262348140648)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22717170333585490824875045145941119,3763492480381300654490599134348,3763492480381300654491941311629,2050237874164552062214156883150,30551087140883816682742,1742383307688740362582105116774653260207408,111947453790,3723985993964926174641589589343,51428197057961778401782053013974750255316512193757319267259901,374776154674522877107836415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 158604364455029784698897876072917273604475356451109754122766460112135840547556296030338882068477806900444891706604384989983173763114260738082600577867239662866332263952228497560808968287517197409480830137422169729501034513606073888181259889170516055321617340643231302811292915731559655610404376749256184980782958064820592189782635883894086037880818202449656462777527602269689721099868666397926278562846970940485061587924779767386252160504221821807414900415983594879910694205577789936294039714673798157922194417912030603719841686313416991874826595424037632849317278013840124899044165754054592448739410531307347705264977317370701018407778985226426784935716701776112775432552235063842935669237933940141427888576027361961099305375660863127637813619034082686007920515416338147612288564430430065748792306623178034227707179440367429186534612088421531153986429812755983621769289333438731246467220292253220007326841853268287126651058367411713403981886696288024522580516771302315092614681282447471975137465302673800181678564983465096800797640562110732530524977381213565406451977903858112036025268790992155968617301107940760777455543775804252839345783353453719936356394900074267732908528224774696021088640045486574887753371601977904259561950982697773705928954605170475199734147807270958606218518921740995090711238679408881293367151050701268607204085034191718458989498302512102049136739247661528080744524335994288245332182327700131987481144083905917664374336879449367487411199049203565845735603993672004125003954731811688609256917832973632041155140472512996261314436158561052137101556198577869274579112372040078852862309702717243836814451780518409291085323370858300101275981607177141376952164395321607999848306697878684212582881866451766166952409124329998520267217991616572174128167530620699739869580343706485017111803754274888582462098531418110708959248389066075799920421467545032904683388722914877487716853422643544040274512410804546690397726266662112369975962260119214877241254691822410651363980570142959361847296442257210410369483114071916383325739097665415437219365409136605607351513130478625907235897177542414101069253949715784322613980284059458150539506752065984195428468820756739849733404992434514072229807090008236232482477650844077197353562263886112743118061653450084566725818533349157630299468520584893343694622272838385432150357295982925767772894628320361448358735837117348506835550305303292425178133437364939026348963073970612282934260601869482413269785200911732189345007834166488554631723774312606965697471969330871326869871226530179475368462231802435249634085692398666026346366027741750373926870314293534317026352407399615052740555494451633744729597302093364471140947549160874780350346674349594128660787144238201254744423770937226991267455922276063016359009712119771997407568412217004368327562575562015934049435856)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3109852885197285618142229108225,67798417171261757632956485501488141829,421290750904516022573225589466892985067306703750624532007698208262,114094020111,113020540432,86176994833,110873253394,86177191443,3793203032468739777818263033364,302259497341767517918795290,241814238730091270764697115,109799773724,2416709232076886589510595155487,305892030166741407243736609,2416716485041508486718147040802,249922448552422044946299815446302037542,37339633152170875229736,3070233959825105641224507954729,51427093616271370864243990005963163306937311154005245304936144,1687938129792211113576514060712969029588691,3179184781248341435964895008468,37782661243688307365598,231607039646997232659922907774535192113277405201221250469377134466695991039724,24339961197672090489566137200580364,4080405121582948001594859329411,421290750904495070119842110193274465213993227397128483736359180215,421290750904510036262519060303822399855245656834882110373434922947,231607039647002169173594862413195463455291673537540870865747977861455365969867,3451274718091498534314992092078922079761602151549041240830934485211094,127328955821367088479674295705582090946410472436744308314238487239198550544748627339679743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 564598330928907561232282368685294292299793749714399003903855461726014013764310318721736357983772320044768012833871455831068762933431861536699538559490225435930749589818793525543295352071602624095692057241402471667700287587503138453810765855225564737626853511721716551879448061137386223520043196611668385523120094520382637797539317741782708886483359707516425317032073410522180235726844475210677568983923607813981084514372932305114112277319612494841720765143547490566270148446532344760827893018369190227609204102195964705393362485857897144232071665174878729707722768872765022805916758141142218831081741606242807691319587715730577454692660396908043523389364790773166294608466712821841345502282323760427175995794942177565857963086805243018675965335177858761598349319395770684675839625176403373114987920655764510408529794817682498646402297535567301582455943374354640249168898412871971307178268417329356424054256559812609391562350244788119598576421264232136333310935039779751830767912056450991047620899502526282740799130022009774231239171634758190896978435422298035293760658592271814247900889801551167769191204831172871274587930465386598840221144008270639646546114606421547716726737255428841151377977156940917793788427518580797989640744526691013134968239814344318135925774199235518260586246815074771281820147983036136730573468297895222117978749133408270012497134167850085764768541081734407786488396505406669655018963488003322985232061473443081203965070396368442417830140711808958367467039282403415399199035618486909246792943191952918353139849918541073832155189362155179729781703978592247259398526387790252491750063132789759104979891543522062108791541327419842355890117890533586515312752672786023588644611758611936479814452786670098598193276773491643998888685702649013944501909768487771684894205897520651415316364220084852080148499043591820328472305189714836293357711584965674371577794495702551282239398039617325829000842640383997059367704557884831561626549770760130005444036022690863902654047717696346432368240159910325166332118074791076031899231519992125461146842287252550207197082673456224446995153849244840740393461598604246230221504822978332228570282047518006324234021539092299003850212033411054268727097511239078475634290701595377256681937599667782785107390110555214997266628578476186545170631823494443786304452870769910196309762761150362935637410287727226066680567001811398116858836105177880496593561681295006832544403339209248737186382912564797427311136902397420124642794858039259732274136867079965084794116677451755579789477755927467836136018064401814235130203427627815767239416174190869962122490610369769579657025893538139508113032303715334710276103129005800326306190409067720744432026891187904105646351735844808723831564663406274268723366871297292285042694574915060729289251070538446663328637133306718572369923477114896910412828490873482459932058165969278)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647150034184015812746,23041728506159402222755220095015132,3080149569840360739476367481053,25962752021863695313052503131986142,3070273863969513885511768938719,67797605706496000835523644320311875811,34831632655246777522405,162185288738393533331874391573643827433,3070237586159788581942008256747,3723874771756071478709736741102,3624823851101936661010415196399,696981374102783355927101626065837685217538,83086648750900355681845256572353124612,374784271350003903954098438,84416120135595684984141948115236296974,489630011036498777707059472,3723878399124258614864468777237,3783299521305122770042350180630,70456386216624325530816945786311743770,9317956058027188911068416241286539404453251273538647955742,32470161148251430590752,454574999821002989960436003,379620269776376397172644132,116241963303,23909826915584906828073,4576057476125530413,33649779844097590303023,35420667275173707651377,26861378024972473801011,20284846164662158320711406885869878,696981374021574437365432458743059357407548,23909718829193849739582,696981373615926245292694270235690526579007,37487062721259958671681,383168100815253521239532163320635263188547134939371842,34684040540910610684228,33059484033738884520262,23909772878986988362060,32321614270791040506190,680645826567375713745676341840716476750159,696982703574187872805471228394173193689424,3724005336778040008708384889169,3763492480676610709047746140498,37486702611429177891156,470287197922664710911760726,459410703171527897864083800,25962752021863695313052498836494683,85080896402675740690495679971961870685,680637185043761743939122031412482794527070,304684728561435151883966815,30507259758095331026126583596063072,374785156793719442012576100,28272909928323850614686232816922352761110664719832837210008192351464233317,28272977316672187996761171867395841810998041848448796716206769829990799719,28272788623376805127829282314988398488322563395739922565660994155968371048,8544987156377194619364865539651941767767045918208851710357161892826119745128955943584175242516841,3451282953649171551001304343166662864076050069297068660412996490533226,3451292826676515478237557272981758208179079965712262461892176582187371,3451251682433963015518168512141600643509159661911534273041572421343596,28272572894432304449810912885058665253473497553854594349828595404025796973,28272653787438149969410375437126655720327538020883995719836192247217297774,3451269786800914682900888080319041013409057322253418950217571366771057,28272909928323851129634666467304244059496703362906591991035462891969878387,3763492480381408751883483224437,32174472690159508330870,30108185147923100735863,32173968282603196324216,32174472685761461819769,27451601799733551110522,34535655966782998518139,33945288098829181196668,34535439789602838223229,27451890065298370402686,34535655962384952007039,31584104809011551476096,29517529023204852636033,25385530408289024743810,30107896891158669957507,26861305980577678694788,31436639013189729229189,285340291935891636538874247,360275537912893099765471624,442483380261475680100227465,336094069753274360757033354,442485446314837330271345035,355439244338615427194231180,423138205676134613663029645,272040779628476411782601103,253902021312832249476520336,1238086331854510674207962864017,1257898213499540007081870236050,3070244848864345375677988149651,1257898213499503969488221247892,30506011840789485046408510727559573,3783298311641415378067088447894,3109856503562975099229216086423,35049271596843900279592537636477336,493256788495342665231178137,493257378863210619048630682,4278468278593876283036271450523,4090272371908672979719595071901,4209143638755366494641562392991,105504938400,475123491568991181428038050,106578024867,106578549156,107654650277,484794307758040261008234919,484794898125908214825687465,489619974782594029768022443,489630601404366731524512173,109799250350,109798988207,109800102320,3451258265255759402186447686676246854995220920610590219167811091995057,3451258265255759402186447686676246854346183813293736765601499050842546,3451258265255759402186447686676246853210368875489243221860452978825651,3451258265255759402186447686676251507374335806230752064188311078345140,3451258265255759402186447686676246853859405982806096675426765019978165,3451258265255759402186447686676246854021665259635310038818343030266294,3451258265255759402186447686687144530799793191809198763047308502145463,3451258265255759402186447686676246853372628152318456585252030989113784,3451258265255759402186447686676246852561292143203864175728978138405305,28272707708975181022711379449474892467503089566150170576519441423121947066,28272707708975181022711379449251814228810095804824917774451769634028263868,3451268141497322732863353164483969280157094060668667830754587324619197,28272707708975181022711379449385689486708967073584027703428847976561154494,28272707708975181022711379449251814234127007787964581266066997875149904319,30255578934535570725312,34682797512225863113153,4863988760683452868,4863953572553267655,421287737650459802261552127214242802825179184718266712161703074250,421287737650459802261552116317231693380438858652856431983438240205,32470161148247404026319,423138205676125801732086224,1267804147680352996499180034514,4169536812676645655879899421139,295011403236843491831716308,19797969280834683930489893802908118,2416677798529620899475105159640,290167876593017188353743321,279819694398664145425769331780353825243,37487062721259959589341,272040779628483008852367838,28272141490852386407437395595632972786882918684609485269908246906492852706,443690829170483356947782119,3451251682433963015518168512141607956047988524070182241287762076408296,2416750342639167902335458449898,3723878398533530386369204689387,3070237586602510439716138195436,231612340754408044901930688470942045950615856591123799976691355214957557750253,285340734711818994744170990,1043089252487450508726476348689433263282690785964973985417165046096055155583027198711099726321,28272411106774304525942435638097529690159569792041015976655053304412150259,30587141450182345155275974572284404,30506962616218127946426125511301622,2436534410725430145565474789879,25962752096817538851023880478267896,2416735833167861145145346497017,2525695107773648276458404780538,37488252071820866034172,26043881732822558899625518589286909,34240327906621554661887]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1675372737057520438481790944085802337831436088510504444702506613458899307644921088424211535278917220555276071943579781931596067363711230602869789475553938628876841067555945950104482259495062044890264369883604964183513449815081961426606449639303290350655022324491458811727253352060403392015511819361129589980614988784053577438247966374294978142901355501311252309233874823515005720497939016279592076481628374532910480705491748508930549834604688983438768202238424197140139548560410906227744346839919337511376388702555532914279846951129112756134219358434160881010174461961806343516956584689589523246518150182183615437656207082784661322513125895717021828460948301376341950253559731726127318103986647164688596470862641436168462797405593246135693100187772190357357446337794034539576129440349825779785583951280211475708185848966664588564902401226439387315597163843934024979078056893870864091224191038575314005102705414414154760827367965028167484377404671716500812214229319996977089863690156083307993748558940544611928833524262578620627409691498449614011406251051622328045723724497013667704803652079624197439979529130381701417128556187778630574778937733184405394329256057928966397025711201190908570296317804815200871465937074151269942637795533567898695245031113530754067770902120915375613907087435706004307054340373886254113351678961014512479072128303612470534109560469789817998939871392940329370704458895972390328247716282109215020771678762571446178458372381373669562041687210201344018170258424167954193847186618162034581488326880716442719873708905134546917242716559586999996707053312117908542967439836013861742365819656693362125315436475977099228392405143380236728191474848046006640927742087979660051809744890050724970952406677985596309559419306074906725502217783231262834157546225269885725640340741687663267325430555007218201368008466061454528606599863549785756041959099646995880764413716526697246536880881630741657790580646036546695342553077804904128160127179215021046562774881645299337571742427453659702101486371221136886807650498934523972446582075405292069700649868759297079918119579647995530983312864773974303382294578892279643467720581723059828352896513588185188684352524638066473616890216935293536640478770453883457505100672894468164883601932238797322393490179867436946496654961855952647868196192594339387609837078525223411331497650529158184463035917260192492809229968134701900696754972270453401838716422526809113123834137537042876456071320258170752576098942354721417711046088679809648932443053341505049871433786528145289304849509348360302411182766428503241838075696499878805152967676702984492952406127456484461659606193137550262657874572198205756563453308919130858455256399130563058378788862631056809102862284738856211785077404515196279231994127637640953944273592667699677667213618891008017561069288927661658988279470538447627995011928753819020126434486873946242853506473952716993187041473090220907483566655575106761383918668079520910777290858124723707415107871278020069240809705525100150811462318880538023853807744752391759344157385245169242657489098146148469862775370246313631231302274336500828361903094523452963666312291794119514999407175990653092188037466907294274012468921149200463671997000910974384550828463694341463026769652180105717170177872025994773569294183953405343514695500864309775261117192292480173399483082382703497162002075165225760856825964885655459380183218797188978892638550912235578390063407670418934281016463572030331157114144469059801756836434812109717724)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [220051213280179667255106048,1742414542274605278140960888175974121740804,3763492480381300689674971224581,15543085424699097455101402708053138297861251215049542875920534735493782966602165656070,25680461966938727684616,3773396000105323926129932507661,85080734133505068915752721102109678096,37192960029468036307474,3070293205454462146271476521491,1897349296995267508197848592714696230610632735218559586579827589963039837539703320,302267467019820483630144026,302267467019816075650636316,69999967348293446119139930087057502749119537157909056349778608331563975507638603265620894531359513117,2416739461273719753907621894688,696978715322273227600782983254887592303138,208703562655783283247874723706804443688,1897351107571797139847190284158952809386393327537729630793775203663517419647703598,1049896470536797712518548265522,2476164203885642158507327035955,25962752021863695295038099790010932,162184639830051325739460439622682810936,2129510768264001333967905724985,28272141490852386358397538287924529319415813815799591394108594996080712250,2476109802223759500195002423867,308312391481982578569747004,3138925056327649805029766477880289047087209445185550490196,85080734133492973311192002537898941023,13827670812407430321789372811158974516642257504,3723878398533314149815147076193,3070273862641348312204681222754,1125555035717727387621891896995810424908734679542143590,34978161647371867462247,2238410805652363463629657447016,295012731564508993519983210,3179141250915274771736566569579,696981373615767788967370575634328238168684,696981374102476294813105850433238800833135,268409573888093128766495344,696981374102783355927101626065837685742193,308312391481967185406958194,2228558066273847025726294825590,4288335526114975498046181874296,2387020430027524740010880539259,2416745504574418062178744146556,2416730997464582686614689028733,2416730997464582686627573930622,3763492480381300674281539541633,3109856503120181183861853428354,2535592584787124932813792483971,3921925832277013384419533462149,3451263204983724293109670224437192182120445957960537404514220748216967,37783490024808610929289,309522350535433726526888586,15543226264069497273456110172999423559480837736723912738747203438696193421435709856398,3109858921414632362678089489039,365107256982870868519885457,3724005349912121789189585640083,309522645611320897482627735,3451256621960987091123055702794599508434436159105392384687268160248473,231609579934539697454895397408856974410882850380872537582064954928363666840219,295011108088942715088804508,231610794817167653731654814311698330052997779451873858853813618601307554093731,231610794817167650717861313677249097362657588090210125442993558500386225953445,2535609509748491449034037271206,2436553755900015486630301375143,5397357526731373475494443725714463767805500073,295012731672674566862412458,2535592584787124932802786138795,2297893588806168727225953852076,309522645467177112707242669,1897334820996059380287755001387266773038583661323311883353737225025938263089519278,231605383160464263028231854139848069224225375943992841377512289166125867899569,36455018197933184129715,231610794709309763499545089951151985076720880778739332351091636030736413137588,34831632655242214120118,28272492006362369485430105768544818530923819230639646910212285598941485752,35126023839124121131707,5149876400598238099986407676095531736466184503417579566623250226420418,32764840562511371803332,297428959638095568348846791,25962752021863400093072131648690889,20447154954256206821151155791469261,2535592586705766480249178594004,127330048824624169494997919010564668656943276496537238687320039456086992486739286311213782,696979375635865440794415236090394057906904,28272802100055914780631028817909708448064642679098973334254965855978691290,23041728512206245164304390127393500,628608254103506612568437919512816461300472569293975172124856490721,309522645467170511610944226,309522645467163914541177571,158197361104602996403881832455363664617,25962752060549764262578405214034667,276876482834883922386098926,35569087794527936715504,3109856503562993133419739552498,193451598171349688572156665,3783299521305176813237878627066,3549179592655149820,35568511494295473494781,1361287663909043520254777381361671472126719,272040040677724198036314881,290167877673984457310771972,15543241088171349110315763110074438567157444259283270861872086415129471170250391067399,1897368296233308528838182338792094956208610700855047682847491346583509789112703754,25714074064434744971474952225306577451899612429104711260412688,2535609509748473419229479869201,168822178809387606603971444087015480083,15543100271420236247629240504154686805084750491950110507796014959943967879779314473751,33208084954392925543193,67797605706495997293460516603259198235,37192905966481298561821,32209664903508998459491773013236510,2416720116099134423836301368095,2268172147088005049414071229219,2297859734160186512993977932580,15543204022940118804939282729289822902954368632241679972115331968145481670151925308197,309518217906306064357268263,461828554846816746537982761,290175255524937218701302570,290175846667452899757824812,19311171596153290128352630305921839,309518217960349259883518768,2129514395926921905593511451441,2287990063768852693607158782771,309522350427382521721101108,25962752021863400093087530717977397,3892234614885201898028365323063,273244834714925284021345080,23041728512206245164304391738006329,309522645611314290210872122,1043089252487391223176786842818767954183542016304167710557597180694150061616799781882115824443,3763488853161210035830299433789,25151445801896274577670918630054718,28272653800602989897002153269504180161832512642047143746401722550423821119,1897345678823816612934095690174742227919115755039989141148348692580384137420905280,28272909933260364286649850943387260308782716234781044806908931941510060865,74445774203715787254945616538280205122,3783433726238289540885537299268,15543241082743263616477667363931177124043768802941123624330809957092056598130962897734,23909772878988867476295,83086648750881012868731422505558350665,3763492480381408725489834433354,309522350535433719547337548,3723877189608053051911195859790,24339485792427016597706669793254224,85080895838114635599865756829499792210,33059303711606328695636,25962752096817538851017283140066133,691534197289001589638953642132495634570070,577178715886279451109385750502753301633880,270830820106540948193811290,19797493857452180447155474391047006,1842265156787323367406785076064,3109856504005751019983640271713,276871169560019785146932066,2047255705172528101416426092747984448789383,2387036148129485328603557600170,1897368290821651843550038552648970448973200459248600154515042220662136986162600944,231612340808276924179966464338536090139055691319971101421703956232805028895729,14273789172849463347285732741715561103900974074,169495555679842611951694631338444856319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9289900847816387989379335724769372731229021775519186601846625740793430668875111320128739368001214933487523676384791576014569954475110060762243172567404941026421536059796912472423941230418320746876400727512856097912919697396283559175469125942462090479063771929480042660611220984077180474549638179813590006543222160333563217066477944506109623661620305778534283717740306583400011426718384305852509107019745727359420446682334669555647928417138701327182379730822770438407040534904646033136931553874884777769653389110717879211893929937719137981191763427397981560427535766877218247035750321858037204766009181737168214740603644700782471207535036920813098928299459329087744048750734809619879460389669829123115592643576297760372656554918948501910280659598237949601286776974533624877545577344160853886020297522853958032433707228858182377997956526425153700483877269700428847138546047977092735881377656127569969685594589449930104344997956585578325405914775550219878878941826048949619566438610173400990918536078167412767888537077613074011882082637165137891974156279748896985966956338756984585924061845909833579866020969864658829865223234318853851437331089992988803764393431532558018210775904283922739810967030144605587328602280796926590101535974954783852116357749345146301301583915499616404546649461083382135575581984346546511263392953024253852495517505694776390210357215279314679060207492826723184100642015298342176913738779570859393207885508203342671568529696905557132959412631989568153337721886948102514071294119151338503827669750623507407565241861688935999242088691338979041791389579873829665451046845879068913502983119970316120702483677898592618551352629790105137748296830612710564430342495696827166233853189436889446828142042239546234369988095180974944125684081365989548056278548219771277399828689578549706727940086866788907930924313840985771811698967235064849391627555810915257386725566826064617329297167919343766789717986494208342614877440379974215523429998636015199343541141499211380984782674226066394285926599880972729101373848109146960309323730648950084040697257818039842981184159979890796050125437434762498730721794651957126649106174312812521029074431284975376754876425460907662387638956485616993559861048893581783540347602485291685265771593234450081404900836795782576191215654461719402412493922836244734774836095895196916400978482855181437321311715354162074384339691266480992230906250447861486798393167560881311403295284710448784880516142900214140455468500138217258336573635659607518835060926467946454701468174839154547852134631146058926087192281165420405871840012390040854568757873445008233328177168227656464795542189107880999276467359683770065582258563646194909226856163213629523694758869674433073468831617990521019665332280130741218025596719497486068070824885824091049645269343281570165389827428119701349324948868715497085362001739956442104421605843584306277718718468627937087590520633229531263210369434835608690587719382348735101928365185947389010839472660738585196301206462401934406405891870541722132465631136656155482993172756777519735455613457299833277582201140932298411102785005423061615158740576734912779396279116246694823542619638901950217910328209253660094638819596169639909659712111873571018467527760618035461654754313306544107782923685771895093673570562585227478048273118108148854759855016237464739462717509348534762258582321264639073130451352737522899085915681051012726872300137531410341777350457698293026099805242342340302000395914388261678590843222352749774)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696981374102783336583550101968689448754297,309520579431865051323341946,421287737650459801165425888326364609667384954563161539760989576436,229723357652873638582656250,32617194543530491059451,231612120114239074126293208139875087192340029798551725205128410152019646389502,3070233959825051595825124318463,28272141490852386284816798046592030808558145877891396081337746224220904705,3763492480381156539303864474882,305885979526585640750292227,2535609513438380717724418383113,2535609513881012525482542341391,25962742157029450015565003040398609,116986019511631773278714811225905175827,2535592584787124941598610726165,1897349296553420942269916560957474307285393783440037630555856318539230940423429400,3451282953046373595043032712829667229591118283906654208211322860903715,302264220284781517201022244,272040631477986096472169771,15543233657573553328028737071542616874124635315748341410599397470854750001802211401006,3451282950837373252549225320072501472213097184140344018856478155644208,35049241881443712377145271124761905,84415795567531677508404396564602953011,85080490189924980418096507144166087990,13827159004460654736820486876101890863656541496,16950254236503935526301952709224730419492756793,3070166259093691409269766528314,295005647204103770776640827,295010370201167567222086972,74445774203715786664649797383481400640,284125314881608709078588740,550804898609266247932789832295062168526313796029455690,257528356446190115056557387,272040779520321841877622093,3723878398533872664338930376015,28272963866321753029157813009999042680788575955835961677995435609868377425,3070196483124643542324197760339,34978125583382422363476,231610794830611420139033989588422168784227083057638239979928121567333887941973,15543137328506742635534356979467010372977234621188042045674198685332437971057131822432,10142403258357445348350679956888929,83086567423139550093707474817791073634,3179184781248305345582339825046,4169522301286625155102569799063,307088411101201899805121944,1897358344025342620608676897223818583384736751295966937487346762309117207670332825,478752777568851908727479707,307100807313395375960137116,206050948077412309664923419522236620194,760338562056263078286589274851497491912724034723159463,256319134469677043489349032,33060384707474399075754,2535609513438380711118757666219,3763492480380742148762907876780,2060175245436675758910058470829,2268149173217337386396398394798,308312391481989175639514543,3109856503120181183866148920752,34481304688683962324103680413310385,22717170333585490806856248589950386,159524560483020022721916616362358119862,273244834714931881091112375,15416473566350498960768513977294266,1897338438173685787888406712773876954878185717764189623717103570898788661016305083,32616690140372225662397,37192960029470452227519,35422018535405181607361,1897366486981738947886345918629100477748505689049879871606717373434813451886042571,30698553024673011178957,307089591747041759301737935,307089591747032948176330192,26861720371111921393105,3451256622161927906441391049902545972013588552309795047216395165015507,29518339688731844582868,51652612997558112591317,37635645810052944600534,3451189146832566685158300542785991718180568488101356942330733578329561,31436639006588096060892,37783489989615380241885,37340461887071689809374,28272141490852386284816798046190590172395240986266676082461481175656340959,442483380261466868974722528,459410703171512495842434529,276876482798848542256012770,379621155166037737070304739,295004614078322860752018916,291385954105702490733387239,272040041236183747312164328,309522645611327484350406121,309522645521233511772429802,28272909931614056260312502082711725521748783496767693343915343369774996971,308311652477198167364378094,291384329711228145885453809,264782796915679820830973426,454574999820965605759786483,3109852876490368361153159929332,2337507670653596717376547757557,2486073775323033812326495165942,231612340767886374739817431847121519944820032487817366843993424465737085263354,2812711000024906160495431032315,231611125480834533075444109126161923148830528349535177975997155065564941426172,1109328479248702872074074791421,2812711000024906160493820419582,2990941722028486155076035452415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 27866000107952405247793182706084535189370627694073164038371042021149273790412793533836016799418402989118605264046877259099837828944814880256303237187741244097986053105953150496816754824592061960708296543718272661025579288074634188868441952916278285220967245923635260145102488856378667468989274174475769269726357712085390475248585222898996306560894555514884037436089095158746217481513680073468956960392287819679079006420713589352528591588283248316258919456293496326949601423772398202297929245142549165471923705598868918795610435142286798341618175640013128217178439430754831723562814598051557362077549819055879590973129284585984848306004486530591893256306373878627486568806318339831407731413489132340978907345582204416008786724377854244672843908737778060782988373631753925919104492848413048644538438856953581809571974579639128761745123972395057791473236013910129340525918033356110416027485339251285702975103906527970283340974222631077696282343737519438533261962190023899112386450422869636784684651402460363747703381098834564492094787945966473157937476582897850619508527851006387888080477271590612254695568504120414257350310636297136575765896443613975343852521741433010609716136660615591385044325196766700772758743190780615805579456097355845713172003692420560940572021358903526825355423817336867832483974670938014797018412266335528320155968757985633988289829961882056414334127406227391970488355616753365022043248874089183869792700905267792730592682939915627148980990550784938166053808736019801378511536740404072232184062259045115357686719688777533244584420819198177458498554084157009398045050990526704081343213869969837862322014018500507095621319501589792815303113746449792955636623465367528313485366060316049366145480150507308148491813294491638608155906196739740612356045868042860177291163553602572423412965488281256926364921312468507380628111067577915307788597891246184051569476800823024820401536418017693144604623066432037600453210539749964915357676065349907308119166670929709820663895652726114450167363475802882568911615798580667113739319019239790558370328664951239672361914829066198383327545493125394907042848347823098072046757139848570303313340184688364358911757819841416243687878087795709188371439474780267150822509394217806182583330029465512689639686030096751736057164957669387970321956823031900458548210026158100510008750177935527162566609274155029361164176207707946467374062111909980500457950864904670841995812481610296826744129979400014817037916007827109289575975581338258418027505997946452017692983766554486951447102563761510655622006407127212494698793531874808194697842860930022645192827264693688934548388607557559762614354633603220057430499492691384146361633949342708956097881455855636974295023092843329036486983323532798993992942563451573977150653279061254819476102298844942327871828662632336916226124564310565884237058060484527751076053480079455307071732425955961303469113040918699201761918655902841712414258482519203927233135645060855740458360495487402107198662303609645159910399366003699505347944132729790578639087898878900936909985319625946339696940913221656983230351064226047121845484584824844916621745431724171586081484108852994099126896335776030168173010332542163270662641582700844652207353627304)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1267792054142494204109090364930,8600633083084024112648552952438275,10142403270453049909069244167626244,15543137330317319353928417716886531089832193271104540001417847989378614566392825814533,20608176124192823071773857920720390,9087618921352024811390322480586247,85080896432395979681468193672747458056,85080734143368688331677951454622817801,127330231016520916211608356288365844597234183657146715186982662775663997658650883671367178,85080409565416877166995646704291880459,166172810535768285987940306368754327052,1897368296895916639442841637054396310231091518551177036619940172219709088171204109,70456386216586847059251190246918004238,696981371668389068341547059906725385379350,383169562539996314090547665755661853008760671649865239,1137445807864647083870656279453923267145172274601893400,2476152119350389041610709868057,305892915610443749014707738,37339633152170874707485,211586961295173613380836894,276871612173775768615231008,3451289524619456567293330305692119195438493328963551976426150936092197,2228535088418015971499210841641,2535607094701207700931704888876,2535609513881102575485661978159,307102578254860852318477965,307102578254869648411500174,461847149182795861154799257,696982698705854903083654755735878830333674,3070244840157428127491186433771,2228535090779487476296339365615,307092543171918399801237233,28272586346427641005119062463576841706907815230757956249051629919394340683,10385851542738602978499239236575079,19797890041790804217986280237178730,290167877169581299045277548,374785747035486605189783406,10385851610443466391306522017341298,461828554846755158048350068,15543159555158907296437293860784159669598885754622620411326612427669245814153814122359,3080149569840360739476366958456,1822466577016127052733388955513,231608143926406137131899606524993919256225333099291461892057437032507960631164,2525695107773648283055474548605,2525695110135119790055116447614,309522645611314299606605695,309522645611292308568743808,379621450331966117467987841,2387025266911683102404143882114,276871169560024181851692931,295005647258153567937765252,160191284663678515975019082395018633094,25962752096817538851017276697386887,28272963859735917684469796820000230565851118430742915303733291310593777545,220050179631829449866518411,32322569069099636367244,37487819466750415642510,290175255597014609049984911,307094019487905049405661073,23319422911065019686803,307094019776269566512963477,308310915688318925056417687,291385954105731089848115098,1372180684819442497272825114518492808093595,2971186667866800910915966476190,19960089892662723320120210279309217,2069076316738061166547399852491743299542946,28272909951360110948166974588571355712436989556560523731518301729958305702,5709682299035464655925693517395745534259503028,10304424798714567805537474441617333,696982703574168036743981425095202143477687,84415795567505076860205812265299779512,74445774203719413442108641271005519801,2822658041669001642297349119931,2416716485631804297076852039612,1897366487975846495242995842730456336758178876240150006585554052593831377636335549,94229995458,30586745259802338931347782088925123,227305210955813391914639300,23203720390355915493850629102051269,309522645521213707139391484,1393917544798183636883565265292197781413885,3763492480380958365525756190718,3763488853161210035821708484607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 32898501274275321747270248666731653896968491371765904262001247508012368423167306931514957049984197455907308163692835727457751053957352250989971184433601260785329669108034285475706910831426460888323368592999098101547296192198349538383096549020360490433421930958553456840238489285982469643007447490391396246006702049252796143659401170684078387293207072379268163384498787556971609391543054251393117740086869066526889918695920440479046854309441552205105995627217308157300950615007866949841560437458668252546109580816581705154765122326026628943670891200841119675144792272952355019224512625972774532393065781647904063414734765603648879606317932547450374964641697440554191617224329222126390121211727364451438494329328666285614150296218551383321067100202801589481828775055934229940243154393465497659198403679711615816423877671753502124524423595167701344223397207500418067820291927790758481024016873881780916700975391383042126959470466677394794335947736862857903720591947328172027685698326190506974131814930379443759061078996019433922030507304784748991293245440001251766114478443160717335166330565530689305652919786964608631275727903371633294443015859701617043210969491992805186487625152889675090244822702867094906321501933978479999770373544019749387304883566093460732030544241177758766138970170219384478109639474687170423467724140550754463739423219288081753585389822876790942477133654998646897810300839149737443625233773300403345517796356184361285024153694128661521471180894406856492052991699248223531359999962355057651057594368653574757662096548295063078238967003689607764734069033061294287352547053355899315992331095017897083552008310806918945263849839457213534810091910531743678116227224510708858539900959462483285685643118019636046552335655275718777716977506018568557684624253826000726133737661992373189601525123484270199115413218066438954665985627475975331148379961927150951441413335548220564306312836902747441609705666561810474830289207958692644329493945228145339192784582207260625303361094311430285752253016689380244353208304886523586698278874967300480464754603185416661901636264133123710829845223272846786070852901437973426228389153819676566206003224937974546527315432718651650131463030709144972062865185752531877870623975872901389303133840995255054976121400446364968379283843543982075782714684650560794681747233088228250760774794505547158096072000392366931572238782705595324255754833644780995465004246517390479376942185305871311728035027254135899526090753372102457933274129152304882823102021084691052309076972363562241240873090764658521958140581548765735504118627045001204849776561844096390609175107698667735201345746469772225914544923796266933748822749796246204230375811631441043008539287778299452642701830903538486463015461334781394523228295523530877197053487751438874261165880016659361160222705427742400622383934065459715042279328904519597386572439162738237121685468007603416482064153260433727026065628847560609881319634924753354295303984018726809152296652130563898170730865025800994153848666336613512951551104179761004101282076890181541404415427542870046000451689939539858536953980175211357697809937525315193022897647183509577698698756893886374645225420560564110919774167747095828113686002130438481081995392218)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4278471909355921905637561999361,309522350535444721643167746,309520579431803452097077251,2971255575900451019048085757956,276871169560024183193870341,85075865770817532749033080858889461767,253902021709162212166836232,15543226240545695062036335916826693232820500599826833833507276328591902774953629360141,1383067061293505664172038543856636641681424,3723878398533872686337485447189,2535609513881102575481635446806,3109815400085126236027799543831,3109815400085126236027799642136,45749042318667342389274,3451172680336088541403022924102105910496473562322707771605150788165661,10029417133700709977243023576602128221212183899613769703456,191031531319292801675960353,270822702007711306288635938,75533788104105689699129985723661763881770400655179954661433380,3109849250008075445639591141413,28042221911050895466539,3783299521305104727055732285485,3451172680336088541401561244020697805661666835236145267141143477493807,9931337419085293090308087744212315389417076529772523298864,9931337419085293090308091070834526120600586504424687312947,9637098275239042429503288441621666757345788592965435695156,9735177989854459316438219324737075813913877922133022220341,79549710837355356935819176693127168596718632166341318898786358,1176403598051640921570225639850021645100734393076326455,3451172680336088541403022924063992955280847222186353538961812018569272,51426480417491324862910069746750305165270547107813706731266105,3451172680336088541403023459347218581659455407190542646827203514540091,1185383064111401990429627301395865524268698182131556412,340167534141218574611432643058224699250853326697584705136025238316028537282624,3451172680336088541404119585575216758848068548270456491837821626294337,28272006600605050135535429863606325700307555034131471934053301822127546435,56377825827973983313988,249913038346299138246847887142071050309,1897349293681943944847143811328888707482309880988583829710210608703078501670461510,295005647258153567938289735,227304768017763045266858056,15543241077314073681554916513113146139423150127413075855436816928510074360035590185035,1897355631142237411138176107124755033642694646622469122123879506260011947398176846,461842574390338143584493647,30992779768966474542991192768946256,6645666979468827377987795044624263230922009826463044247671,1742366690715794128486685006638692390838392,33059159596418252841082,28272006600605050184602225935404701371242011950196756740406312648849956987,2139420334092826162652007112828,664292329748109851069134687919590429302909,31732093114755835895934,411052931922660649335398527,4040782583748739252703300100226,2109665039205212408040506630275,25962128096456822802567497016451205,3549170796561997958,2535609509748563508813944889480,127329380995127235670297452375793748975431698849156714940147409473130139560659415930413195,2357250631572120734163748757645,302264220284781517737894030,3070215825937757376390993780880,26861594019615182004370,274490611761449387114373338842778411158,231609027349935235113935359701621487301100447465514285500128908332036413464727,26861305789239030292634,421299991877156352002955473100729697305701080528303891133301170331,276870284008211258962714783,31436620943808122167457,302264663042668083249225890,3451189146832566703119790423994262595812241733807853142712516726399143,257528946742000473761554600,3763492480381300654490329718953,3451172680336088541403023459363554794376708937626012455248759376519338,28272653800602990411950586919886071460218551285120898527428993090929467564,2416677798529620899475105620144,2052668318001184734998562443533142901825725,526609670922741661794420836420972829502852281404872579273521537221,766314274333288146000063023036021364761557673529516251,28272788546027644634917522466189994340845262943749804920013356145115570418,421297379523927638454907181195668681897108266512677058946561646847,162180582872692704464125499089056637185,1897311298519239418082734529759961533478819134637847263886905550271371291860574467,231605383120024343027677554902339054379738662679168070050354895556835875397893,144901268014102835470890397018098180358,297430878405763593906790663,17526131376889907790096122354639112,85080733578840224238141605506566136075,3179184781838457049551477842188,1822452069758609631605758140685,231610242556103946169452117755477041306616161933971197829191470682036761436431,646759626861982813039592317854985465534343128625553002884827619604,15543159555160122098159082464565752952898764411370579828975024148258144786355783115037,28272977265654314689396085135295603478924917009395382294766438850153586975,3451268133060015214223330379173583293560212761688208608400061982744865,5709671392055145262606748402170314427034280227,259945322245334287285592356,15543055800921392369614157167847266674636478936315342142193220354269705263600263668006,37486918606071883735336,307089590593983898610049322,3783299521305122723869572931886,139218781199998666204364634943507388860629688000821,23193396553384325646667585181599461123027283324295017430622634707118109452736018686269,287123632921345231827787419304745279807,696981373615767788967370575634326090686787,696982703574217560394166525173456816283976,231604278045190040217047439291954326362637786854017556199488122292768868606288,257528356446190115055903057,81850871814052290831624681433315358944043824062803,265995560126486714467393876,72450228210301701258760147431847207254,127328955902895574921592757119080296990107722211463033449479363862271651849794710097797467,5709682305686148389784761010693343476439621981,28272006602250956525477350477014984761257469785288654667491304213356388702,421285727653666682921012498095852374591965188914894702821289927018,5910015262789388977668317705763580046412148816347312988529,5910015262789388977668317624396251103765808896110203249011,459410260377588336681722229,170160737931887636657163471278062444918,16530282385046878003587,2248733440337309546491374829143192973844871,15543241090885778233642175983753127409514336235246846579877562194795755055641432859016,231610021551924682938051620450098319093797937716469896225294144136536757543306,1079610658699827540772680606093,1715106215930280768305070483389440180625815,10103348121348016414074170301952881628893535914026149355928,15543241082743042747168904810703638431395969328057690572659297233247618979078979101085,1125519959678420549609092000493950363319481901222994334,70000534748371351493858287096499564837989064336100125206624407049636118185148193399904447332313112997,1125473186451626883978036085197965059662990455236403625,18256347675284002096995674394075594,8544983075341562854887875316143932100327723749691922626117420813014047675981078617155845154054620,13871760494859663094425508873061931917880762851,1043088753646044520450834299158452297134088912675887071374967667162053382755172715895467188735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 42824669429442984764430912796539177558618247372204800977671084299935947469159269124698710684770683170918779954089174667468788725909494145168029515532845430221335897504683911629340778724587071500576453638067537436844687955504069150487286347900931507903088368656459265527659494670038057045916864199946782711986886530819136105905014507998670968463135170838160052238392190118103985738985877718361650830419400062578077645121999291736504171980310026361679994551474592436491719380414826534688360187770632629080823093422691207724069127700026105950521826455714354867409821744815101694842138899533428965103841637358244002730105252015639560509485244418613470743885255535608054569561611504140857189730670324537496427868347883981566030025966115962050423271635645965953633867701414099823968367381408953033640290333483574220061413958232402250614102065285843210178576038803582648804659612417383010143627843469475935888841730067865476347218227520788994410094321345514759305168635141890956396975220925061295926036309940020422343817820171115067581984592899409721244497026784603256040524556472321719895633742705582896766866414355612693501874445100776496725258612849309264828440969526003711117479663714791631630320263178304839797314671981461365715848212850720324197761661548433677763413818131503239849919759242183415409948463593764942378758179560588006142177346439622547919940807806975825412277576882785501624507395199362197616343010326573700460323209162396168749001724570763455050905222826517311084015309383058387479143728073015016032624083481924167045955637469684807254818378005777839791866961137496951934800284173115065335431658172679058298369815973521411512786249274652504687987773572132999391191521039094021859884887222663716977698462386862038586929945790754192504525706490377322404935430544056583111542811171356102707547775327476657684620958344621292744321868428103960110836500102396774697345900601802591911820075680959366064401067604440248773786109328746426014526929186811328672233859897110999785026137099899391379503548345297474629375347037964182017613258464720384982523179620596558396402099103455730858510871107445710679749421179838730092337430198994917505263207102808800474433167059687800939448633605798444168141662988787069250084832913699367712400012479962380333240740311252331076685633660714908170890079378895816801931612803672843920522147823241322710896296776582271420868720326227404126453533624607894545329892219601131487507504262673014345261641544354605188700511956481443945038143815278330323885903900110640535320913956170880557505990361581327575420158313940952483390040857757455816567419347190364993095495689045558756645795703876797206076333929554991484820195802795201719719275279085892283866048979843665623021042270604697742224151102216530998815016136361969458728355330106372228431808863827663096608524502279402185094004699391797596228047540115202330255135869527040037676570639474706376440733494380021339284404333147545775739224614621619337446741916868838026478729966813248801608722439365349634618935145138468857117342950630989536483499299703351067084532658587315372506452411131391004931303177040278945636087432023259563421602400368443676685024430480809995932541169206772918601823091677238232572419056519950891281451309616959527506000950301164311159017128942756182668356560222359053493843133983336834772455811190643099397110460868306027571516348205349698086951822257119553556097514861155959916264670655686)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2535609512109836822241314644514,13871760494860150426920839419245234446411768614,309522645521220304209158951,11419206705725883939293083768500161418922304320,168829156453515643348520820358786229060,6277646536434690399780390375458556609625971050182958031686,307094019776135425557373767,3451261551041785929398431008478187612699090988328387932570782501086024,421299991705516851425975920964594830264866451963005109448737727307,27747164064665387049805,34831578539479455081294,272037974534283957713118031,308307963849053923833488208,308310325320560923475387217,461828407164722774384026450,295004613916182279050863443,231609579786253404548683835892595374959442346475578603545966638029366711198548,1897355631142250881236071882411170320964862179295361056481938040273771894903055189,10385802025136883935279261779665750,83086567492464192441262722798060348247,85080733846238899648816541357413540696,8276074915343750101992632363328345,8276074915343749669611879468180314,10385831735697826784416854743262043,35049241881443711800614141754647388,85080895838114635157125884663571358557,84416120086063570990229074940846416734,1372160081785507831076795105509058462753631,85080734083956028926662957475138904928,696982702518977619131554384447720158929761,15543137328506742635534356979467010372611859211866614754087449262073049576155531617122,658865096222756314784053004264524372419428,2831225165208047562644570341343163735424298890554426919693150840453012637638108005,231612119682794360411408726652862107642037668045848889500919255978491476091751,3451189146832566706112945821849442834617709179025552810299600204112745,159517501897453100848670794607902892907,4090226434055945436083524838253,1897349296553367002630125837312345161797419875796275846004107736054669806555538287,10142353727457689917378763070284657,84416120086069615619327148086719849331,309522645611285702908027764,297428516934256595875505013,295005499630151183516181367,309519988901836724865344378,25962752096817538833002877651035003,766314274467125292941942184504218188507934231911900030,46773717464514481059191273753346394406285044622240,2268149173217337386396398953414,28272977265654314689390098824589096100571954716320576399517928152336606184,231612230420775294527311003538677213872197798533263265836840453898848225371132,5811740953613280903637529893516132053444413485710591992831]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5904501866377007564112556835316358256711936394961175930923204192274780998374101865301896327789642744504684584381214951089185236483073771874813667611009163247957376588864263316550586739867874598744080187476850145022577821377060818585583890245414666049458857373622990086057083884139826108698910120628727761971597460167647264861542993495712477891606278447356206083314073400768114620463130822138479740813912833280650509157557604884827325643397841583923084747809269732301477727514200342761471079057766521698719828479201028744272482105345101203271467039151569431720660091887653996949600677341836867112028249946444815581028895670175923658538847379911334283048215997862064396771547173437082467458310463241197560401555590784794989844737641135634994361461399515546276799175171700431804769929104075504359369679207991253276868651522981082470179479675468201444443016237837775927429485038652210166779224578134893937411360453230612882317810473853630237998513424484258436852762400589397559540236871327821578079552118837450436209448146537951847073054130399796638356406750366151887373017789561040390081224480131595550975159765827301479924866138209722528752511901707464471454098317508433294716939821359629753488417031405420508947595361083086071901196009386966272923434433334665855560595788301153833143697138371301062169207912939569703854438370548383951289373068248862770674615409586346594441550542694174778343665361732962395956888270890690106345151836437639886362721970429920173254955155623466848238964709366786863649043247530913022126020966490133762316495156205498651370025127835665489897118984164767587009654854351384734972054592940229182716794626426923591402198735694608465598992491522472236027643741669031199754935942142576908435846382291939288528372879371001748823933807014830158605957153151482141889143270190381931984916963250378763888876194058854022257333606192320219683328482149513419819084710839038489047306869624067965931162696371519674589357947730590948053109722948107790739450418861857862226694394824429625108343379168740707778901127214867339731888960500687852907502001743248405970143569987267900730157068887555081548793935064201360538082686077949478481974569104122630518858734470734352494007906794614523558463876384039394273365510749209010562335655249066735106001102507592958866176673921220087989319897900192365431670642870444177594907054058018779166558165949694481616700573873062676495714142871439219964314443748971725104122734526941216298158771003550655929759824454821227750967805083453220029336010269943628835261895182643765519899692654466011674457084382789449399309913847542905927294415142718790315604142267663367256877318124190351353790183172216617584520523293412563132590761991654474826892909996838548448559681718961125101576228088842291035018828884339241113089243898926810875515256764937927125440655618529910476871451738171995340167621040163941761072514719308831214601792764011610972684913425608123887560858725271064122692172107566129166015393297441313278808674680456296)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1043076817342224801089749304337320928091095224601907124796738144887565804114472753439471215631,2047287607698993388079977440638156289025041,127330230949831909706144490048423878042969230912270244184558893492180342990558491447305278,276870726730069027991954581,421287737650459801896176723326033483636156960507326586787361367193,309522645611318701143827611,2476177510334555939558418130076,2060145019782139935793348879517,1897311299181807067374226918827666110331402993757661343363039021770319059605169310,19797979183146072394007623774643359,51426480417491324862893717580944055475551902128255128121320627,85080734004733911041550745019358291126,309522350427358332196889784,3109852884902137712962876286137,33426054830600637518580085489706170,2535609513438380752912012747963,3451263201769431365804574151594692202851308140016795663786898547975357,308310325320560923475485886,2971270090094052291683153224896,2159197151871067814095174739139,2535573241235889101223127459012,336095397918854265183118534,295005647204103772118820039,295005056854223827994551497,2971186666981141018193452115146,70455412472758985807693058785398695115,2297893584083135722607916262605,33797804220431612355790,15543048380276798512545789515262781990239261827457100619624422702104292250059107378384,379621155166037741365798100,264781025523790604961162454,252573928226992393530623672071119348955,210374344090879685070071004,273244834823031467629716704,1372180684819442497272825006425504413000929,1043082287715544468291489513473139332780326359874882733010797121564965658223315562058537149679,1897355628491373629319320656467193689183770992250517395689834079043632555747091697,2129514395926921918788456293618,229723357652880235920860406,257528356446190116398081271,15543018744738959377371943295765228129938283552678295636600771369773148198828073985279,28272734687024407491388197968197881013555346280509163785558087307841414400,167502525002367305317672434099403531523,305894243776030252389770501,28272963785681985523934592104964321360582149842077383599550681323618084102,211377918174158285453527959786751876396558502027459961974788201266786536423045832022107399,28272141490852386431957323153361004642704359583960668742426586367732393231,8544987156376283667215826396286575239282284788787578851342729262397640606151036109425807874499861,170161873994424329635343754962667840791,1043089251576683655980895831926119178264503517018775949927007332078881667574801240306924561688,2812779912781481237435019470105,70000367886608870643510481160164354058075397581100352519439542527783964743703366452727107014546597148,127330230949819241301790271962210045916336158849413080119426901162643140710636444913149213,2561494450163569367174283991317257141059123297992482463412265954485542,3109852876342722333381017642280,1043089251940934073271342676837351250991814667574085087826995728868759716221278334025791874347,28272141490852386284816798046190606504619057248434135679174395147703559468,28041933645486076699950,308310177638429583765120304,37783526007417282209074,2535573241531181121590555878707,2139382856949876410758161671480,25962752021863400147132927417263428,28272788546027644634899559880182558073784284611417844891943206020979795276,51024868676701626767699815225421004579002456982618808221869390,307093872112330767941444944,14273859983483984968069845238240573486512645461,231612340848771146835542904132606224271937873998540610701454270170363052598617,991017905695237828984116272470209678714203,291384920277302867188098398,231612340498272094107774129688619593204901914429143639530309510459027090220383,3451172680938837466488568607491372707670232437540076987359255602308455,15543233657570460860328733190520004353831995750507184334254452084513670284915793208692,365334154385286648304095013033708475901851125973458740893111068025,15543218835278412786689187201268760859504700768808143022457564291758720904335492818343,1897365580478321881602868747530941196146348212250562482369712412296712110000219646,30911660003840771846021534527825407]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 143469906109246152550560086541792529061757590418921998438680173619907883556914309634914464773929341252525838941602376595207805305096204198465847000232875819427254353703851503849780137065685976007202088475424981773957362541365842056839817274562316070069628382678691960704409436441026949865099556948010647677287919545060555731620228738710936923941285408887800359390473742412642462952632456526031001406365415023757613778300433362065450069636259640764152366131680889961040525290858716607590766397654736676232774644380186992957675372949599566131190776122025467622030620786864153119850150661462803723669613104828480348928384655689071955363176508075708062349485428424469079361285272632299401125330406836533883884472773448853307996283350470753918080136018907423733813549795277238448559863828341872233489488817864665848799295246015354501455815149233407557463938714659262761447896657457967865146769397160871738675994151044801733965297757832982252343128210372466448625976873164375924455203347049819190313837702585617294762876239603042254958952909613121710830584918247623532128320540160750421385249574780110250821288375054483417055223757899276324994597627088110079819130777693643310690909035786640812392805190554666779683079317020623643890860820031667953759723631125302142969852111930307174285592724612746194539221217330397602547754960321944222700959168128072522626272126381484819094604382281227161151501350967304094541065342916511643772874947805141639200473615754861847626407773005250205843674718951155391471023743568391013766929669137688899745126687099188683184476946259014781714550448264522896463625934567248559669262776747135985613322607953867976662132676803113458447910433947297643385377032062115418122152645349086542594637993692577036505015964774711181315830348289450881470644326354005457577671697456050562375194158887404878748059083553341639819751064431102182136141655126323551115545721434155444672598747873990671418825484474090437613104318371776505949537342496200749446532013964772661301621148355254104198992049653938821330701266952940305358259706491627502516317485271879942459487130893878889286536645322146939856001436191311407407733166399193351764751907530562183459295958630104077102020671677623578172981583428517889087786510351253969422965328848614600338140283537180602231697812059527150206105684183818562662386838885902189822974022010288141759210100057385319030029654356018232191785066546487825017184348051906415011331554132392858610012780792331375701062833779039809960364845685696245321788511950004895616152633231192216339885360945344487140599640049320971924223613132481091364190940079839826001531643342028396259985524958752101192778066355091088530729410948726300910763704040904133464252544046183089255346719416419766990529078183490884696931407767411962401207553202200496308433581572272376337910056031007072736565201692568009371791381505642816557340809232181183694279666735183859968675079459619689622149287951794611607452360113388968700418310500138647119906970161387723603275564099696825212677798470629563196682492181398157400257586790354799580829869430725383305083546065846187945706220790062945288638261893280824753137700479131825327891114065956546769148986112)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5709671416650001182430174320750046927195121156,261154690966963866065610341,3451172687165746913908582389083456628514822557800400939474965916198503,3451172687165746913908582389083456627460107545431571961075868692817691,2228553225847589487036609439516,28272950305707647538738327882273080191568326434284380135378092642641291072,383170292175554483747653374970550822780598038802736980,75530551249010418939026973005857663329172721016840963967625054,212697088056339299059572124836590790495,2248712170255477894402193226260854725125985,1897368297227200452569654392025586325147003772927015519379192182548182327184238434,475958474616936221596991174505810483145809456291129238,302263925118853128750180247,14185971643384087641790067663289870954842124842637067388559964055069920452327820087647922691450787,231612341010557154911241279558665917482622374756149611046323614372931155437476,28272990846005435081011389850266933097180634134704553827933172153579382693,290175255597014609049986989,290168910637725959495100347,1897368296122260437751859491558136676473266244910149769122427876364539646345914328,2143526408929644551391941823808252248939592647806381515416499120383971,1897368297558268533460354850586253133706948441279830596779873328347007219642836974,315254382373641534624206202553950234724614365821291245508385399404902739814830724396685024952269791096674641274218495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 97781292940856762907967206176834060598504154770845104074885404966401024651013498295585842311201556977583617808537649012233344515864936354953000111946998594778525996373058720922114044298666170058243488717849959600337311248351762767037350037443990129560225954252849269496292463336837967831663795902815546041469512451383778536029721513537668743467505941793177835642706589135182536645104694182374909195652801379825735173490472738764501936720633584093523138070325812338348852572041938812325506625186364779727982384856135387909576599003057240697700186498549005732830060946271572618732727159601602442240873239539135152186265562173456562815134734290840035805091812305239039389832088943436316144155629721899971741516907358910813048104598341154424925920235260171392997901866919226724503860104051551038657947286664597675893171475785380457735895480229962413917297681005213538220551224940351540070355862315949883955537523058189061697047389877031509701099090548762200391802850120057859649859091444720971705274910827877056710649827460185981877359168146443040591386105691959540588506633098720266267099095949482175525377339754068025694476391177652491899274149843620504986588953176453435918887788884047958996459512647471854248034818611759561111407137215921197432759012875553331399738751714040818671410620038467687018430618658850322289774321196604724383059993721219559027326292177558706970106474074342846570873935393002570930768955527314926217627534952815180687207438778271295222250149000642063897470875511845893148795616334691835250361077580371050533558227189713378958309745044502397832128002349068892518720112167083724034848011728307040867860377418756899154115827435144975793436478660777470663010402303876960997887483399960093286602197145249346587650503945082828961731127777519637695621007004092936555484444553221772041056270933407650547870263064799663530086915393864783758677961988967557350600787055879783099199937205060664435241673877273079126280383617412585155570873516526590427578290966490773648675225866500679585542094701898955655532720987215530599626018414268211021175748796151608849848928805971080377287352070881829849817847799038231077787808057986975691728515010734619213214286181543198280603628040852143291400702621755354642603932010842512985853212742368074485435262386411997075116866915395690519603900913006505775673286906920324020893777567131653791525742709488850273916754045762958381026554339230110517901745212776224454070788126665228873555839891662897243542558685234588162211761683984631090603364372277885530632435011538082941519201241230482710917969906263214924976267225203786763244865929030627424759200353867837699781126220599520947468558119427932957707521236940892758577761149797849735600377811431426904388277290267439248566898686175513257133929180182983417153084571299732558425091984657255120057352855850749570754787398546829594380089798236803908265669655003791788493852402039298433931638634373)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [76734430544409789924253441754222616849304919068897402350708767,628645820816498926459479030371256463540010294772997507065041397797,2505862679259589916954194651192,2505880809309907299473466861629,28272788546027644634899559880182558073784284611417844891943206020979796049,231605383160464263028231845159285749267344300400951498650941687344283379476608,15543226269498134354123917351723394296020080671324533643284527731029020072635284007068,7092333951843760006748444892360788031455373592,1897366486981738901810209616524157387583760988974491426504935744509035332622002491,28272990745627648264698019882795710721014336890001013946236814298056665495,137391324203275496127224651500717053111409110165913,75532292343554625877469615530041163118567343310828199858678173,1043073831945574931743013335486895462948071924506421001748344098410316590357970814033082624492,1043088751642696869023073784586477836469766334111772139740352237343880931266919643537325599220,127330109533027046579153875894315853272093495088529677530173335286465897737879082708675071]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 444376052126299937654387551236600858704511448785617780770643536856764888158718151845060347043172428051861205324028644217052280510930263677656622824324841312177941275319477919817088821456950888836115945289488550712663542167074896275183684783161998219589866607646316653113023127496626048868440956081813995370101650606212692169768376623166409614745457954555795469370323051954073716927575816225619133574598447063711676145418863438244831745987753174604303262294365701089446034053840440781903072717557934018681450902040579691031946190912363588945197099930067391524794871904534164827541159113160303681731356667991785655058262200192399971204755373439242010853040733310737323255100227376467339451730509322702672756921189600336820694910390779367665326242596820109536615805310175304702237842641147947185554199522230914016745278710094583049946081044435057078584592288842003439670286398799832323990815241463089510751276573473402782340771583185518084129770391258432193062809164055675259968621643586111134401204845323940914505629274350310681863374294643451023988874504104131266419155780621952535140453017721430495509011420025774271781557085938817971380842087964646863286520266094923098729535155952204225435706307662579818023781040274500364587950211509810462199521895523168823405592083828738311836728909652308538741719348559745712824331028257335266467932853027582738278867639366411931606237671123352368444893087410101142225932664957106048222192311220984633484095359860711177113381884576035324973244187051934110784668213454363030737403994440879178734438480792848972183961930295154183559245325478784457889402305646640626425746812483353858071648810396606833003564929336801400651799497677695170675682901123516646750029566950322840375054843291561906413670127681063417791802610942415713072546638475888720671026515111962908424393393843814782743522167831288040503445862135780247705645748115787914320314771600671249749134572768360415457890895805583594494402239877928401447194048596234460328322728019803011107190291904084310519023514406366752514949021400653818392251375068914878166157595409944872907660434686730766341164436881547991910623979770135604266278191728032873888990014044077880013560904214578986178542831973897583161337552815814717627436149166240188281049829449674036196975706921059176622000134444482585983962594212042638516475234740393742153164937246963773730214696420199567784316862840066978702836855932161331644554231117651286489928831724346305610954124919856477866581321408133572473396791231400605954864568547608817601207926102751875535133418420784057747697526235816158300470560319144671055960433859335095187892148847145457218189617175123159669511835045016682472853177679898879640303624048994744629005212834545968897791517217980134133382040132623316986844738305228458394380129012575514922236)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [76738991254134389039796247067680256345210323833075318873893406,10127206492516678355345433716326323414672706189822327007843,3451189146832566685157204416557977589931358563321886577355629179873992,23041778053987071111786897221495499,2786652439684862563216856162893120524725414589691152025452153046230038795232946893,150907136388371561561617567656981333697367911443155,3119755188173925650712102644436,302259497341767516307958485,28272990846012063823052580920484413427008747042076901447654421998257220314,421299990798273506749584901148269102779821045009311860975607917279,25475944480814817207829395441789671,231610021646312474069010888696250636883734103411952234274193872235541782506216,127330230897950721348000623221170133815914721225975971964858890310519859709633152760589037,231605383093062749650667980989847196262718888042280840607738094980873549949679,15543055800924484756427732198819227535354328842476334562499420239789176836606428883697,114733454310287781233566183637665365503833002552051,18499736590530773621099648954542837,23319422840687685446391,45677323300862303829518271360778134339103409089287,379619974628471217819822856,388082455365773622042766089,270825064560115206143388429,19472975300166533287449279930706704,2535592584787088871020418607889,3723878399419406447471489755922,37634745028551598254868,220049883060782391560121110,8844051708884802474111599167515419,5709671415984737790900041144030294450558184223,15543241090885226026570772192765027841957545173441293734979766852272667963760363613054,15543241082743263468247331054116140557879136787793185357382281487933466683492839369642,573444380658670338131761430850122048720170715090363322505071805313865372110341483004565923209557681548287]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3674433545137716111866382313244652008150359285438626429889075440729824086423720026878761006793636880142601782032403874754018648859995044058915573999752214207650284221735853434251404300158574742961040652113288239677328281176211782471853682949278389402070964183925708832044130610331223824167687530671701211240355519048102432771603466233272875521871079166012952987595701912871393822991433490969580999775145712250897705063529067427079058827744442033439842709720716729828833504869264935091838322215727272493890310648744524114832451651115022482653258686286308570207503599209067779492669514360053288083146871981391161638165768689567747838438626833177862954463395580823628599516160674459446516928121325374647566051464062406030184137936407252219650472507985669343659060827509789184413505265835508572586408111625286265397558003181053433652106590797851389910131202148029687817910019947411482736430307437031160699649683520790919460720970301093907153771370844866533809750109776709460530408185128684166054978872495206768671419885304937354446507473700762042223196712256886974867914517569818791298052043618604663092931349414002861251270752603160646240082541630821718472101022621066094184805281818045550378089055524204214763193032112280766463218887202003906774709875064586039829807113506686482289540744503566932673427954539334789361704722145318465527763619667846995731048921319749362734320449476321162675687343534197876109611750713171515475571361471049474181376246580936875844862046182119417304710447061098823717802620948867926150221936163563718729197935039176741634248729605357919037118017020556312447143099740091492928540810326896535846257513708941517606718729595966527002437749582482863203417580645998869109759675178335370930157932920688724620931059100794305251977574667327250313863297072130365774824261510100050245928758129556485535253454868100408717125535022638060263941744929998793566952743632067388069689608006869935102576433952213954161956770555398746098743848684403798718993496703829550306485653185665589399290829711195034011405416272842954946318476599466430941514669225411197372035289155923149271376990812416117909146220018184744928909933121835115398382513539478112015670557430350352543159928397316770884224865479449941664275083521833769228513350985434384334674179696640151009019972682153287611596680637876994532449010548436676132813270871026639648298073390775311969042300058553246147965343486166122675031351914203395274048700060475455038013195087593596107245929112594330162650019605438543183300344144022739934863511957488959875706269850092751772249596804806308512182636767251380476437771087969839051685422515309868597083197244046933411831713476304323785187815970709533241002468293494975283382542994964677561120084753396983220621818651407200576701752915105612375665218382216132913430045944583829213391498432028995483434347575585995948240268456919439440243006921100286558367127770757314086167422580)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421285727580088933276825432433055844476050018789562458726999010534,383169562539985425053913739992918777233044778777980239,85080896392741995902466571761204637016,166172729059506660381316098211758026079,46408252830416905764208795625849718115499338050929,1897352011203508012960726560150435969157054011241993618827846288524663404029193588,3451172680938837466488568607393362745609351650638148213963498541231500,421287737650459801530801297639150783337781148401971830072324042145,51426480519260799705865325088941489418371365214836284300635564,10705577350384311283462425983978804537352400304,28272963864667208685189929958798518068052865066430784325361668212525018567,15543226260449668958529383476746789664812772554217711610779744170074672048143862771187,8544979003256899717206273008734141418037068875137758081708367432121514112690408142256552478158335]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16724833279829681651839666177537387672694251851157624532493855199539498988511616550303711551750311343957668084817218653896966061708287762747664001871806569279961172558845673988777204932807689457589391648591795509600019212016880139848893823542795010009742414655831120350960885870860847830998730067644195835812025809985731607385214639982288746021338013653417135627862427180598521682902143893212236968822867850912809079961591725320012991040253682098210233105941932385323949177707415118207666515802124802874200429185202781730175811121115919835013986693351828676611337309091775894352011185689368566665160213820928561916539267300813100107055710663743298705409644434870766613847749909725374586093906899222026928631741173538248137577261809913797393348384879156120925657942159687014773287964746624398563180430412664031846183718671164753076690120648637522670124811863465785242709240440274950245900068892686149652462175286127013378498922015658924313910452329567340916559207529664870606084444807809968809434814742062382261354867266926861299164523452089343896194836554198276514758368841530395966708924463709686063334482488020341926224726431908470118254124821639432660392889985000734397082617568873389408035913529279925483211151674137881472431956026222685364804824092934178548606702471447195416873142730710309310971025402207801060316642949946849175115582492880709143820269333764115725639955050243250459130411414303919889389593872761487878422421858686310625712880320667588075293718157954865514110367207662706423817236592885839209327294677770110317521468198169074052880549278508795562889988811801097648984195000106941176483486583171552968127241111631303919635795442448002867973295209777380122532706761911296298135372718000170560131912011326167663981847776706666142779855222618351495710226439385408329373333447811967635232429401711366840938020749616324580639613845418203924766926076901160193351334226207373487996349380438948773862515367647765133219959729412923678522028788534523684879511072961113048982087829185725032727104216716697053330638248237209364048861007418216340500651895053358268740830021493225248191475246184127871541020592080605880697587522627265639750844273583679974174856009222307574686662017629135788371350610561428628188573693446290740213354384005338396854035295807849857261404315395672979596872153219509178315498440826057481470299073726998949814872150980187638728777428765481920064833500196490543563265294550932779279549387969363427085834651278434566659981379847476837257295248440640477037442407082126934910782682272346109679194272714041336022165674783171430847671121964714405386357264729945685430418157773674102783250370146873246804231887929595863513205524726555932016066325402190213156691679023068012155590532953305996331420801392106834751420863696846829791438725055953548206138570481675944561319208787724760331106111899721057204549190456)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3451289534261133872703848871901860511124138425743376527460849809272476,104176360754942343703295569184559315308068370797753952187526115399354068335215957055456345655962545914,618761141455517437512019382704324787850729721124500443817732484894,3451268133060137816861947255975597957042650772707250108026176161099586,3451282952242904587879680252025130281722118494799913993141396414836571,127329319960614927774638688546344550236221823966353566709673135317597251288010102594482031,231610683769066692974804392092455846883320577476649765709370674420906405572517,159656302017438515127736720897287497849012644569159480162158625408382861652259657221058490,766335471102728525365423452971690374139088486626406336,15543129878005304078814309797756545127171878876043624502980490920441538723342866886633,429100597406970412277209675779179697617255110525524310555939054573952324203269321801353584585738712447449486423056528371994058108568800310760432238590570495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 565534637145810778816468068281027445764319918062208749132779068810368241988949756605834567335826974278848049838683532436225273266831627292266210094412620532815031561322703680156164158857125310832535907209206672042903152392871651309592999306273381032685125892011993438348933087970212254825633007546737171415064115713182305877141192711672853676474082253114508054703464247963853080020974354390514647572169717296233855556606939391142058050638190771866004907108042432742437354614318468428360158620373122145375271012127572407695144499312596802377037259807816462619839627885978892072845676751101320405735105779401599420762336901014916724872153186581193994860984322713620876551956928205894978339996211152213969264620276766665322969198929273786754820560142357128824550852144010923559931606393336461553725083838560219061644565777813377107722429520158283445479607451230013395244195221570783586157480827306507115850089541280810796566519260192059505811641574436487262226310417070418604487447137780809378841032057831963357323532360223676528792197539911063496085391311234622748485581647251155174461481642796985570609031912362596080519700809245621876063224465597099691645086125351199251280845124327012838137911211608229343846675818477731669218828379618850753532658236449168848704114184261536433302930463057927091366278586202616121371647861370802246116978009909163757345310671690988449096430512419192386838880075641101690051207632207283372635456178755921483767989607347300746040015897052135174781848236543360353160432959573962789180738494520128920551722287382727702827214429687389976384032994594636346186293357131060180146957727919462280273248013069025581796238836422246714931469880009950897343750874373545959922435503033918054323293931467381449129129455153460484507055695376729645640883756694268217307886070926910410529836414867835290707297860882071369040141772056845222114824723692741889861132675971563708541898337250517048082145126861424090940436597337472849021898209440480180689050088906510083330621823793863155740375636025989608994629754066194052900008741603572918086337437863402917283558691422954025724530541252481824088439369747846189473883698555538341866238591392437560183272068189997662748687072116013028391241662697210294384438910862945349871627019248426270284200956492163598127699151267744945708696267346941051365587958412743768018878225384720574495016225962982198811848863124959231592506584826370303674325185997693380949461142730448182850778440985466357667263979700418937292773623706340822572678015857430770277396411757788069132541258585828137898280849788352828683436960502599230317605591296697855465367545121498027267442750004625804728889988457737516873522570979085677426850814121381984990108651411688657681175571113323235679723310050536775443739843618410858280914909008672389)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421297379523942604597405670895456950098887865780150619177743200557,46773449806549502104435078530350984275945426694457,51426480426472983755000957955756515554305952383005551255007593,421287737650459800434229054755612498770917793374253732586014552427,51426725787409643607677622251354811898690361984947723788595613,421287737650459800434229054755612498770917793374253732586014552479,212686865177167964631703080961911337376,421287737650459800434229054737002982222186809499306598100255027617,85080409060284147959775593087632191926,51426725787409643607677622251354811915616208957346453147005439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 60421512920627781205541724666038569226408010271335834164434874557098102909115513913451779516962964146330795876865025096534643492311872309685785474245213196123310827992021678760789654776267167980205952990087827860961112870061890722177864775857177490492141809424470541696769785778256866398770713865627158330901874356436908078200522973037702039702644919628304155218416399812172413871195357397399743837598003157831018360189505690725372162846757079368074738821381246953586665924126965214720276942670956685850499063627435929842583475542672562016967274357552810510953725611424937709898057638819991903562119149144835796223369036248156554067341614475703178496021162190021259348895105885412181294683837593541702684047392564218003120730333378395680652113670630477450780632425732530461612833343208889634802079727272572835581487498692665320148456749459183178183528881273023948043069584264519603379978595937315311707001222174490940344665406148200110605761990749042415321786010762518242876742871929790133958650744453505761111069066170857863392314849329391546973383553421055652082418947914518092006553915385007746391234383082613159297669681426314278615414349703116968598918178548858097219221145825392425176477126081268017996933348636617884588848648681787820561652806475961405427508206289329509412830868207189970874150843299051073224177310981480434895172040677563368794152360115745313189768128059526160878058795204949149051858657818602824863250233109807818914652577312799695153623474872200513569881864510946676210196191534440853119261987176652620921386396935726360436558546263496336596816714439825582850065458135996577403568798627505820651632898046577646332894948463672736957678093580360224959704184115115457407618966994636523455226329737440731121115369573281727949154146063261372804464307129793564386725151256653300454442139658191330937775155059645044087931632322586608091345536142981413084376287101146496638758049164030731670597841348012169852806058087055088204084550011042868717713074594883898337227513450481975462874142096843823866066804123307461305827751578285045776783464092687776799999418739904466905087375064824270566046772242953720036078760474436302811578086690690818032583923470744992571318365465968641592311403845436421807921854007058711761188112330061401646433991070300081295365119220520759357792781811685359805323827196009289691753739404127090815923789832168398983293635178290776804399418413695521956707733752695818885826952233792325080230381360219666889540579561382367089124569983069315519670997869822280723833534712999671138613219628194596485134443993123478828158908389173427567162207649141215089257250515022768693293871720474420224250665473094558677605620896146989260308086112435784605625194068173442249155363434727523052653242925955184387238264581296887377376803496531145540489945524501883568253840771975890340784)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3451250032509884680954674243634263063111619837454939749303390026248704,421287737650459800434496663679385349699885238118578378438326792705,304677644146914148392284674,30107896884559181427203,3451269778564572535430103284945077145399072132236506099487954122486276,28272802026000978210243408303102516129338551823754785525425579920305598981,28272802100053303506309107958533475998740665207128830941987691037847368198,28272802100059329523975079172066758356586944566888289203214376510979748359,290175845820747581702451725,28272640266320975306398651797785421694464802924587766693045872776977494545,1897352011203508012960726560150434872450990299030861943805122683400675351610700308,270825063190952745406738965,20609196320989981655677770099339808,25962752094399687247816815367074360,3451291170123817711105727716434080534649428446582000445711913734550084,231605383093062748445071997225518559663044325214592429300085012030479269802567,1897311298298370035262029801271448040625767510069929889578259301691862648036143688,103902954157649088778966144195583206033788456071107013057605643691649506569711610853524706200019382857,43291204276217248641475944875109013181663812330768958536690261605332464202,43843343983960493744470725344091175217859901048542589461103263543236407883,43401632217765897662074900968905445588903354632496260108710272462404629071,358260048219437831977957533698414533104609291149568662749112156103260328866384,5338490727833477139144503082311371301957856683763585826419271523021394,187009079664235437697752591851939351453376301103116819401927321536173680783567058914685524,1897311298298370035262029801271448040625767510069929889578261367835307289091158613,421287737650459800434095081483098619074071445380962011044014633558,12750704599033541471000905797931963625697465884178447481909397307455614745350370818843210922504792,15542774155660247328866548533848320070222321726723375053986854806289864878688442430042,15542774155660247328866548132015702351364762899491643588657047215706331234577729630812,1897311298298370035262029801271448041027289833941019594371302566704162406728118877,1279385919543940430922701967083386957773984525878089686073666142530388886612280646981426950754,231605383093062748445072003213291169259254185778075872567504415600325580862052,1897311298298370035262029874849197685035846042120057390333104779508044281295057510,15542774155660247328871490872744271876832544117235334886627874496095137902460603904615,30830530399284500837718460707811944,3451291170123817711105727716287077887200977395746231869553418846351977,23041896886558697577210145881338474,703364615022898152623367240154655827280620555667543834536262881371246439587465193891726450278501880607342,1897311298298370035262029874849197685035846062723496973191373695315551273702306437,19489294636437643112696114282698273229941679450304498069540341757308552578436726436503,3109834742898240070094595469977,10385792149422749001145461331374750,1897311298298370035262029801271448040938086851817993664187983504568709455169893024,3451189146832566685156106907509543887454793280560840650337588488221363,2816295215634622935449691427408515437551189070727843089052629354451006820994429634,1154358761163160651251763559513928701489860,156672362243238452526274274714380604880863200066783568187397569972025515285977561924809426,25962752021863400093065534578930387,2535592586705766480248910164692,208709404069020828218577145408667955926,40530505737501023126502042530198203000683693300073379301762662385304122071,33059411797997385593560,1897347484430576573376172776377552969024022342195951699517776748752286840175637210,270826244899466171747709660,30992789678531565426005931521192669,18421281297408637885939644489377604210030031582,85080734083975371739830841334800855775,302267762221753456221336300,421287737650459800434229054737002982222186809794508572863415366381,25962742186043669632272903409808110,2258268626773776076794390754031,3109856504005696967994166817520,15543115097326590322391029577994117747035291435098466177524386820901771010707903394546,127329381009956762294506753459065065714015180144509997425270114733682993107710376634397427,6277646547761328089094887991854032758010947924602810970868,691534862308865551617132895362930908639989,6277646536069225765682813701371259428032878865737703142134,766314274422512910849952844403253317631266962765951735,28272141490852386284798827786318183551950099309416713719872269005183955704,696981374021574437365432512788460351763193,2387036148129485328607315800854,85080409377202842645930999019253576473,46773717306586240529583034647882011863333064160026,2525666087502454565110855283640,10385831735697826784416850179437500,3451189146832566685158300542747868794647459208405735290746166882251712,3783299521305122719464814523330,3451189146832566685159396668975866971836111972030272503010908831658947,3451251682433963015518168512141600642778953291211548545214304817689542,270826244305052593585828807,298638475717465376837383116,2525689066096335495486969787342,6057143811623087472835917292269267275507864081583008592858,5709649634589292435353529132243202086909293538,127330230853452178555411158051250093023225620071229112508132602122414764946540161047245823]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13026780561760286813219746951863188433343384977030544055374344842147173894962545284906830187830660077885831618309986093734411707682877159031559444379654140906531200607698489194062775325294194893841483782246718557096830961665021699230634077026308101309623635796302713705426136891606413139643917727152818490142238511339814398347905620798029511857465573352315621744479256229958162799861184058729300056945684285395475420646989711089925327684936621232630850828944547104192684305389607836174997705718909673097023336991401114207270908301223312888216403267597314087546391404230252359405685626086183005515312889910016999061577186386931880738668842625060303791339728522824850041352760849883413836318665198788427470312798980340020935021556423820816359774488416715625676413165735866269581960447218807957617558147312070802445165535169355915046592664712609567152727566559467580059206218925093748241463122887827511863155971236662330262999195641390040105560919965718485977997692523545361635717489076659251061591609320983053013240783587580618464116782816019184082508828425055060815072856752656484489648556645343745414757794802575535281175167335502313411414924438201233208607557754622040442462099604524218033519460361201304037027836463693276838792961069825432649379790237866804942542441613151504695007507165208255020012134956648659805852593324125467971793049122640909161302684447468895560215836265884912760298009111125113279148924118797924127752380992862474686598211452819314725779267333200529161744227301533403567352507997154233260342250716468255370558650805956908243064109704222881319315273324218607026583699757141687296985662398732880980053655330578167806245825110771451806901434337087560138892082474612166148252064935124357908432119014379614194433737296383222037497206594088416296278017226332843649230128848839026482933063623320949452573968983030732650913687226355486881233311644996857398337091411580149859415246247797998830805612076411426910249384800833806188083846062638863705175388917298962970861521624847557414114073013354158828931131244953228233484158264289882979875748544649443934485886431568133456262852056083641083746264289630487953019645155812625424600126376661804751604360789068809824988538737900550006133022635121905574443953429080260402889900826986156452747510277807293846288940751440203938167448121366957166940224431942560088781155703823925387576144001294076588389590868049117295509611949407394144383004481278885641354294966915049272271957057862181076867445588290699092090657992243039559701833359654484849191959018033593292631949681152721823369162099280051278949074202429987065363303804353199043340749075981741040597077897245204685484371300629358197273521795771418046140872090161849595529708827345134378419081034104415129594424345934002279447299570525047303941410160086704106332757893014481181306030206878551077096504619093726519800688376217421773950216826525553125195302047128077797571190767451011978133720612628358942793228792484375941622007266742270408785822586477057731626933505345079267410825002872041952313989557445060691762498313583470327821961391728434372543302271150055167399305719242870834035935401300225992676744568443933050316688201911227163958216759051637531937478179135787336042930390987692770976209033328967115409961771621055960912701891572663153031400652013650523282985451050823197439622)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1307904423212623236130460247212049697721350596512825117916910262876448376047275719144902538278,421287737650459800434496663693342568263369016438362188213105112103,3451189146832566685157204416405528430364154343418319831781274177778728,284080741051782144284732371427223842136108204302168673474828545563199477298454,20771415946257989897001589383050524,421298785594716365071219820003736171027005838412097397699193517421,12750452033431816172746981708089203689907237642985732719881815883585579832094514150589515235636602,3451258265255759402186447686676246852561292143203864175728974380316027,3451189146832566685157204416552533072060623547906472583625722819261878,231605383093062748445145649801854370189198018866996935710834102013881039631799,231605383093062748445071997225518559663042994850643048831952366795261765137848,3109815400085126236027799713210,1279385919543940430922701967083386957773984526974215914071843331183152511149492911723376358843,19489294636437643112696114282698273229941679450313138943988487499947774092239524771273,2525689059306906763283541833163,30831520820225586465744796889036236,307090477190757282328032719,2535592586705766480247299552721,3451269786800914682900888080319041012678850951553433222390303763117522,28272802100058124957989961849013101870681006058765870896442574217306617300,231610794641898378299350373303154397570511840565451036492790666840459828966876,1897351107351089559497843684422690345257827072760485805423509819884920151823267295,28272653800602990411950586919886071460217821078750198541701165823325812192,3083080188132392026793010615326414565886720871980166335246822130457801205029451237,37635519740046482912742,127326405883168746118074767235191827954185429128066005134274376058612372145443787391153640,275667556979220712499295721,421297379523927638454728704451357918311005011433140970440167962107,25962722379003041066188505560692223]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 214044527664949262504602552517664743976043965233010225978180346967604325500196751875548748392825301693093451920014921137271167579199010002770877732504863713779431994888300320697626357283191196174006460733640294752799637194883609840807461497545426568801015174699276930375283715876176410556289438374443229972456276818085915884593308487777117886702651766557874083188096405716155632626074080317471265037114402848244697620649388636202860667278164168983169731532725771713624165519159710530409711333117199088519543889858180510394756828213944394934535109717252901368953948436850915841471531767913321668014215143472626156171878005356230727881181983045121940756408761648196104572255352831845209772152782707585291834495357813651333673985747809414409212980612835230180446925193706294593541551317294169534436174442288591826638204156122862075662383220325057917620411215646533047489393772705401533197145249430851713765917993064821914214294573845601055549823295457421187186651696342288434043619146337218601801852232559451310771296474581944832936999774271868690339654414588635717034447882520257180463321570004732491311451175087921897353761213369080629680578894548421888923247599418396609217608004107687546280541611890346408096189368922020197124045621659918880184656305840412582265777364498538197913603501900794573868181516407532180253121921950533786399372052175242524612609025089545936547236646094660075597981776325856249168076045014348726143737834625393877303753896930366237046790628543649957301917672237871337369141945119551662169730479343822103528489371918997281006679756455770120745285951879977949763010884576085407587311772151105256725584861026032631564084579837555892659099949269946507549558494788415664790876887854372104418628803618526279219645051594487868117538512218547554239253074694299776821168038121979544882416259730109277507406029510311027503748876923392528967865371999153358608312522078230154820114566069170899840828455350169755338969494851716198789355202062509170167880942716877713770559443122199921448198057939358599745470428413301811942227198290398474122786062508599276834405513626037293622181666419142211681020918857177838582212058790097653382757748924098733488752468306877348357150653611104458539962718545044113945270019971955954889251219982342565249971545625158771924947576129735145125164671055353697871419253605977211727510981217688559527370293353251000833788527803017415794205325495919319280292928561497653039511676506032117668142515636457996100383645460401528045845222775914059790883999169790563475445383311664038322192927221022965284652322712723426232007510834519626631466044897852856663956092743242396293389108244403965384403293977738448479044008920557119605480979901533364505514475124340592658564001496592015308004438528001506385910800555416056907732942681672760265681648912951343235235588476777313200456784326370869800142887777475408839076953647591131847009991708032478767007111226651778747839992247070472262315210263929549255841622008873939368689690739084)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [842229881194532572410001190494556911403508331768494463144912123051796219524516371180719888962715344745998,421295974360406203950287044272649997387280710292945896315944875680,231607150074928908080438030937340267932697477081682475562073959776799507265188,25475914766627096899858909533484709,3763492480381408793662777603754,1307904423212623236130460247212049697721332622965376995705159843876212783372019863110061700785,3070196483124643542324197963444,25476509113260109115542214418544310,3451189146832566685156106907509543887454793280560840740429372244670222,421287737650459800434184453246605920975903738062761292578465691501,3451243453906962731469358086190630216075373775690533005330517240756078,28272761651906382595509982868901609024407636984064721751122006558053939055,28272761658493221638927584008348111640914062491803231822637674389954279280,28272734691959715444870188201886522004776963346920299210549525454443689841,3451189146832566709108293828972523328861752328051249773488976700553074,3451292825069381244617416988110759373779741759248295956585726107105139,3451292825070435631481451895200476789442915165632900234190538960451444,3451292825070337551766836478313541855233177545845148634886719209912181,421295974409446061257995487740117102256090604168745548225820145526,421287737650459803357946024044497476667694375982818575864279512951,3451256621960668332050555597912060971522582524095213959122586367342456,3451217124226788758909273783024313371594980475551710430378768701765497,3451243453906864651754742669303695281865636155902781406026697490216826,3451243453906643942464938538073196381544222801847763561439375114811259,231610463506371541580420183895743140383935584223655261566481131888697332905853,28272586346427641005101098781309329412341656633012460252827885021780948863,15543115094612713230891431247754172785894168594787450911923436101226983885522439419776,231612340633076763957199292280081133547542422206654799487131930548626462259073,28272990799931307353408995376433788588357708169458342283764160782509455234,231609027727405755250344906019967422921533522705909978342177678161253917177731,231610463506364953134193519753727270368770665354331866052192654703591601125252,231612340781382801913566241249483861194647110015638210580504289644170110220165,1897368290821692283470039376688380718845331558648084241691333587771301231202318214,28272761651909797338854033222924854475031359698596143693777433292415350663,28272586389217187517387627185528350080459500323229306648737830447281518472,3451263203979314455661839739558264671315987339136620790483273701570441,421295973992607274142473718266646710871206506224448506991880353674,3451291176752682345958141583263402101725232549531480336653925231802251,231609027646524269744335665432116876560696684351032497567202044109829622904717,231609800345529366867208569909563021903548691631623983320344398091876029085582,231612340633075118452641971074038844757555120060205921290714679921869203617679,3451287879114703068693643540316538109322305472935104996994394732017552,1897311298298370043492164695981739626038361366831073030640185557212800892575463314,379621155274132930663102442,28272990798285802796087787141580332151318397148700516637874921030370113532,127326405883168746118074762297673721624211351729078843926121501854976041187577086905989119]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1814084844370128111646468776375645143508134396404186934769198016313089160129884372106597969255485285910748275166139333466910028641331119431450902449817583703181018575849398736125493470595366227707585356243896777088552918723977103258016365849253088022881398031776925384885639783416184223039381614816688024282293748003966830219531750574467084533380360260272214370865171845017973249514881217802210198419109424611140290032501062401489021541621728240013515807026309961515672299962252418444648696076682883242709434851378058833223603930426315719366327302906540158320305120778569321790298824067232320322284084253393485789680939387753638297719410237058013591301016870865801754876590055358242439466052854872908158653769125663377286442451104597832386596146478037743951282792055671501419773514667518962648953431069767841709744488310054048863846819772206786849043187100664788467788002475761613771990222361620149536164900447988752529843994415305412201049519360223477338131533677928864675636600173953300111262993701390842406585815419403656096566883842653665011593015821550985459631095706400433064047514041444314739922822190145759602353633682764658561493879126471869383116028911183366677300401025831878413848739022545217946086698974012395231549029638806177879791884587256737903964308792071884093649946384448647062386798122137750049351720693605326965271769831101593904762526019080738912686925128692042646822669012891915852441394100383521537443585153311697183625799280566932609228940233727087037823241786372743603272891764848401392280341511034495129057886244543919409629494181448830339132188321496815009929653381757632090474619203098592865184698393804408893750844687166312668202303178502125382346789240193372110954839305595244592142648073617757783567179304783076954630778171946365692992034069839086494461977732438982160889248897933978929138261935364131852407320834635860070395589049513186809476488296982773521139679600284557688218245581396708195595787133278048815716670454484362764791493195209013985583662891274717858421857837604944554352564416751880233956973286128836034713498852491746659707070164212425959137235416472610191038113271169236433104097696516750491969017936176469658567030225553379040310352415082806643405422319299936143546092465330542412361391471812343819166732162483050456251847968495931124284932369518761538434165666219802090661067036925990896370755808442165067644680980448346572287483182916426959290904701970673531649263418670128221890305106374356273459654325361783937505779143715836917484382693079232234466133071444598139083050449439620010596069494551906160754714023823301235232066692017301205575567707676483586466199367447252091719375953124260732411655462908287575549990417600186200653100260981277922088962390914359573858750530388927338100985448892546654863700199483028717214579423876266869072633229049134426094339047980029378744272000258696628386564208278254603661308595362955805516387841237467533755061749760385478048775824698517707102599903255918028852103675863729732628331559804785646305741363184093167728019718560130125587365277423899675984701)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [379620269830417386161748180,421300191665505091687710902867074937402463061004178695013845088489,15543241070981693774437468734991608234786751409321814550921783515396602838573636303162,421287737650459802261552116316565619009429969270541439084648118587,51426725787409643607677622251354811898690361984947724057753917,4233132914480300907564982920778386618003471297903629992877565145954622,421287737650459802626927525637327971990544772939184097013296708045,421287737650459802626927525637327971990544772939184086015227476467,518445329504056801613230911793472553006626785091806979328004631086262282735994465584287852542625839176625371602532863]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 15501273850079798624461958035070114368240873376547799993534630890348979811252547271300003534293435838192880352168210277065773757152793571746641779577238609438326273870478881949526346520096589274490344447849324961228735269885198405913220195511350044416552142031247112634819135896131668135233763679537911144802512146076860194095100653611877321818666795792990165615117131856188846928873097776358917738097263870379844955457166791070463718748437776064830725525583924966827969912068943735491384170996658124070306598980619708753739762744385508626984477323292907533381263743332215680672962278842002865012659306316468664740382679870338631713179650807162027772286360679899928978146542182724023409728999703829143458179102971589099385799567279477281875883402471210906809936034272847344360372863914117633171605049537597030616141973780217013138137532814282177082209646434653053137973156606016765386154011282109755035351064320765776699393626456778521109804220284967381470596962573783269077175561422025750023282812057465004982528204742086315461043801290733179837010525680126976503121774625333940292488532008702598748946498721983331981788419013255592260555372247128615903692454215842433932045482726103434769704078943382107792650560263108501892409386513380431477076256585255734407016444628500896117145753357617936557445626377099186508776880262025923434282715338396033295841164500290993375225849845187728552909171599589686544695787626256251892588750087101099997005338425067609815903258784727659395876327823361122491529829693883044516325525415379330933797702697180011748102898668461507419965038279650950703793641917382617922095811444925257232139849023429158109875522652220893617801209655799271324458239114536972101985014225990534398842940986821802010187955224720590092694003686668916924846313753779268921597453768755086941382639823100954366937643449959463448337606573670783786974080583008819733853300595632950318387526432416064026198986412131599703744138503036901156916301821330934613888386081730840111903087657374016851934073830238776888965925725909075169397769807069016290766290973266998380442939910056462308318719516295712912655625426562013685430996591951296881755407854961570337469020652872315922676653099273302994842431168705478678548503878209639088588086528454998909291829260406181614187990781728848512553787738600994553722963722513441342694994716787434871031479916757290903622100204944669338843221687392538887328081341403218017151948341539286735771300655785040538636087049013367776198154808687935704058007099017982096152295025189431536697195290251567345544164484366758744388090954474433579618043327489814817351794468629471264236341298086122962664782567442908405017168079356670354455595540169107402074186519086895126637479263243787954488600596285465049260614303634358703592561277056118337343462256336394750952015299712070956053567430904801328001628889091184365109609124019385777729453131334419816)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277676487720903760702834747479835436851850828240688953965]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 110 s21 14848 (Replay.Compact.unpack 110 14848 1530131798009918013533862721300732056858309987150653852968779961048770319109710193011093043026820021985939296028409212587354447499420857512379299275651302233995849253364006108980262223815797868190161980728877525907983070283019905620520884891439970503298421709337446296422053989600073584270085732058549817113067352374250553950381102825480946299582686904162293774596540219550261657975698610307314070787631544477512912340357731168893757418043650933085939842208081459237311864273058903741288927606962837657312354966016249561490536679518079134427223791671849541186739824272745333671171443763260817581)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282465699966116056598667839042637987225617815893442560 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14957
  rw [show get s22 14957 = 115792089237316195429857282465699966116056598667839042637987225617815893442560 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have bit13 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857282465699966116056598667839042637987225617815893442560 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=112 ∨ i=121 ∨ i=125 ∨ i=156 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282465699966116056598667839042637987225617815893442560 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282465699966116056598667839042637987225617815893442560 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282465699966116056598667839042637987225617815893442560 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=112 ∨ i.val=121 ∨ i.val=125 ∨ i.val=156 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
