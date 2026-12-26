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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275158531) (leaf 2348965891))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 40133315338245) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 85222285795459))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46731190509587) (leaf 15944596496389)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46731190509573) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832447049751)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 118208171548823))) (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507017)) (.fork (leaf 119307817394325) (leaf 119307817394313))) (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 102815008776339)))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450))) (.fork (.fork (leaf 18143888236557) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165847) (leaf 52228882915351))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 122608365592719))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417767637123))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 55528357404707) (leaf 55528357404677)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 127005338443943) (leaf 8486322024707295297670)))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 101716705222823)) (.fork (leaf 101716705222821) (leaf 128105521225897))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019)))))) (.fork (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 130304007577771))) (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130303739125901) (.fork (leaf 97318390243469) (leaf 130304812916909)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577741) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (leaf 61026049810471))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 105015240155307))))) (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 131404458746023) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320592)) (.fork (leaf 1466419) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337364)) (.fork (leaf 101716973740181) (leaf 103915996995749)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 103915996881045)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 34638307581975)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 105016045559979) (leaf 103916399583387)) (.fork (leaf 105015911276715) (leaf 105015911211163))))) (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738222026781) (leaf 33539064438813)) (.fork (leaf 35738221912093) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 9298023808194401632412) (leaf 1564735)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216672815) (leaf 105015911243935)))))) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 7084410014100092207262))) (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 9371810785588483047582) (leaf 96716463925156082222497824)))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125908377182341)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912925767) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 15503794375))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 6107521035) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 59928551710733)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62127843418185))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 52232909840411) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 51133398294557) (.fork (leaf 53332555767837) (leaf 53332555702301)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 105181121531399715726983244)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825364451359))))) (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025212065)) (.fork (leaf 123709890961617) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 62129722712109)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930565189677) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 62129722466349))) (.fork (.fork (leaf 59930162339885) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 140203907735783)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 131407411994799) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 62129856913489) (leaf 62129856716849))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 64329148571733) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 139105067180253))) (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204310388927) (leaf 140204310257855)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334)))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3416479) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3227913)) (.fork (leaf 3326217) (leaf 3244303)))) (.fork (.fork (.fork (leaf 3457297) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3391773) (leaf 3359007)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440927) (leaf 3178789)) (.fork (leaf 3309861) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3195179)))) (.fork (.fork (.fork (leaf 3244331) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3391797)) (.fork (leaf 3359031) (leaf 3408183))))) (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3506487)) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3424585))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3178845))) (.fork (.fork (leaf 3277149) (leaf 3162463)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3457387) (leaf 3244399)))) (.fork (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3219847) (leaf 3416479)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1138823))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 1695751) (leaf 1695879))) (.fork (.fork (leaf 14228185172) (leaf 15033491552)) (.fork (leaf 15301927012) (.fork (leaf 16912449543) (leaf 16912539772)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 100066161770526))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996)))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 100067235512366)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12214460470)))) (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))))) (.fork (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596)))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 35] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 24, 20] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [44, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.upC 61 1 [60, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 46] (by decide)),(m.upC 62 1 [60, 54, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [58, 54, 30] (by decide)),(m.upC 62 1 [58, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100638208,9395867649,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,81367350284301,81369497767950,310099059052559,433244361363473,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,59379802542108,332092513292317,340888606314526,340889143185440,85771840229409,94567933251618,94568470122531,376077273894948,376077810765861,393671070552102,499224186818599,27651706920,55572729898,62015180843,53959954476,57720410157,62015377454,62015639599,57718050864,62013018161,160547220000819,195734815412276,230919187501109,230921334984758,230917037920311,459649822396472,477242008440889,442056560644155,477244156055612,512428528144445,459649820430398,512430675628095,477242006474816,24427991105,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,58794152008,63089119305,63089512522,63086891083,34536232497912903700557,178141553659982,239718501879887,204529832726608,239714204815441,459650896138322,486040249208915,521224621297748,459650894303317,486039175204950,521223547293783,450852653797464,521227842523225,486039173369946,521223545458779,21745864797,25503961183,29798928481,21206896739,56109797477,59867893863,64162861161,55570829419,32174977212080062009452,208931102888045,195736424386670,208930563919983,477245766996080,490440443531377,543217001664626,477245765030003,543218612277364,543216462696565,208932176760950,208931637792887,490441517404280,486042931925113,490440978436218,481642737930363,552013629591676,34536448719079703908477,244119770468478,230925091967103,244119231500416,525629111111809,512434432610435,525628572143748,543220758188165,525630184984710,521231599505543,525629647851656,525629646016649,516831405510794,552017925083275,31947657356,33021399181,31409672334,31408623759,33021464720,31946543249,31945494674,33020809363,33020285076,33019236501,26576785558,66311590039,67385331864,65774129305,65773605018,65772556443,67385397404,66311000221,66310475934,66309427359,67384742048,67384217761,67383169186,60941766819,60940718244,56645750949,302267762492004626020765862,266113224183975,266113223659688,257312835670185,547622564303018,547622563254443,556418657849516,556418657325229,556418656276654,538822176313519,538822175264944,538817880297649,279308438048946,266113761120435,266113760596148,266113759547573,279307900653750,279307900129463,279307899080888,261711418069177,261707123101882,547623101763771,547623101239484,560817241297085,560817240772798,279308974526655,279308974002368,279308972953793,270508584964290,270504289996995,560818852565188,556420268658885,556420268134598,556420267086023,560818315169992,560818314645705,560818313597130,552017925607627,552013630640332,4107749085576597710,30507002302834934255472677865918671,379611858025047785011482833,25962752060549764190518612958613715,25962752060549764298613802255945941,25962752060549764190503218990452951,3723878398533908715133967536345,275657520292919820109484250,33945864616760112255197,2416744296976998144255940923615,2416744297419774144179768430816,295012731564574974149791970,2525699939344351588941450088676,25962752021863400147132925538177253,25962752021863252519119547878772966,218841106616742743149580521,25962752079892577304352679485509867,295005647204103767823323374,218841991844292096164040947,251482546378130106297258229,25962752021863695240977312612389110,311907879299243541086212344,23909610725211147211001,2416152827,4026765565,6174249214,10469216511,36780085505,38390698243,40538181893,44833149191,3490025737,4026896651,7248122125,11543089423,37853958417,38390829331,41612054805,45907022103,129757137703192,120959970414873,120959969890586,129756063437083,129756062912796,411265941475613,398071264547102,398071264022815,411265404080416,31289353326164871090465,33650536567599693697314,394124871286943072905269539,33945864629959086248228,191337842970917,200133935993126,472847183614247,481643276636456,468448598135081,481643813507370,472846644646187,481642737668396,226526510551341,235322603573550,222127925072175,508035851194672,516831944216881,503637265715506,516832481087795,2525699939344351588937154498868,220050179073383096072573237,25962752079897299832976133247766839,110874169656,86178107705,26714110299565811962171,220047817025446136090661211,37635807919851809476957,763345969816034519142784738250745407939199055402570084,379619974628471217820340582,305892768649057683332469099,257527913381994995692802448,253900692985118360414818711,1328614574915491289172224089132743803474329,276870726549865660946780571,6277859089929865450824919253010962945236536057801428865516,1747775316915525152922874503732989158298099,302263925118842116449866229,19797899952565706490440786109403640,5635257499253829295696545519335737077998738063921160824476517327966719]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 29599367514330686965156320130115606552677337112275826143221491309633069930583600513871557535282365333533228572846882441622399010699458661308062265906933459653570445037989916522548973939121296884788106805301056839377802390193212318583937433353531294930005976149870861249289529540970238608379019559052260935134325533810165766924475574884391961007913033038471791492241663014715202333481488238795454227480161394850730821445372131635182118247276829575265336482981629578164081210960413416209546924104020808364449916379069444141292507043720810442900693289721712019581199422539594050536025665330158263460558868123500226431127916374180064193719455283496926807996649158797960546242565575042752841579280516843892630143393119975020263767628081612697170441294940296730988495014937317178676358881137673094978804942971967615846764602982967028068575543378976184524608198527010108669999399258684705698185526258892760506280671939100273647119381563528181209219789872625912155701725364438102494137264147127720006883203810994156851326322146656531374821168464784631185851256224994459165907594041388340530121990280950441389689502281884437097616478701799718082713855913326323463564771743479598802157510251652667131087924097401135194309541506470147442338705591607091281186022839626487089777169570194392216600727387654145748144526345715302962277858908375250325887667289510007406827199865628557473919176598975065918897660731829741217473308228494836471204635647305326397825705985152726826147855060865184348298893649789036933316439598635865899772376396505401998470018144808331478293127688774051975209031353260871817783494984047691696331172440305964236028366083381895910718998320958447148110107128890048959731128411103542180067398890266862516756524958751364027779680464424914324526241274877784917017477252077076809598612444114927478221179410588222568868314802761856799813612922896760603430862856448678160003770488017955512325423413624684542594066871390171833704168381963049515782136900332463548831236538402401530961521461378901564908084096739543427499601234275192420471627496132266868421755826619166865943716261879581284422541671943721148395518670853373878654278745540236999809003385093251985702569214094904794785622883771525096382224167983700870926477075569325890913380231132363411116821436833274683336779197685177524168464870864730834683263502983860958616700463040194411934418473343638673084544528766069362603901161078978604107025801565501201772587837876916453844992351411404419884939155770613047377191644437239036422233342710542280763356800120964251121987686679301931502270996488356412003941870330086695407368718366009640024595980398468035276973078680986101883865972016237689521630958117897092016571771848954819755653191853071575985889401160078434020346450462930255739015813569221680663088979708734618719673880451648421562976989988790406246047214502053546436385400171848165216448793417226035118648628960906564145327121559540467490374726590229651123705229838081919740194384114213862402365844023915463346733226014052976090423083490037646205509516762717114772312626735496547666908433036141114346202642209620226932059654305379400812610539443859921586579006202811961688815397536310043778929572033956187922825678230544670631395972830171009611357820318089518718443871569827435531743155490457885991827084908216102178085473928225796629206680638574614132402991943292355472377205632221623921596958139861289554364512793503109103947062950730430601375464197213174858943740303400715561169941036841964861019386377472734323733457432579029454478919329893879071971718963788476191651550870691004919945606644704509277058031951655881815587660304955105424259682187717606449513850556879165582984292775615541165948342133016266165906185752940629406080715825328799871874183574214763110818825424228621817872963396095402699983524275716328206307540748210112896953298488648398176931322663413541516181759144539186909808464064322020530923319083768396854629922045133356822177253190284181418150985730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [51428221643747522911180935867836789775473044725838382717899447,111947911866,110876398268,20203726429766389912307142815322818,295012141304800008190694083,114094936772,29856974723800339790458176694391493,28558900489821163078034899138745030,461828554846805744978694856,473913975381508598435877577,2476177510334555939557612819146,2416735833905857015481708614348,2297839181240535331792960918222,23041778044314926414897535674815184,22068380863841420033864592079065809,158197117715687752731464747466059223764,2367220645020199975997378335445,295012731600610359648588503,273243506387217992029410008,2060145022143449308805405741785,2476152119350389026210031047387,2139382855178826834701491671772,116243075808,3733781910583041524623104545506,2416744296976998214624686019300,36750364204313750999783,461828554846805749273662185,295010370147117758516138731,278084965896596592349352685,19797493857452180194914308276294383,33650536567599694779120,31288614639056880046834,102823138037,85080896402689045516132031130746426106,84567364348,116242748157,113023685374,110874039039,101210362624,308311653576219430940381954,1709784646780773366659653855012440492937991,113021522696,110337495817,3119763651097492908273139454730,696979375635865440794415236090395668845323,1862087914042038434918423728909,478750269027835068952154894,484784271504135513069196048,3723878398533872666537954611985,3819501137640592147,3070237586602510439716137669396,37783490022612003590935,3119751561396466806824579044121,2198811231504886504404969624346,27747218134252147839772,2535609513438380717716632736541,37783417958417406104352,3783299521305122794240196154145,20771653705709708188292620749050661,470277161668759962972721958,67797605706495997883648211980384342826,3070244840157428127491185906475,85080896402656397139494066357909394223,302266581756288517379789616,3723877189608053071708579173170,111948763955,37783526058004213338935,37192671763905632932665,3783299521305122734857978090298,2139382855178826834700954407739,2416724951802412891149093212988,284130628156466261864092477,25151445801896717317554086385226558,114095002431,284125610047548079492993857,3723878399419406515654096589634,2357267556681259363553881133891,1881880445346907620353327534916,46773449806549502104435078530350984275945695023946,308304273905645255665324875,1733320387077744279796490441549,297430878405763610013012814,2535609513438380695726400181071,3169281252668854067275066938192,2525699946428766116524558979922,24339961183164980636176186984207188,10304078169458791172989369094706005,1733320387077744297390018794326,302266581756288516842918743,309522645611314291016176472,304682365432396758632141657,75729922594317519256485578309858745209281148339661022053995373,24339961175909654795021939850646383,25475914766626949163754738743677809,25151356598886822673028004585444210,25151386309447765522154602164425587,23041728504950476403144989771961205,29856974740725743986936144111047543,3109780340941191454815375233913,25151356598886822673028006196384634,16877015031739133515244394089550715,1742383307444945351012292010467320556065668,308312391481982579375969157,86177977222,2050233034920795848607724901256,70456386216624323759461067773664433036,111946929037,86177125262,115170382735,94768239504,1742383309067944181778282147104603235062673,2050233037134693367833318298518,461828554846790351815906200,3367340786149004507199608329113,30992789678531565930457468298040219,250273620774712451441103779,479948568225676996370371493,4288379048182891887777912722342,3733781910583041524623105069991,101210690472,479958604479581744309408682,70457359891139638563532955323616924589,110873777070,696975387951878086046353748768250269406127,268405146651463656569279409,149813151374939005244719935179436677557074437510085,4248716608564269051576838656967,137394981498228242949207683512753455737151463003093,1143519817813162639794622500962392465819649270565016542,29856974723800339231959038557590496,4139826251733796487500073276385,2198831785457429222151651529698,3733781910583005487027845075939,696982703006230821012279327862065770959844,24339961175909507221069350174233573,1709716200788819072073887194270859068347371,25475914766627096899847914417198060,461828407164757958756635633,114097165298,691534197451419366315262964140858274223093,2535607095586705468456820970486,195868859424670205243167735,227305210955793596409877496,3723877189608053071699988222969,2535607095586705459667439326202,276871759909884336914338812,276870283918123871910335485,2317648640458646448193434620927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 30758267406444976745478894556595508663940287949869181177954737751849457018626002341492681662796574283349788260701570827112384960955526046885284961777969141888985543425396273126103112401650957743194130334358853242335229563241065581659528242033523005469143561754105210224079105623670085306340927246141381797088813474650081964004350839859021409844352997189034155288388542670254777788268954215370129540181543657691446802520234233262202868016540302201279910287743787829209095477314386971095900304835897058628785895296417926211230821105804255788872511173627718815322729899480402286252147735173085843812909779769272151435696270333075869300518149115714000609323393998814444255301430037664601169769051203829859863993698687917906241356286413091929757990339966615493105876177934917073555179225058784285892327627613502807301446635023340974364252651601927366751208285083942489972452374783496503237325214974722951029394408304300412238206314738232463381380211429264470132150812822251959007529856270078430138548931357613670343785946162711943336671415210446099517680402080432924136881607710761335630233115581457203460014161422216151464162572814119231959492538994618994785060212125134398943409352459140240694654035709925674022206115649977456782247869543872121907513751866795940809551086413349037632494345889113247573547318869277800090916533651062708612663545137967090462715408398123979635276977090427583641368953621543412941199104847573461414189997786982399780540547888593997954521629121603857198962704967170033109434560171581693439959021816506788283171267554625438195894854143611188878797833538376383751679780434060438261519753469775968454616479483780105699057989034072431791867958717022270103096139436036331933161277543158070221120140637800525941348985567922338647864935626805881958673774904284457880573516881199289353156026213421131303928004892314643346564711969231753325548620411695131377638946314733622439002500822445986973270879242319782649259695195637809756860588887579164077675651520978333407344781800786081537317710581120619386568856898684191062838816148404521322552967344792457710710260169581716755088463466070957127989845704645863272550037540524231016747442834052450777568711590693473956125027458876191376887205885493879645960184407653912095801540728218058741533628209642742553038549301816294747351343908204466282940397690771186249113767508407693202142977044264163378457089467295592171047680115539251247740446659202235985805181844322993539514715100191233224353125191522721331802826129937298017194364154956208409849244665957277815668466097695299130637265815334065801108341106259842975955075539597739411875017913127015682477307311332407697911317861722250548204015294846504600660838324761866234751913681285146617302846757808198703386143750590127130332946771789909258714062015406999566217856918040829580259718684498382336301868859950006552890992483841201311398038932337526843066750757962006485352105822496207044552384295691500605460480221833384971724299155345939597246967091217237030788274105321025558279992378842744529347115168726917598668862360323347517893675510294149950505523200186694986267110891685992133556615509228495834202524670319053995095744370978675225808506221921472809684888946173362706739225616900489145652838526493188647232076206769237491896854065801573512821672370259458030826167960144138148951002019235419669684291100)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [250275096676392127540925441,3723878398533908688737902826499,25475914766626949163759140548285444,250275687062285475521106964,3080101211478870072072065389589,3783299521305122776637540635672,25475914764209097614608468057953306,30506011840789780536677421982454812,3367345621852282965716307153949,16795568475838766425506169052107810,250273620720460315686310952,18287738204281398575428935275923534063506330674,253892933046530587658666959617190630451,102821303348,696979375635865440794415236090395400508470,250273177998602546657006659,31289353326164871648324,30507002302834934255441878655407179,25962752021863695313052498299491404,3109780340941191465814249509968,22717170333585490824875045145941073,2050237874164552062214156883026,30551087140883816682587,30506011840789780536712618435155036,1742383307688740362582105116774653260207198,111947453535,3179160593728676871368181159009,374776154674522877107836003,30551086949545167262820,3109852885197285618142229107813,2337511298759113092169426703462,127895220370994013727906730510039206600894300591209,30551213305450962228330,3723878398533818651929728488557,30994007908244583461723481560290430,114094019711,113020540032,110873252993,2416686261453242189231721452685,3793203032468739777818263032974,3179184781248251330974113830032,19148892559434654433037549033100476,302259497341767517918794941,5076170051762782143055384014963562897500968184068499739846,41583985064041807665150609173525277202185086049228485932520663,109799773420,5076196987966389382354324668663639874071764900257854952741,2416709232076886589510595155240,628656665122742027949248395801804882051013686970684720670396519732,2080014525801965717620751525415156205393206,461828554846790343225611612,3451263199559352083590445350153817394606293572021458870652943836550510,70000467982479195415607185863955210214445514387642966868945298327294396393902530552352714454827832831]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1161517352113306360954619770247603216470727347798184299344655070342306183150743387951561445731510682679646939465120356659795219346060240327616595843157915837883307870038097993476389143507901664036622249771616745217033562507656533765453837139417262568091874969683772992718104138061623183135781858849959168685287596194493389311771733982872523595874452097975241860001384210808132986014359289489754137882229865920263259677117772339108823520745573771038585314843917030386002963982239667830775292038071759752581194166343147017160944937502398906942532276405706595436788621233178371316879032384962095144654189593425065500754600271342260804269233016597394229338878929619507985893966840194467914164881027388742657657210700496281814699581934818637582458776444536353787063797698251535958730199209027994439204084842804147188694931321910287254733029706060593854907029018530897702215933327551568922212352465192397167492792961191487735552901895035853813233161337901217520241404141061424962525937896223962628966063524239874785972423143153854798471134021587688246347314858327191115824692299695569436901582123885463613869848036264698931699051012445086580512195179249496924753785571627746745928058384294641096148903880461147001086072518181523615719131851780644948128803452966651367748540870736769932232332118784517439171754469530611230529069572426861869556384679050398558904317478780717884428694556961218681494275592181241761960351683906736015469058885551142756485861072468572934654318245616325642609378822460023783648559381378075031987321231089126519676264835267700748789230629905650493070953759528173331323067986730831287155190309804233368567802926576209812838982824006491205321456592267718505357537904361229519047960165111940585272542587262766746672831556569824160016617526148889359104264369728512954112861836978439495116339241273898309655049014987336479794379506885843000784205498852137234178937946639633171878901312536196805098196266301367859817237215111698234131339900614739360357504743298515111403323703690073757076902858097761839613960381970982187258630460389472459128522759631661192159908973455476797452299151179022762858191304833107700855340703519711636644453154493569045468426424990852368389896711201706770493596009035205456874901063058702605308946677032157353821311850851407425309545771164727465562162023732894028547743316944123231419312082306644792684282287202839411706032379010221941189405714816872575847161602999242102827362943602100363284691549997928843740963837671255620977160509282037006256815119293531696841115886107141089664068565679388135872876062845811580039164409152897344173646918849515743000932622512675608453338061117348432261676399768745578476522416931091018631655108127145568248293198161447804809391432391750243662249822405114148024064196273186804211851404941934384049471338348036444208339682487297556718089117273981315584158593261905006043449538478358149942628509954651618780338409178480155120315358225808360311952132621188230781423488922154478224482734981412)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840789780320504639868671552,2416716485041508486718147040875,249922448552422044946299815446302037615,29856974723799011120428926998320983,37339633152170875230041,3070233959825105641224507955070,421290750904495070119886766128850152680793247292748888381112358784,25151356598887265412911167240443777,1687938129792211113576514060712969029588867,3179184781248341435964895008644,37782661243688307365774,1043065377450615255444350545544211899093068261157775648021632151247639149990302881377738987413,137590351728513128492435575540343805852,6394066670740402672873429606717190465606939476590358545267457214461940350478084157651324999960216058994685118794950610136589887687540685173155895295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50867254090004760638672990935608098426495141403039895428125699682127086349013684237315576986652289293313894162077491159130867213733166736904555356929547328072286631817999201170107177838490336315702974242777302189918799473466380333838510592146209727142783747682078834120944200564668156437240106499803662408040281968219843782088610701473575187836064464431441011283022976367423446807425442122429865642982767435715776186161631245252939320653880044634374060074514721214561516443881223570145574164025454005898555237169426244882376944454217587290251174772034225595290379311096155055156670917560469904786395239940728654754218224514430369237053947652836784704609801498000187513847262549859679753906290219032350114105308181160639892520380129641866506805364447574317298046423855074402697588293656880860021872118770908693882469593267773366149407001513200907340190618375043199554043242125382868841662887003927337845265654914236838758226810153245480582931978842651487028099983751239179484694514518006714277299354544639965065628711219801548233936513111884759207994247450847877414829455586656841164922642599678108787198201221914880262000836419118833917830096631456671637282560129055117308962141479501467764642825296537063750592198639716007816196781998644821779714808094096385930209651061866425080805135433125819753249288519903938677382006669739012962936312183648257111469205537385697604947113010078649813544560668307402945404157903662230426598111859674766293615195868734105637701054346706909721578785842949274555510261482602575352702690687180743691574771379544929722889643731914344722711129998019627585370169872028001616043386342857218741701498255074770031062795997251054629336573819290745742161364771086128219336639761893428431551599555955412002187657190250398251739341342241471380993917794161437163049224192571748496471827987483281947561922403546300435750679983168452092287048657470313337836345905031476999390171677708601577040256522966733632855550862655974621660326489441593400715284194540042678929926391596344695847474042535227860619654832404981826364630806915881492006795542918365508436588296473745419432605182978557901241999621593264467450915935449352507160759399707481027344667006147778894550418948605006207805997869273150806174354268672676772356913640898064314845543395460890960551352930204943463513396965340462379801740782999363327505959445991919414123158474099264604069966432584519509716770727972880973468467906302814426239612471857883575618863389523208888370692434414784227771070596522546646622035561469134014304702250707869525881387452595567930620085254192186691191885306310860928202514808978440269654802444689240124574496833877291650510944589908415660613664379489622873842779298139438199304438370018799381556405735611811095963550002197563514078776622897934309280615438378491568852540268693298364708)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4080405121582948001594859329588,696978714916476435574928364172412025608446,116241766729,295005647150034184015812967,3179184781248341394178352879976,51427093616271370864238536845514267636541709698324659644045684,23041728506159402222755220095015285,3080149569840360739476367481206,25962752021863695313052503131986295,67797605706496000835523644320311875963,3819512132756871548,34831632655246777522558,127329563149991323425126389474728148400836687910758219568347136830247767445384286897609090,111949289859,3070237586159788581942008256901,273243506351186963774806406,374784271350003903954098575,489630011036498777707059601,3466348180898822679940456749459,3783299521305122770042350180756,32470161148251430590870,99063208343,3179184780067605682467221543320,696973397761173752458366480077895551162777,84415795448678549124518348053125011866,454574999821002989960436124,379620269776376397172644254,275668146031837441188993440,4169536812676645614097652259233,23909826915584906828195,4576057476125530533,29856974733472189105270564448541094,127895220419994674564521869248765150071068923042215,33649779844097590303145,26861378024972473801131,23909718829193849739693,37487062721259958671791,383168100815253521239532163320635263188547134939371952,34684040540910610684338,33059484033738884520372,37192743608169986169274,23909772878986988362171,32321614270791040506301,256314707179050564649097662,696970071039894946381681397786508253993407,3724005336778040008708384889280,25962752079892577412450068075026881,3109852876342722328979213031875,37191554706249824999877,37486702611429177891271,25962752021863695313052498836494794,85080896402675740690495679971961870796,33060384698677232179662,30507259758095331026126583596063183,2416724952245188739340851321297,374785156793719442012576211,28272707708975181022711379449251814224822330687832964474878267296310008276,231612230178178564069467519937706736115695958741362905493484996366127701334485,231612230407372670354228601387503211212982581527354026491853633252988239649238,231610683998254216437180581651901328674970719363944075327073113074823691409879,231612230393884468693465866109698110470039788305181574618802358449962096695768,231610684402702787607177480724384960416338439256771808452214002044535965653465,28272909956294013345802685179221302182510921038044380785241186093518199258,28272990836134014797722069180266563241402941949477648406958629404348946907,28272653782499025023124836451463992471626954820742083083894480118716733916,231610684200462044767262197632760131453277613722305715002573468138711506917853,231609579826693324549409795580941563660923191385952055731217224808047173343710,1897362868810328474442043856720853630980957023586010332329994285369783745386551775,28272802093473093082324075153973583981846916454262802359320263479658453474,231611678132828988453967187700156367335396993867801164384881649929860313684452,85080409446555291025279223808734009829,30108185147923100735974,32174472685761461819879,27451601799733551110632,34535655966782998518249,33945288098829181196778,34535439789602838223339,34535655966783267248620,27451890065298370402797,34535655962384952007150,31584104809011551476207,31436639013189729229296,231612120127668036818444448080438138058400160878212300081652836297651308632561,285340291935891636538874355,360275537912893099765471732,442485446296811935570008565,336094069753274360757033462,336094070185633119124134391,319167042423477278177630712,319167042423459685991586297,355439244338615427194231290,423142632912737698656754171,423142632894712303955417596,423138205676134613663029757,1897362869141571839421935455660702558198376923831800189667556486556455049949518335]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 117465984887076658737065687777101097500271669534606301062502433004541326392835706267042400068216632140510837739845586143931294505577664637970229099107733947606864752977694701180752323708208393681437380417999932987442927897255774109067233182567169199915585053459997597627575880226334923523171071122732678240459791690786010926056294263992049721804247726902755284666807904357889572853094708334112261206417340814524084657169397982237842741440286888576012249708549267550619697737326579823162682104565901154310051558499025964000412306498376096018057611743236764976120251075055155752739372396425810412085460152758226446711716613882520322754562994607890213170188751773732486697562309558437840884449837076443533550206838813703054733731221199969114150213797849430009307742075122560814713911804713378558205445114550241273529237436876988455469231215547328811770426946039197158360373705482209121759701074684569928485662171701454292438960946632318904287212844428259169800566576691673868895302052239892798604508572580835647065308734335687828833534797409858034313811603809364005594918915573433790623915885633016428850179344833349188424814747971412028002664242179883024117442011497020250564146995600432933657555123606462334118640364159170961575501009676807586611947435197506308312985930684149669783194178667445792465412692582876637347542526714441881402452047053234930993694062063146725146641373185258025562551444158994913679932706959597913000685057740001844480560338315118305615091254881573741122426531780479512082670087279844711622562155755673719129974699661096834477131961245936922138381988160940189565777469464839529029843500233935540324386083175263918291880586894892126539709246206756869972018489296071333260673507081377092454028136750611112070418253710371395916660689069153784814592897853578356549150881741441238117188159056435069832787142435538658382536284985126981021307915759506668438315694087723916495761525639543696440550879745337865827617472400834653313658346577814296419557150187003620938095388967020941984902323882255322201724603717553214526943444507321633170415131837338847268568049994401400815794885172587842240194731509492277319559543036735879296913848846562854582366581376667941121678833461046499586628460568041291890408771357011613241884020673517505118551298355419349562709102420831114975891443515421380149672291849309777559308963327809814593038123647395086372747465567741279900449505212902505636544968715464998211823777535459115579470341957753417924146561312978702671246162915083677829690804548036828041480593264595233050172561880771705650801384252597306787549834068922387451270302767751759911811523083863378943571258986099321609047248670536884838080634635409843142963319376178117434496827102629395979367857975608664453966797690083577807814390835993660151464787913794175369857270445391435308379312718958821077835962225729826564649786354944899703268091262716582515970314278380425567464564282680528952590575668026452410395542878565938203936921389198102080670764533645743820279399029144872347441932110758961924831910760554606567581781424855346956436561095842339790374718547295403483428674486753703376752150442965685694814988362989088894876780560)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [285340291935918021595535872,272040779628476411782601218,3070244848864345375677988149764,30506011840789485046408510727559685,493256788495342665231178246,4248735956100614165207198210570,105504938507,475112864947218479671548429,475123491568991181428038159,106577566224,106578024977,106578549266,107654650387,484794307758040261008235029,484794898125908214825687575,489619974782594029768022553,109799250458,109798791707,28272707708975181022711379449251814236120768652004749394560627308692937244,28272707708975181022711379449251814230803856668865085902945399067571558941,28272707708975181022711379449251814221499260698370674792618749645609146910,28272707708975181022711379449251852348410477795005115228968563196872792607,28272707708975181022711379449251814226816172681510338284233977886730525216,28272707708975181022711379449251814228145400677295254157137784947010869793,28272707708975181022711379449341087996311824697663750586021470092645014050,28272707708975181022711379449251814222828488694155590665522556705889491491,28272707708975181022711379449251814215517491249154043552375295521848203812,28272707708975181022711379449251814215517491249137117705402927581768882725,231610021551924682938051620450098319093784645111914208425225095276886942980646,231610021686747455748259584978760500746737332011260670266220620566723168213543,231610021551937849385162458769172495496543834540045032395510842847958230014504,231612230326458268730123483484637474655942337858507142095782858239985725643305,231610021632827562413958305389426470572698070663986376585436197145999248890411,28272950374826070731455357125543198460830875238227056432114384828011289132,231610021551924682938051620449367568275119193652812366008866953762660930198061,231610021551924682938051620448270862205967783185017860793998677756087613790766,30255578934535570725423,34682797512225863113264,4863988760683452979,3451189146832566700126634936870762032091425492878519028727169132960310,32470161148247404026424,423138205676125801732086329,1267804147680352996499180034619,9817716331555491812103613364083262,2416677798529620899475105159745,295012731564541987458783810,37487062721259959589445,897986070980790432665326748704344868022670013302512202,494465713594297782285441611,424348016056649290152483404,1709728828617038356393683563682807192328782,2080038451905889861829583647234448985889360,16771489008522972374407112842286819687234542161,231605383093062749449727144719425313070144205250332914393466189796661401655893,28272653782499025023124836451464052375945040859545727239767265773005740633,2416697142818690463010056739418,3723878398533530386369204689499,3179184781247963065413590030941,3070237586602510439716138195550,249922448552422044946299815446302202463,488421084496224636411910752,285340291701704452694219362,231607591786695102676520432747294963221786531122412013943136027808416287070820,302264663006639271734516327,127328348848498672613244294009408132300907510966681064717758980561500575589207413235817065,30506962616218127946426125511301739,2476148492572930182314990344812,2416735833167861145145346497133,2525695107773648276458404780654,573444380892322436699622361522732351788102562994007215548673086989414759803794981048892793592992473455216,696978712644490027189555267240234031290999,2476144861072528324441068771961,34240472021809630517883,231610021363185309208973009751227108579183238494353208937104964812075040676476,220051213280179667255106173,1742414542274605278140960888175974121740929,3070293205897184004040505760386,127328955799135006352190690984371308936079369953685854574927032564227447893567802798774915,3486308759976618438091416279684,127328955991846517969730782833460041380076471703004878425776709933350464160439183810140806,183777976401605026627984007,2525699944067294602927847086728,249913038346299138246847887147439757963,3070293205454462146271476521612,167502525477800362327216208234809531023,15543085440985231427156775671518791521162303366910440052132310411296360267968318184081,302267467019820483630144147,32174472685761461918356,696978715322273227600782983254887592303258,30587141411496276151698073083222683,35569592490168375712413,15543100273228162169628182807830141414493334139189081054332969262730672620597056281247,1049896470536797712518548265635,25962752021863695295038099790011045,2525624985795799388758018595496,222467293797830244033665708,231605383093062749047992633654677744184653682165042263762915441346565146319534,15543241088171680272800898580945677890629212622632868205576770317441241678964935531186,308312391481982578569747123,28272141490852386530046020888591631623592804281500765428237340727153957557,32764300128355721910967,3723878398533314149815147076281,2773168248785530329362929949370,3070273862641348312204681222843,5709649635920062280509241861798669367437466302,264782796933714012697238208,308303831273901288814615233,15543241088171680272766340976544821391660786597975834184432923719767773515323894831813,295012731564508993519983302,34978377824552296487623,411048357058066173695498955,1043086268183692704388329110419493962019962588776586691675499691693106762186224059324662979279,85080896402689045958799755536240188116,320380396290450693248195285,2387020430027524740010880539350,3921925832277013384419533462233,28272748175226669409154418478589478355930612157975516736918415212461071067,37783490024808610929373,309522350535433726526888670,305890702469599640033041119,3109852882245806566348700850912,127330109555257321664152454537211277799267022739242293155735960932593535646320178211232484,3109858921414632362678089489126,2337514919485481402737951382247,365107256982870868519885545,309522645611320897482627820,231612009564966252165840205221818539685359077021856370941829030498968326281966,28272694247104406250480072317293359173094819885754168734496019611823020784,4107742508908419825,1897345678823749201550503095573356334373952310320026698235070429911074001822587635,275661947511497510402857717,1897355631142237394680719881644024605594890961634920217991797550373082806078053110,1897365581914451349733739077201011900571496235397428133137530062055318853925116663,37045314008291889781497,295012731672674566862412539,2535592584787124932802786138876,2337507670653596706381431479040,127329563075860863615244600502149973089602741232758267520186876486491616293891184731790081,2297893588806168727225953852162,309522645467177112707242755,1897311298850523242727275349113635383084854279733108226927374991986821952900602631,34831632655242214120202,15543159560588318073805955611281477422792652691967797361312145776442749834835855842060,127328713032219721757620337433702218543183198377126686904141890165851253264152817128348429,231608254516120530824643426455919153405327927056270350282778181545371718556430,32764840562511371803408,297428959638095568348846867,2357267556533577324573147831060,1897368296895849224760003879929202849476369035487297201298248578271667097091087125,34978918342278345530135,23041728512206245164304390127393561,309522645467170511610944282,13955308070362652726132898336480027,309522645683378491520424732,355439244338615427193740061,193451598171349688572156702,28042438110221288938272,227305653569584767202827042,25962752021863400093072132722432803,272040040677724198036314916,25680966475654404545318,127329927407817498662617605471946505208366910993441208223884394440512298960219858122218282,25385314167316786223916,15543241082743263468242389719384841881260938861404550536757011905531250111254335757106,309522645467177111901936435,2357324384901662488107598420788,14929656121781454110424799922887479,127329077423474575340578738210035194307254276030055305279783824914655304009070987235466040,295009779833293012843764537,67797605706495997293460516603259198267,127329927355925453250062604118342229221002187835323842331487669845842104979803415191132988,309518217906306064357268286,461828554846816746537982784,2693894148418124077380078541635,34481304692310739782954165007096645,25962752021863400093087530717977414,273244834714925284021345095,23041728512206245164304391738006344,168167626213903181131345639724951935819,388084079850297963568536396,37634727000958949563214,231609579934539693236241639583778243885731943482520564364842049051915008777039,15543129915099154463677531925600337235922035043282662069482050971155386328267711486803,15543055800924705693156111893911488331113396265287590963157635283937644772595122215764,3783433726238289540885537299286,28272950402796835770084296986178546879959201842832774299726934408984173400,23909772878988867476313,2387033729982806295956517428059,34241282748907394603869,374785156793719442013100895,309522350535433719547337569,3723877189608053051911195859811,30506011840789780536712614946052964,30506011840789780536712617361972069,33059303711606328695655,25962752096817538851017283140066152,658843159579349969531205120253056537893740,2337456890013122232409830595438,577178715886279451109385750502753301633904,19797493857452180447155474391047028,229723357652873638582655866,20771713137714582828477245588118396,28558900518836120726619945607928711,3070233959825051595825124318088,3451189146832566691147168877169578882314087910575738471640869672754088,231605383093062748445219209597681916383708330950556679492637954987660713827242,305885979526585640750291883,295005647150023188899535789,2535609513438380704522493205422,20528215254729396253992505972136880,305895130138592277502958513,2535609513438380717724418382770,2535609512847994848568916417459,116986019511631773278714811225905175477,28558890586300848794977315641629622,2535592584787124941598610725816,15543085437365624359075156467363629525281945873940788188383937755792517782791795940282,302264220284781517201021883,1897366486540081098294075022870454448855254622429507517354566895218851510966197181,2228552017806835285576793922495,1897367392932733187497677626040642162407128727755448409257171725903758230234766273,25962742176372263129407868882033603,231611678173282073294620739169989267490367944852878044166719074181818935581636,2003805897119490486601946643012169627081671,272040631477986096472169419,127330170122842548863211414090077117432829012506610412835549134444036431152682558859156430,28272909933259761684883253822033932060369611002840492521610187894099450832,285334240503053958726720466,615300976753017211059428764651775691267028,285334093019179959473773525,231612230393884469296067632706819463798275572933117550564628481118509409934294,8544926024905223289047293383739448777967925639161512769941872976405296330245848971753964040002520,85080490189924980418096507144166087641,15543241090885115719953919657859760515244435732912252171271944830273924453816700148699,295005647204103770776640476,295010370201167567222086621,1897334819670789280322715864955762621360023751049235756153285686007106186616151007,270826097397764715659140065,284125314881608709078588386,550804898609266247932789832295062168526313796029455336,257528356446190115056557033,272040779520321841877621739,3723878398533872664338930375661,37783490022612004641776,3367337155682124784364033809394,3070196483124643542324197759988,127329380995127235670297452375793748975429506016772440438081905993037650996818866951068665,3179184781248305345582339824635,15543159554255606748026281142057521835087763466616561070766707471155426084078427741180,478752777568851908727479294,206050948077402630436838922247593991167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2083378557219117212328638293446514147279794529761676903036493007592064508095822094314735113886192490437338272321155655573871259169012994771258183755208451240097429408702350441833373132849045639176696139461756539882058343644900756307948573760572224146665465819174035954720856118063343228980221830213778215884013692505258626110501485503062560363019689737961084166290614127605800281039802586130646200728311296737924956054718772451951486806646805534257422537551204648356835380110091794899083535601028610617588554233217750959188759291713099169302692222431481237800404128078270373540213206269146462297465189356957292544753173295844682994834847055430525659345400871291691236164157987033921656861201454290861454760824113578445669472451401270934063986417102262727750111440169917613724237552201970090595860856986391721049954922064636090130293907403318884285543244327949458362418113297708917282125812663251448322449700492208434413512306631140910241501649426229393899554409196210176142638797342103167367505672875255948312013394129533054054280731184872183188797584341098842733500087844428197562447158649346956168695723095391274873523333384216795904690690696132931349999433355045353571783685957257418561365510561602676903705623498265044163390774357496474735343840605449140032837044628141072844781293373225272471753036940467736167619476250051848847653660203205004596062682721522300679975138963782198229485382248434103241284993865898149779928308776481296820084530593916850942727548048093355483382160304127377717472330241537088305993271986642047760739776104042900680370845389153007254557159806335620498107880639560594217350964187645230860766671648853116555038942676950309701121845929161188606305195027953135150862842739147117124997298301791346225575557486906812513191386836396599534882269858846019147746907301257138514785217632670530990690024810051422313571270370945219543245349405985530665459178000719389933987764283417298751499564405990443893401002838971952994583354681436679183326916863383625928017720175004970349249664092068445788297734001204811647572329568773476368344553012527095057602112716707542909532341703927090188665917529402949419713179661897483988532299866238647970101600746891294758076601272744431188811956839505515934471190478205407001030173569032737350170356923565100467431847538287038092777719414450842991157295212030947030479346019165044218905706328195587211329195081440224830339668550113876871034130419073151888829712089135446617791557068716764510662225151332235617903316663215522592845501709619687022634368939887888837465795737328769411239716271533316455096203962022023081399034740309335218933285960436832821232328873176951278466167932837530572329189766858580303706365418301884718520484883431138256122361441330612137397073102620902075267945067394019279764814223025897119365243058008491774395123427509869115082340141162761621887623691169744518541513676236799445618533440811110763286755406816970477880825870091001941851502781571263282983562732503883994223891296289822542777294820445783272735940525036521784873922252474445653913417750020679984505237928363819405912854459624491821921985792513463222258813730700373798780546572838822198549597780253511038626450701338033430236477132636834683268232674289424161325756155710783412464265402519758313160970096273918260808849457623809947147312361627166930519200554492814810096810214644527094180474708401806640181433739565886829819870034653508192070546952999810260106535079003824761157202830900299201382341679478910714528468460521477801802650227697404594672075545838664930591154371691781455308131842325380190507581102919009683740641181695486607621951641284791884476576212339098246747700895333035712455692814568166198398813848033514345082275223096591577823669309017532806229003628864283619275554705563078868169640667363954264305197101684014186244571739980628236601347029205943080480568122456532463786848304449843685782207994907539229128960162685406098)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [206050948077412309664923419522236619776,3169263123504034417097611058178,27894846130026611874820,2268149173217337386396398394385,308312391481989175639514130,22717170333585490806856248589949972,3723878398533818623346989603862,3723878398533818590357076352023,11240729938821733306321738990719962580144528420,273244834714931881091111973,25962752021863400093087526690987046,25962752021863400093087526422354983,362693684952237913229597737,227305210955804590183980074,37191897052389272591407,19148456740462739556785849406528562,37192960029470452227124,28272909931616466667372903891507833075689229596436224685093059370899381304,270824768637645866464058425,307104349142298527921118266,307089591747032948176329789,26861720371111921392702,3451286236020798031126308322024665980806767111716050926197395522755647,28272694248750513409567875480801656602735236290884635345934628034867797057,51652612997558112590914,28272802100055914780631028817909708448064561549461767653392884692390157379,28272141490852386284816798046502844154670603066537378449404508145619737670,27451944108493899013192,231612119938974743444100954940240887713505007632344682160253990340294765091913,31436639006588096060492,37783489989615380241485,231605383093062748445219209594393314692261814078366973261843591709819805801550,308308554216915279507201103,308303831273890294772243536,276876482798848542256012369,302264220284781502705278034,295004614078322860752018515,264782501767774642820324436,272040041236183747312163925,309522645521233511772429398,291384329711228145885453401,454574999820965605759786074,3109852876490368361153159928923,1897368296895754838618595935550624840444057545862331391568995836130705420877470812,4209143639198070324804252408925,3723869935610413561351290264670,2812711000024906160495431031903,3783298311641415384663353433185,3723878398533908750318340185186,2812711000024906160493820419171,1267792054142494204109090364518,10304672454429650288379272804375655,10304672454430092956103678298135657,85080896363065285472934564519535352938,85080409565416877166995646704291880043,70456386216586847059251190246918003820,15612209517943605191394862202922440310777486445,15612209523925131172426983630989572082039037038,70000534776886871162562466289579186680384895430809272163990821970062443151378985835171760194391546991,109617440305272269612466644128948348147298585484400,128617809089700860333219428829049656055407378111605,9244375313765968602896380110397918853172734368122965007478,4961077789709088819756410569849516814822457746616255908024007530781815,305892915610443749014707320,691534197289090749127813928426111381806203,37339633152170874707070,766314276831232953072145159837624672947475882582121603,211586961295173613380836484,276871612173775768615230598,226095842306254599969643659,15543048392039251724259372491868676273538057811290511373606833841522092335180492479630,1043083781081821185841664071394723754008053255072146939816430851744401307866924979284092034191,20528215264399031815354683161713808,2268132247813176961412035648657,28272963785682588199266961864229840449032056221232212110020947311527369876,2228535090779325331316591238294,1897362867153653177415311478931576790729134348897708776619343121269801618766732442,2505892904176598281485359750300,305886274782577214113619101,85075865770822369042751486915555171488,2535609513881102575485661977761,691534862065506381993547226121776928300251,15543085437363857269354402831992600241798911713332855315769478225725750784775412423932,307104349142298525773634863,3109858921414614328486222699824,10304078168249422613473980783992115,461847149182795861154798909,1897341152050777287486736977238766749855198744570340998136637717337190443808202066,1128483882054815427291976250097356114758292156196822375,137753666422673856860522377429902136530600011210125,2139382856949714265776266059151,696982698705854903083654755735878830333328,3070244840157428127491186433425,4316031303732320324158857435616023886352878099536690027926,2228535090779487476296339365271,3109858921414632362679431142808,307092543171918399801236889,3783299521305050677263940296090,1897335724296486446855894517772612008951721632703518458725370616029602531377061276,272038565226472660842093981,15543018724837193972306708829554385636383818252977012525604708538259112534570131430817,4697622765809592481794271024786343062954488562870692528397931616648156613325913536708827417585550417938095577,173312846961817614480800778563299503729348022502759013061847281517131268347191633447189875346998103277225886751423360406660062684,1419778842311209897826870284715847059877403927100796352572404973871469485182424282905220759677950413446765057055309698829379823214047,6394115465182732900732932680805100352653914711116847824141795635974637346776532434788831534291484096113639920663000140123124665328123369515010235878,38483164221368244277873809473046748349362945059864143624552127639594046503736800019466298570812767409618377678335]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4932535787921980079152112969466463119911254696074404973290639598688454753494221219751270405758426137906042769387977643080457657856243213065832053946781466545728847143060424876358475431718318498025133222276500684000376661036623629268618707992276739537254467699399619079134633909381657092850275571484411215524334838028181743340617384820832751184391368437569936964329467777311758074030636583919123993329102070318749837036508963423290594690413640992344512913716008710285548589357354589990744006281866969702691497684487166677194862247595896070094206686426783644159357693990734531144831665628360984435306828530180730603480804531045965143787515311438366784118922713188562168790210877909064524813642557821500913138030596748069849439687604683906045133797160429292991197865264035344652821200706103556112168065359475014761615694560998918769058376526592156401357213356519790827995724997551053241900561536133269102930662439746240992622247819385890120244459766210176866552520161430613369465042730533918856191703728376168370693932050638878334113952799689241165950421993705687811057213768552231670130747814798232454111781111080155048568430453986049892750662264275163400999691000003710293972467725158121862948914376221165755962498715862521629320179156718739326959106186151466968651363170136193342676123765388259023238725230936807274942346015084251838203729750934827734366100421269518759408916515680288986688104012166566975120677934742284458025553387043059176738567284768418871184660190186430590650575545446759351756182448252302994635409398636106852664304696767980946070397964726234127243782000893225369552747186268496930530740105919925469118576729933935940656786163028564892745594210743345488651204383037491527131937219577156678814447308013263930516083923720200109862654211664385938299788571450874111270310984925335779821786730251099842079008622594027369562134336028382602207920888764944656021944912333727011869317476347216880888529054054947487470898413353571443760473582521505234150936956758694421391188972902857752262806702925638517680879782364081408070413421503631459676327757037927098218963445907419857652420104670923868573688327207309213812104635308654086691476485450019785207934264923512513805129413615797145895308351482717399427914944927929778242214833875521396344522428451845456757727430192434164085837746387317839400877362054769794364464082785373674911344956095455871710353060596132792358772945562316905351652174149027355988345170688502652473448319916060821241088819184829683610542473908949399913670626163407518224739339684925249375061670819185679903040798385399008244618109396119356293244350495733942593278170080093234568493677398736238758550334857278793323734953354039032747825868569936742962910298346679831360231422553441551407239842623966585549110618315115551230287702068206737485281352014023661504923890273087854344181126595540915106876891960365497681489963458755820558407910975197276520875784584658976320814138772779760694399224065878814950162277157607071675332112910142766240539161554582717657658682296871993998080087292500094831640361729518146069267494162814022402496438051702509641168312811074614984941394309987073813247782202378780664716928134239910819642619954009576326856486073542689320202446814064417946702880329117309997308966235835789146896180174987206959755735862141)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [231609027349935235113935359701621487262988157756381188654608783462538024853170,10385851542738602978499239236574925,19797890041790804217986280237178576,25680462072496139050706,1822460533715320677875035840211,374785747035486605189783253,461828554846755158048349911,3080149569840360739476366958296,1897333915045119075384521576652750186546997928749314526182528843308224056547778267,2525695107773648283055474548444,2525695110135119790055116447453,231607702214636651325614612443630493658676335157748142385769679929196403400415,3783299521305050719057461845729,37340209683300512243427,127329320197777029512815132127661588479204522308228237737607745110308235172075381833244390,309522645611292308568743655,379621450331966117467987688,276871169560024181851692777,2535609513880958484486842883818,305885389230764286928854764,309522645737434879845342957,231612119938956637671176575549441888795452362103516324962502260335227282824943,32322569069099636367088,37487819466750415642354,220050179073383096072576755,249913038346299138246847882733287087860,30587141469525158161012652778725110,81853548034146537164906132677528591316206136336119,307094019487905049405660921,275666374730075200696229626,307100806844889060970700539,231611678348552986195811453011550365127974025343469954222211961507541297307390,127329077127008827423210130755072766733203719213415903357023929663002779658461679998377729,1897362866380698026495170819738549001802761729171561811763615993146671029963104007,19960089892662723320120210279309066,2535609513438380717723344641803,2535607095586705494853691023116,1897366486208783798615526515285769792170774110104535983818064677487835485710491406,25962752060549764262578407898849039,33650122190237037895441,305885831898583260891946770,231612120127692721797456534843634856155026203400265198281606309305412207157012,213351478877943934578174558548930469659,275666523384999464892768029,2416716485631804297076852039454,249905248999749882156749792217692643103,94229995296,23203720390355915493850629102051174,309522645521213707139391356,309522350535468914121023358,309522350535444721643167615,231611678119342428883705014518014744918481767539267479112502135910382747688834,51426725787409643607677621586740823909752739816086392841543594,276871169560024183193870251,28558900526089675518206931089727405,1897366486981900704275339707825457492101332329909073040151161797039177475730349999,231605383093062749248859898166517989878109943276081090760782175818271194783665,2416697142818690463012472659890,127330109362550333948201663830644270963265540913781422764010478046619186670338974774370229,30587141411496276097637285905604534,307093872184388361979371448,3109849250450797303408620380090,1897367389840144147989347460445403543006574763736557016484421682763701873940537277,3723878398533872686337485447103,2535609513881102575481635446720,1916655063575693999298098441904903649042370,309522645737417289002295235,139579116047406914187329197901857014482057622167494,3109815400085126236027799543751,3109815400085126236027799642056,3119687488328099291270843736009,45749042318667342389195,2822581878899608025295053922252,127326405883168746118074760651968100852117801922696359427571216081959159235936507624890319,34683914569881133916112,3783299521305122741461758975954,295010370147117773816504276,4209143639198070324807473799125,191031531319292801675960279,1897367392932692734412636105233639955722531011542920687052074613105283422508457945,3109849250008075445639591141338,15543233672049331545424444764847949222585329696136599809826393566953301897594220224475,127326405883168746118074760651968100840143718695801164620834507796092530118618987632926684,103082735135855459307326455859972332320880934566361804179959676923144226504348575882555993961628114909,355546171127938233647717588736908034860380821601462974756466827900218438197214,362783176705270495861690775299951029101210195643065510008932926900713008799711,366401679493936626968677368581472526221624882663866777635165976400960294100960,358260048219437831977957533698049157700719088556214228077162341740438608584673,362783176705270495861690775299951029101237447332215812609953653615747715211234,355546171127938233647717588736908034860408073290613277357487554615253144608739,359164673916604364754704182018429531980795508622264242382699877400465723498468,2934866315013634719563428116054418699884307114317846713739413355236213502392573925,127326405883168746118074760651968100852117801610475030301160237692198692873535676123062246,6752669206043074788662793802656292779236437550738610357941815634465810378411406682798533182726650885698625511,11748971755482000371540818652412242411118563076961333087450463130554179698274015611280365837295592,127326405883168746118074760651968100852122186650659361594718489239261571521211510695337961,43732916042411844723871769250250152215241781856566977958242710622699429866,620380932233195973866389916405537465131043310003288683843380518911]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 582580275477111493999966088228333140355682155316871049389009279525743406803198295788512143768178815974201994177998313580727562216593746265110169158776913773774441528853350344920598109322701244736153709642667480487545182810305290428618467627100536054038021467232893284326463542462655942183410573525021925418500399985438311297665866578183882037407638880266275563744496656955418077475725905124874546545446792662692923463105104370869540600374958910180453934207754887283047100789208917728442568601266378731637607202986805294990060529865172040146430393490019708421913476406384529519918333202994690529789249441880969279274697375290057977104502519432278330883397923003418613195680033351624891218894569107658651714140728484405833330692206442233799953491693910874565703663469108535017506129232618028990169789533764663976046123166138988542240005299299932579991971131692669918105110194058651227642324470169823709716391489489741292322145932551363284567306952947319464159311474878410032171535536308588119111160032780764448792218681873843706638024185782321774698524707117615983720986223430583418529297561774045120157606924131937063504060619896949621010121668400478046300181340914313464592851818146040367538623250767022787508319287344430531339576523579556928242151169666681219021839038763978314399697838110572807712816648048478280045751232866608528038325373155164437721129256734311094278223087067168196132756890855572142036640588636439161939702917035613358072858660507050657348629202184100134729714355772637499758070813170819790810826541657601463232557698092168973231182374395075183890316789022823887023002567167690170066044487343504051249581124951462634219622519769648930526248119410936761755788805812506456530318909650606734189550634488567636720499328612761326947986738300730402020661400930847810733287040736743109421321767138409827502483541786641814487234230586717787498376546625633034645820899424257898412185600328854422848590515494880650496102665622066368321166482780895489230412728709570087992087072259636721703130577638444161018458584616689269931709710642420021004239340173405807552904142962173049199109819080924592885446351013940746244175732052140399938724776524660697046635318312237379348703690823388762050833431742758483597556551685358374804603995233732578043638969920238065807278033741962840123768468577574258984894675605466727488041496552559132876864519731396041728516247483902534202579673716067345448516613834912320043273232451796788908937316387472006112816122432312157800572885371305844572995871659331739438164724660598746958031709923518869844943795360052324161452233217167541548444176591772011658708395581202547491607741141007443423357920297570040186110148598674164925569497059344549845601380621162676836473941176066174534527969088493538156718367618730665534091660192268449712167918491561656863296892415967606593390945188073372031686776609846448152006189771217660405924233801991722248783196958004564376542903026279247728287001128031358176809731805800039813804566182203154273881698356150179687856017294324286404427349489401883981875832055273087901336800772317928659583244471351071467665188133651388723176361413163554887557967586698385346412807368380623552915520240264339813705)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [12583341691388605872476374006398208616335289761502992415818281053875770011849824833925508822671362,51428221643736196228824766850837271410890765648604363798519811,295009779797226828402892805,29856974723800339718409384119148551,56377825827973983313935,3723877189607782855722345996304,855678739088542116979986613563546385800686870183954258456172769659130142074381076058195089203658785759257,15543085413842484796187802102406256291695082545057814118998056368873450248546151833626,1802649865275917742887087382556,788460149280562729376668543634252713880801800046222870286115317504307994166008816772243639159875965984801,227304768017763045266858018,79292173474836070008807113457634720433736659574822,85858135678189240402893000821421064068724323514481934299813568905773390496436766568875942426972463144,25962752079892577376419072032874537,2416686261453242200233012404280,16771401880280056711993828940915457545364840546,6917765252980145542312905329938534497298621562960521147263599182275407039074558859037465781025603641260843108,2416686261453242209030447603813,162181069680249471591675178198050218089,162183990386848896540987624657358168172,33059159596418252841070,220045751854805405780189295,154209109150353388801793822260113711216,1822460534305670535827316449393,31732093114755835895922,411052931922660649335398515,252418841650953497098599680213545366928562241508626847408824917143170807111796,1897348393142215416995631716076995357414658571645222143143139121805292076394258550,222464932326323257011380343,4040782583748739252703300100217,28558900518836120564490359022723195,26043881727983313431868122499686527,25962682755250377395123677681918083,25962128096456822802567497016451205,950852806093569372071737761931,25962752021863400147132920974188685,3070215825937757376390993780883,26861594019615182004373,513810151120622790387409046,274490611761449387114373338842778411162,1897341152050669446053358466675683223970609421119703421440055209942188560617054363,22433835009961551110300,309522350427382523064328350,26861305789239030292639,274490611761449387114373297056504291490,5709518932262241315602464264299583217519501476,3451289533457664835608211235641177680247173614482184614082846242283685,127329077401227111925743516099897399782642988997147663336227242680800302060736118698975398,37635321559668350361767,309522645611279106643566760,127330230586663587001999185130685817955711478464149879019214379621898678235846909447020716,25962752079892577376412467714367661,1742413213046609564559532923259872653254830,302264663042668083249225903,30587141479201287606885084151324849,257528946742000473761554610,233954513050324844248396358249540526259,231609579934539697454699208047706697402110372046580763531017449319737253077172,3179184781247746828859532419253,11240729933503198453111586606630461456648249530,2416677798529620899475105620363,15543129897002995859019241555504507842646346384259193196326167977894646227869696434583,2337507670653596743769121792412,15542952021355904277313493245661765934798011802004809209825317611875087044018061615520,162180582872692704464125499089056637346,1897311298519239418082734529759961533478819124667663700215301623539518334313603494,31436566948994058133929,1792741509553738363145053381038,144901268014102835470890397018098180527,2297839180797813474023931683248,229721734285345357396648371,4327667673929899754250381873727192297420333833856487463166162984192661866450066129933263627012310227916325567924873142708,20446778552776890724535598531355062,231611678348521727635436175497193787769721851944746109489609666423237924266427,1822452069758609631605758140860,1897351107019603527020151748652867922383799598563010922979530846965163992741224893,304682955638128525574447550,1241498957880827760474425065249342722187711,127326405942455201758588420015746047409014801957641230653518999945883630847369600597664196,17282643431280419404746526927561158,1897311298850523242728480822395979660277696450978447452254926775956402210908053961,2248670961509874850176664857702510758207954,1043057916994918368199268439260922682082469319100687098833107706749518451758193408699195924947,231612229760240145935532729428341583699352255526978982821104498214521405350357,28272788618431853854143801106774478283806971214205645712436340014470570476,231605383093062749650594391272332056459136190126263861125423799082213880635888,25962752079892577412450068075094513,10304672454430092307594128318243314,30992789678531565876379096182628851,127328713121148046291879175519004808598622035446295282828765731504971744657332203022098933,37486918606071883735543,231610573637705950830624050815237684955413574064537716098861052372334458872312,307089590593983898610049529,3486222926243858164775181656573,257528356446190115055903231]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5934816456049314896678121247839326182620906569558387498668842330795689598678397184089524388956417624296103932195424468307456052853996491969642542730054684343683900408188724191287863523492362539444062492973169857972702020174739741981217634010721234279493638509219722750448366380806466094348529343853281169423295396090787314083669081087478480077557731193692921006053285677013076353538363404303503286845290665816459744445178503070048170366641334176623073846175562731937115981228405118157553117187776666777997515430151741409737327662295124661414461780561089248591074310207856532143782514670291321514522837670568817964794943128763658426775651880355241194350953545097856517004067025521015371190029157891272891868748519585134583345900180030237964338202712622552087599035058794573474100445553755608288754878044789909543207473323099702467550452276319128852563169623836545154736039884010442591865472596561286661422570912288774177483263412870337248060424359343970961660523246527445989308854850655508687113211044237864677969409150894717389072800883290847448369123010114483057029119184424080519649975550590259768519740487555020311673440649131893157339060512296138261943725134779606581049536643760228083341129248713202723244523723281440265991716050308530798063129893104865570340205040530536698703031290399791278413113450425780938025759995786426852517402445538410420233515397941513111652579964625035943016239455788080582526313861997881823228222958952058626118604831411488080022151660368731222388093048452357746551859568380718797034183948047119796586287227645345974675082669518801662266666098795892204933907193784128773231302982410189042628896393821141562594392501830686825498217079280034764408499135976460505229021702962751649866502768179095171472722577930506227172511425598316266099784335518415712844222900188485901040660328427446417826581099724075606703376761486478505829951717975152984628745281243565794089331415620407791816116919538105421660976503990571159730412689941193918149096195230351369101983023056734908590792866744656682393119455780963646067359906562279180692689085376968641448320182303466441105177097729949222324033702367637579504266420245467514904512112436369170712091216357566511894771628800274289011236309212242269167892637416041115577832953393323853255998820940126412410085319587103590611630051808359818509101122456934334387937928608070921008960702647483917677480857535127114645025996153286151411137651425678836366111881545534464300373176203821588919112516452610796246796756031126674949236700979724706952450169679510609953757231753779621648073507753583454722588444714288305834409274559740972401513490064746564594030604346996406359960706008443392568839543096260362066033345544366535226880524672976559771068169063296255017703782524724459076181308209415581195766882286251751163057706950814061444660095791147525047407260736489699198438018585647383249856242652828043832415601385845602263194198540636876357831547434335381420162116609211952160799658741259529898231114068664222884800636671514080103120019530812736692846634201321046101186528168089584315085868099151385852810979904801355143118028987703074132815808109758285877516961753126243171483022530082310619827895818344745187632180865297352218057244151656)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15543100235230569753809830414437593595361782130543932866194882607654251574037152965120,1897351102933405679427280464422575208750621807011003112412468515803719551150891523,20446778552776890976761374972977671,168831753433968778647455647635223814665,18256347675284002096995674394075672,2535609512109836822241314644506,573427154089863294669509707440283856181552337373267395937234651090493915459652326137294739180237774594595,3451289527230779914104623917916074572425168529708648013174524005491237,3451289532051594046881594744541960849448656337275256994522902511395367,3451289533256797580075837451198432418704528289166909239859997137871400,27747164064665387049515,34831578539479455081004,308307963849053923833487917,308310325320560923475386926,305891440447448977056440879,295004613916182279050863152,285340291827831633759871537,425564321925098646422987314,3169263123504034425896656478771,28272141490852386431957323153360846735734398208772443985037084848903070260,10385802025136883935279261779665461,80425190378338619327539685331330441782,3783299521305104720459468743223,33507134947786305012361049418703416,8276074915343750101992632363328057,8276074915343749669611879468180026,85080895838114635157125884663571358267,658865096222756314784053004264524372419133,104452971080144301389158522163518832438025159951678738660404738675730209209264551000459729339230134846,28272990836139839948132508020015402853323064666019333456359188498236744257,33797804233626825138755,14168810935221840749125,1897366484441451400490260288740246385803572576631512973154324864113721015192691271,28272141490852386456477252172590635701188192464940122941112243715140657737,11240566596635576747268362845350888906586628683,4090226434055945436083524837965,15543085437365182485545990859262731565444463622523091649336013368078992974146018648655,249913362864852796526000706704977437265,307093872292432967836312147,309519988901836724865344085,25962752096817538833002877651034710,2169089789344289188200529371742,270826244232986203454743141,2476177510334555939558418129510,15543085424699097562952711524658018915206560365760805168953103881908570015785410273904,2476107384224384177762053464689,309522350535431527503635058,573427154089863294669509707440283856181552337373267410903011417358939797865385013152032860456987014668915,85080409377227024261376313574648881780,309522350427358332196889206,15700944332681537908748424962562422302550434425,84415795448678549124482317057082794709,3109852884902137712962876285654,3654553748068741149434301129450,83315585052708375332038942665279601670453260722937,231612009511033194795080355984147269757859356870542220209822816897854316913470,1897365580588749814923793967148762782258003665362813639658857991928411358088405825,10170130797198233463112603059986199988653269830,2535609513438380752912012747591,3451189147636060263138333483177683519939870158852966947638540705375198,8544730456022371272288407385749756344416540589951540989781019244927663566699394124987699453699057,70000434660637233776748551440313136617495061716145918005790265730204056303715025878304602558321959930,15543241090884010982165033153774704052152420401681676902902657302777591316278330434555,127330230897927197435307342003926204849662859764557822705549070116642843489740175761646591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4349323814083995734708364856450370466038781929283186831273334709791288018744459543100805109089564702686157098003075949257187244915151762081953051571824704293231113156632792504255142811172774022591295367153428785002053372817498880240084169475886440804161707699133708606588872511580533281715231263008222511573711321173771348150386421909376229569047183230227419467283885379903170779274987149036071217265340805537872179731237305509667650050285385018376149525232757380118361951114198404934909075986356196609403294510323545768587857649528862841197133357003368916095812390875193561480446854892067844821834987051338889010999226810280364398422800104053114825678757785149317690900076500424726008400184364905511603475739331208075614120171959985944925087150071553857207469667599270954678267614677515018642760391672957792880325217417324321822664353546822269897769010246526321469277157035203464589236742782059062820020002152504158127924992536322855478065010982968630791091784459498212337227515424605709892182821221531328927556622636439596751990481977205309901608318559672360534095309420140958765591513365035116193168590904101521747972385073738643345725368793560195507793788469770482105542395259012947867318683700010024709625274914005969724160112483724376220102011216875280662616133061174126304545074420376153019329469466828735677344904091594862882347480771320547089777401299767315925147424296694394645600393023492037708631086327389519246040991765211256933311567599956727861874028992085226301183612275632399348055800159716800144701545131416006683409535319321621642913220516024423271780180472848810856318687021271074386021210059302236735962468942143088206473320806353956258415078334396495245806997895585530876260341825886763246387075390050320443816930601872436271916948645682191458475520619426241265088084445174751401904933537929526087615503031895916580908531594439192209904424666220127815766072026049298372846584736411983920087671073929488741382937536088113130739381409649972013346043186210706415429622146834689025224319506631319282527534185884071230639926734290348343941460323486379952307289295261642054706607363219262677124389068282274345677706383132490676231260656458906710422807045709936341667119514403604739843339187188107464927720450365069232468991806114361039564139276503979394061297444526274889776010375651995483343344709396890703794650614714186388735897603400283393771158587790755316134004301485565214022372686739614822608520248664215492430394174820111765498634338917106317304679955684242400816742702040514567945424287559213761429896908344767745994142420933342202365978421486008664812317682053539828501043931031983083586306033775151054086711729742522737889622113088633493967718774750784875796852607982140630140450957928112178246087298150623294919034660227863565826274753250931405840017947930502777718636536452205379022839730372051324687313083296090343889923301051246281913332672104604814478744184763891080387606827782958021146943341966682864573881653173191359136695735563922767598720225328074728405746361936473153844555235249167787074597134510747041528934510299175951655959977038703595324277822204876207455238)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [231612008904357048637491531516153990823646746858515681618160422482151469753352,421287737650459801896176723326033402506519754826464505627530929604,3723878398533872721526152504774,28272748148895181748671071449863718525757835153380384396880191748060390855,308310325320560923475486152,2159197151871067814095174739404,2297896001934756937470709081549,1916619181235539295501516719062795691140560,336095397918854265183118802,295005647204103772118820307,295005056854223827994551765,2971186666981141018193452115414,70455412472758985807693058785398695383,1043087760153461228346852783053047992807126614785562813720679462094227122739957960783195710939,33797804220431612356060,1361291651836667374627295466815746541364702,25477222232008273078274923757905376,275656339322847180016231905,273244834823031467629716965,1372180684819442497272825006425504413001190,315254382373659458598151221673742181816592042073997312475014221289344302266850928597940864306512240016744230119450095,288967363785965592708916721,70000534768736238698188289920529872604537506936985682763694159937013500036203156913684331229178930677,1822459324789465032247671530999,8544942334622279243339617883547270655524700723757074431580058800856882975691979564424243689989630,24340010752750362258767644132255231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 216372607088328776750217857185103816599301671108674472791990738941333129495233372132100876688650831376701537538221972741385761147774347562567168102068346057959029326393314258634098241342748454479505035757442397396896260737050326222394189002353919749741610438355523282833925799042800043681318679431031788981285606977083807902470883626397167325265625652756185697267420019289549275941457652561258528480163596234149767879325765040773103676356232026433477579567230101133217241919020591699140857264072486958837318247466783901444982569371649417367408044740331647738282912467937133928902192573993314348230223585164355489156031069022323868888056560355444417952656243488613133550933354718069186557699258244015068500120993195268204129613566365296330648352887075156350517849526962191849098690172057139811530380970267417760150014750611717019511609614553405102453709384357632259715904566643790753516784881992716456296534428773892340046436783650035280345053728464038976052244269821404599146903695822254674131608282758340447620109348858955477680636028297972683975174469309153708587222525449626926630184892460356998836275804826549365209505917386405917389382563184836643101679675523899020648954689713820160739804403990889970092327809490518048059427031903645952370999569603560724094691199926759271627705213811895609616540158621148263741023152124874825403235206872117946133213415278634911639554762210927126159065408318216237903648845761999702790094871185350477819825417832588650051567551980547995443801480635675420795422131745919017799413558907258077911212610913840064943842622320759883913756665769481616219365604497809506160772916340895603252907779117175620998926093570459380330903122893416851484039443509387490409400169871652190356276144576635122658381286026596519274500833066993041997341739640514726601415379544266172017306820918707083258754946645968884988234417726372928632938092720873904237119437871344667411639796325610503146747678728604563148040668834031280384131730945345054368379013345210046478995992364166571407718065113304178398060943589862659500942345874606388628801759991843552311719109030140391577874407926140503775941782210946174745251631728002279298024704081393237067898827719489445758147925372425530489636267309490501506629915514464345157441884205589378271426315912286843972767707321429270755689914156027255643183146988911349742583037234049007998781547369833375086350518899257365160401159040204350951123207718854338557764292704668501467623848244613888289589907141081734946272641317014439665096021006154327736280071429082567097099152756959047647538425697309934910221225504018671474133868892559763419656058685533693641646930675504198264687350416098884349095684641205773668077502907405082413597078815410367358059146042049510866954925525609966056206874278660831692410883701551454685067059840206705729747258538582549129376414932372956262657560682148233776565854334590150586181101816040)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2476164204180790063687216735745,2416744297419774144175472289284,2080014525801965721247528984259043729516061,127326405883168746118074760651968100804222931364241136290079219098453722047476362010371614,29856974723800339592255804840257055,3783299521305122776650426033698,28272141490852386431957323153361004642704278454323463061564505207901955632,70000534785034515801832049838379624360200476989747845950199638117561390715952082127554136950948406838,2287990063768834666013166675524,15543055790065884003615763846887477849509667705309803034336183790545430061694084621893,1306838495002627783661404677102453683693128,5211402292801002223134034289619004949093149886967248016939314464682320999691700365014610448901828601786705487,309522350157131355680286288,3138889131154653661585979077023686343558736944697031468636,3109852876342722333381017642590,231605383093062748445219209594393448485838652365184450546174476212849280034399,307093872112330767941445262,15543159520779817547935692284866889527984156263952089265340139928683127271267362580240,15543159520779817547935691280211828847641463116527587939699541259301332260337784203025,383170292175554483747653374970550822780598038802736926,28272950305707647538738327882273080190903712446295442513209231311694112543,1897358344025167344751427745663031740307393128090674416877094627107830813565036324,212697088056339299059572124836590790437,80427462354872499639150133709969991463,80427462354872499639222193505715136298,16414949239452944262379720301082808883721873197,168826073358898451947907845364857415471,15543241090885226107450608779473603175604254907818111053624705153753847543136321972016,4549820300882863957386880101139826084845659955,475958474616936221596991174505810483145809456291129159,4558181610442860361,1383056427469539384845203445799097868920650,231612341010476524183645305653386715932103754750370067752747684200965343192907,229723357364614671102093137,1897368296122260437751859491558136676473266244245535781133490254195678315398735858,2040887993745017590238166244089027512775215056726067239027439896943610504234560781494084851188510432359220341796199061814524701616127]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5865617253482069478151143315193928990651655392304718265402146949511389793894989676173933565818520150596970993842481404097308692759726439000218110675382478014015042817283891595400267398590832479340278733962372345274622386688997961833610520818865283397633910184036672137850296659686751346979993979277473440490914320059683228275754147124351452792912540932723455606306357719512892529052761154566328294726896176432545855301263837776266026788839385147542650213025274878338873955169321443237962602517163965448218032299610961524616503150698595794488008734630771168493947444943193100684378539739806451517124729723633274160273376487360913746513061663022080490917812246721905509852851988350364263186973825607458363194503962444559606537981398607433151375017091030502690313561239494668745480479821263924478509697732720884645279777966612446553596015143969455475558107410150272195431879882475925446067384132377865546712649866747069549283134555793977782650470784803857697174752929754443311905974808493827672355655384204441220699846216925227702133468197575307224587630294513649223030248957300091978909561767425765644411263489959519099123665733327704045270265399000404489901409519836885921673345424014428725822786933344395111028082738520281811884277834598184294927693027350232955557809299974767509006105224097020090475102387910676060588879401839025111605151818150396988743921834112151039081929729709850406656781660631092350970966551274322128665012075815427473679250762321327741111941621990456372461581715790048614037677579249306524543977382807671097982629959156138998165120471091073510753417847395552889845991402869738667409469977647194224795141809807713266563923984503938703803592753218072848453811449798776246982676642238483622005710214994656711160603011637083150395594316240525820829714465762840012806898637301775014257656477911000013272973519937381376946844382955861238395008414167029719943811729884415078660167369404078968092613761396137682014810636463167156273822554060887591408089164431941235445945394953331001722714392460023097737162407885483868309256740054107423889232987896722194628060541984797451800753204380554216956770110895037904267082058695610306563613041616207646881331716246171231776516123886731407738488073422073745137654715706009712011780269168039798443757145677546749161610984729409467194700157225075567311616544862800752704113766438342657952097385460865277905051305765210885204904579978514401544780635156301808632688819777851018710384340034046989766276942994215533272214288196674919135401012078185184742562993966911264127772045336237189627547692761701756268650675704892771519732583316436937162575177817970500233976481626571603531010674548474570867663604817625443889692795709228247144074656696656231500930299977449381650068009596103230690161361966185014035124717303243033316092154512472511508203439513110040965313514459202760498884827700053884948706242307359121753713033032415335679928559167037343349307130536891858623709071851716640816300036477141031457131968)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25475964284228668315058909844973660,2505862679259589916954194651358,28272788546027644634899559880182558073119670623428907269774344690032617771,70000468035447103121878833528581139580367747381319030784295632474719051190267404884770770796274723143,13827790605758859800289282011033138505514199373,3451189146832566685157204416557976925317370574384264408494298232695118,3110008827773452620544554740047,23041778053987071111786897221495121,5761841950521149500461051598676634475323307280225972761149721142405492623728296521504335180738916611621333331,25152703707364066454586232329152853,15543100268704481382311639224127255514729143398589539047067276976694026554957770959191,170160981320802880477821166983538059618,28272141490852386431957323153360846735734398208772443984856940863808252259,231605383093062749650667980989847151661229155595032449994238001587680678160740,425574947808184233476794725,18499736590530773621099648954542439,23319422840687685445993,379619974628471217819822442,213349856354515998466567698872810678641,2047347418577496177410013833326671870896499,1350402616338675437877422097699664854395255,19797969280834093634738913020619128,696978714916436845672630346131976739400057,162184964348592895055781212849294813566,29856974723799454148540266781780352,696973397761173752458366444040302439180673,256315592190391944733567362,220049883060782388338895235,28558900509164714061609924083755397,2971186667128732985183248460169,658863766751371575937848275891231029766540,3723878399419406447471489755533,220049883060782391560120719,2047287606887389980288792755624668050532753,218840959114889518749460882,127330231016531771609667765803131108081316210060831078276873120416612015097043741750241684,1897366486208743358691307331757614959900690909122558527349750856326827731049163158,127330230949832814331882135995319423450145888565601773783061661960213336902312012031109570,15543241082743373896167483322832228775471683964648666947799928425319846145768284924360,272033695033774018862721502,15543241082743373896139507736660666080868465487004844212214221974515538937722474244601,127330230949829195829012576860174526367832028783466839745215909397432557066729547126188543]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 81382501599809564341429802390851390677929272722267810033202554383850374623978718587631144027410356716321954927305806668431098967011624202798951020794421467945007480536273519487748389678779149565231790376637708375376269613145198419912632910299218289230930852645222306695270229849599731248025977560691207534362110433649096843231928912900602437310237020192642552672461430688513385070292362756499984924081612258693691093601437842464906658035890673642009410791201235954511333757810805806081618229045839299191482382455839742438342416113623476867027693520606484115085493024189028353090733409202885059057478693469241315887537045897543455894568941904071905393191866763787568056858763953862666803560934147393806881808252657834726868396748154035352593496345785066428268472475282931183481024980687381337247024693379923809726458345234408413460135886432550471635454630143356940917967410607551445274032732080138064650272960675790730602383062327724923100985620517814800620425491153593626663829653925992137591550995338418178536055342239606199731352036246401116162646960057472982327049281573590585180369321752065916832953287906796413537755960388481947984594307274378400519045087724224216499896698042297533482391538332868159175212858532891432840976029277892832470325141918197229294918524964398063260599103246165779858205955267643917046422076105285283232784982087870454988424915287404418144035607254474869133469449673512103494733291806213076675201774290930034424577154257554010647565020478828263095648938275100937837475820249276484924716069256611336194186724784712567566998509918755019038988562559372418644544141447293120153110907026742317822723381400484422257104507255545679247410871355009412205123989251781119224230447471645583728625800535028328558823867379502696911067262387420210672525457321698190211863559012845156762649047852773978402706552750158574323659180355133557745030374348677842540752382849584656239450098035046810219041766097884262195003535482824842704626311682631074518565779328530931146955801014392380410724853797687720824946145684887045575321519726818779956425384793871425126920928098840460920995193551651361800507845421592670091597557510455953545341693879837912228083553733947666050595361431867679657939161058287063753649641188576838857723126780918826500536908060404769706552430640360282590132669242151811174183804998998115016237431377268469531410718845019541447872320316702227964035753027538762497181343976732815228535376599880599009090160965660603356543279173540672172318722279567848642507046399693897853916548043998327503660500580795023465272280101915555504872955732646547616170804008162627238192837826562403428041956676550714141778863249822172532705487041151707047716802532776214048492141273603172356583468227552405703028687130071100979478987095833610424127307583971733741277371715487380904957673455663752196395343099661352160919827825277952100122330084483127424189500785775532350890658808568486762408762401690325629884763379521)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309518217960358054099692170,15543241090884011319177530931546944625346055582833766480393137292975689303865722579597,93547390229528604213913237796607965336696905837309,231612340633037271646956327803792202087303974834451902591978514873453474917194,127330109599711532717046121176914290160371980409332075510132572393925892758050364577459021,3724022261739514609115563043662,14273467943635498026315782067269176994605443942,10680978268857219846879346019083605050725922740188252152357439694779589757417162414500865565961071,8544987157868860705052232385648782904713776507568088511219542777290003713494905963537711368153982,19428586290553192558604848884283221979410825110983812338688235942940197160009348328325,70000534797254743945482255335189453850716154512642073012580951890245817205954403722139145665835346872,1043089252669434904237488235844477712400152361923275598435578913204405440139931932540057594861,8544987157868860705052232385648782904713702938797910696087289266921348275025871694448991453228016,15543241080027950368602653065485623190800859976147209529855936536431667723077046676470,21156363475812148336942181735764094877059035607650877276592574094206313465008122822160759613333267829478437089255879212215295]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9916842025214531760084328058740394307963372550839338711780567808306982302344503516920784278036213195396065953131406663070884800872068843731952415351144322251544277290875929920463795506431699653789500682837384737679578437373964698883489054128034272599757025453062247549699289709058176280766997540164552300413363873012958171546372533119581284957551566180603769327582402933519563482400485319582965438441113917912459394506346672376065485843268627195813712441565467688927436004371978835189144503404915643450669704119324616050653481184236100420267487342610336025795768479754542038056113188962363444043688030250343495016873075294682207808340313832914538829618383745248919495867846835857173269213189832989262688996488076282765915875749723369835350011436640604447490846800880628717083771422951996697360602570998979359854785033889495179652247050965648340592176986983427234413871614921139513812089665689614856186278673934394229024091849076030078978769893074554576972017489043999807570984045546926663858155295340381175060988732314655685401118584887817938175530292883918926449486769664084146588400061223987029941672535309163890360544468550888799815719023899289735730674663110868338792832209000123787498644728314744623066934807186642735701617283917011530943720465642404826025459868502717255757668528320661582743031097898194047902501428050642819004089428952082080438331551220513206285220888283368648150928499947875444110893427318563946334923213166874906282321622187916948953924989265462264104936983503868114160623948846889808383149135927612690411372233358927555088701485615795722884274706694075229568942161392394777202966719591482771606412055431930139649838646983311198982532543251470419702498104066901395961770566663738094045640250955819468652345047584735780290615231049110790425626172526952985125254172822494753314885994808037037598724715728658850347853120002377640666214637846917854641828319599054622840121018204126965668218034497646801798867649975794398202772046685924518864552455461120854062497366573425018977346442860831977146284196853166540536838498903648406384519423575006833241971242379624378228293426001997440344160167198354021604760279140257084007620905279868834842257843262704035871850617277663561497756172603068117052392506768639678466744876721885577336970453800712496958809980911485507758401536819444403248135360019325810631459914532569853266181150806379070673769991190362359823616083808162143656846152411140978576190373248301623247760531305874179405103124729344012636598788501177904805865236266653279202940196685215405529345168097597977200264630252894942822180379379552008130157758050164934526392946273108616608826698761178241370036851336192787021608833876664551502388141606473286039790059463326815882380622821238610259614114457897823535189041214556198435256298506289409234260048983738192362391955046388283466672338558925586581220494037279296001798156107756409089340)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [84415795537810231953065727845861960965,25962752096817538851017276697521427,257527913670269359289576724,46773717399143044494347480686372710446607266491671,421287737650459801530801297638486169349792210779802968741376863704,2832594207260058843005512789465,12133042815827785082950561706269047261133057503,1742386631569917236439899680326274778934753,379621450331966111025311205,87771980062374375836718940270590775427546507709890220827454013089746252753348704738215463580835458549,2416744297419774144179230387702,231612119938974743444100954940240887713510989401793915717341206184348837916152,3451289532051594046881594566065199260992715244499503285364955378789881,2832597829757873121165511470589,62131912797136970034687]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 11993391684352345429607414103157797931509847361851817211871076916045514550546727811267775205135571530531246111062179829000081350913908651578158396957632507474553507691881051784957859475320624946941686592048730399093614006095591511473361047213421997009226277611707099966909154243772008399997267388568194249885223851805778980424539035654661035192634661439749294188565055067484849596148173833796904514038788864212094079661688738495627125995909590217617962373262339073198074393449949273684783937418185948435486009921778278099338635768342177973750982967226481339063024631401240348934500287318135499848039120690547876705513239292573975044543104265287445668028270264417400737256056612180929370114290915697896387253717370927284210810148848423707064539863344788186815742766321166254763357996638462028357962792299593315082504171078200658225664135497726269339992839156941406507710394365824723299227179285150732735417756803333286458173998016818153174658907963969649587356222433724671496503329277893210669000863742267944340254533907199998941943001896771992781274040153232356819346628640594801486307114805207464614980007019804447690184405117067345591675857202212421549820509654235194284768361214792508583537643428421435044677192592669109649934209660877775965796135804564643101459244207924716936422762226232300343083821312133292627123682179660338046233598950738534844812891277602504363804045075902626638415056779219334406034621070278349977163182558336306904575120175517887579884716519203772366224194655638989966132256432543109792586904450611536560171685863301516446736029593774908972774893042912483316143129658177143168758675386189112749946091915209321954619145381404494541372012592258743050303377650554521133073145033715286959081456235243782298855416164080690739870436145046666369096006962425280540699801200798704578461106111112747455906174249643936873442318943470070661789881077251329168697680639406901430436134933739498044433907017311088954324822077584753825680215270636071100996541395053405707888586820496634651326644358959280005633197158450743402484966810029635345792653526170773894406939964716137030502982261563159076235362742655064611012743480201019260308261111946212334333836289161388317130560107540455851955869542453898139383952829648880308881784136950762073686829616712858050852515925483826833498852999496860346415391012661430841816998430355478476276795246376707207107949371931926885049611355479541432587634842517379184393875433546240603207188157460946380626210686541581832933681433766110008259045295278098084666408545276819771093889117120253698131424787983251085638692792472931819822243840149930133964040425824645586864160949744570308993480187958473362624724579778620308508575234583933395649479818490355303455977149031227378769236025790205839977637399691827014276141195087291868391058611093713193898474281505356901717976753013576410938764300)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [25962682755250377431154673724075522,46773449806549502104435078530350984275945426693635,421287737650459800434229054755612417641280587693391651426184113679,51426725787409643607677621586740823909752739816086392841416209,421287737650459800434229054755612417641280587693391651426184113683,421287737650459800434229054736338368234197871877137736769307848212,85080409060284147959775593087632190999,3451289533457664835608211057164416091791232521706430904924899109678774,51426725787409643607677621586740823926678586788485122199826116,421287737650459800434496663678720735711896300496409517107379613381,304677644146914148392283846,30107896884559181426375,1897311298960951184277330636690681800786605479429322040777043286239852382886211272,3451189146832566709108293828972522664247764339113627604627645753372361,3451289524619432032397802979018423383257534992993500739641673702616778,3451289527230779914104623739439312983969227436932894304016576872885963,3451289533256797580075837272721670830248587196391155530702050005266124,167502525477800362327216208232658153166,43401632217765897662074900968860844099167580761897335785701517077663330003,43843343983960493744470725344046573728124451736116240525231918627986484948,11240729938820110436251250098245689695085178582,307085753671212168977493720,11240566564733861380253122686759679313037799129,231611125480834532673685069150005392487054698445498551895849403135014722252507,12750606821306677415668764912538919975344868158163908527881437826627222803865301635798306804117212,1897347484430576573376172604723086615278267093728513758192180791087993974921539293,1306838495002627783660961901197088123170530,703349847475726257380499462729081356850989658230709565570034319141295486294958071472697165617543531704035,231612230582595864425990394591801882628344313997422752041918634194608797429627,696969406425897053925368457537443566366599,1157163760963871265746595225777178763578086167962025397606134695057333150162587428550911799179,3109777922941762106782305300435,3451291170123817711105727716434080534568298809376319583630753904111596,1897311298298370035262029776751519752146955109062107006094520542862791607081644013,45058051340995632971059242375807330207758848979253963994718474613753294830,43291204276217248641475944875064411691931365082378345036596868412460675055,43843343983960493744470725344046573728127453800151975961009870350364618736,44726767516349685909262374094418032986041195748589785440070673451010928625,44285055750155089826866549719232303357084324774370880700540271900687773683,43732916042411844723871769250250141320888560614769825163264680432275206132,44285055750155089826866549719232303357084649332543456087677682370179149813,43401632217765897662074900968860844099170907384105646608616879269532839926,1897311298298370035262029776751519752325382844069050138486915622900467168782495735,175073321990400558286023417896214759515502498700638608447469221495083495589093927514189817,1897311298298370035262029776751519752325448194901039604323594355118141680680611834,5338490727833477139144503082305926784087131571868486115742562424631291,1897311298298370035262029776751519752325382857362709389337732816840689609805049852,1897311298298370035262029776751519752146955109062107006094522609006236248136658941,15542774155660247328866547931148449809587856253436780593926312286541693048053262004222,231605383093062748445071994232363251016265469620892856187349836737751055511551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 162557149368928954479606585225345511056459368171677714936233203926526779632061101616697782552677749659433793395228874597360762883450840588901739297844271833648768684237413316544445433542131486143916715755237280956167191298934083894899698379992203043449312644092784828249903382451228731315711554123821404149912118848798641800462450820421047157953158858552971297769731258797917311979143466748164772527169753736211072529967807059830169163771626884228914042009779304688870806653720531878593896905557263788524096466572835679792462648094199120288389734863730304287997160793794904885483008720695983485732533230832351202410416598988345556607718415714195773765154091465290667115405279863771811685268804180563022641099014932207500735056710661688450015514637764735622752267496027782754808506900828341351569880558509742064967810804948763255919263469558131480423261716152926670818484991034322351322814026197503633447753750960559088175282098784626065212917825612185966043794927156853710160441513844225091223526335834093798865184270827772240906574713537710991474961365946837927628904900103966805456467266143693129967334999793132713482638205533418824652331782674499252903627417172912149892325656126683325303789553121708240159172688172109778075592713838308706166475730634377895745739019166038352003961619096533161870769302214247290433897655400731079067006064450179389782696950557342073299269210871147983191794513857650710479999325418723572190395521776778265413900761186964261392709577201204490858106236096246653969284077051284141979257232136083372447992228697227905661170047808332668870215205736917549365738682411839693846910105254687516693188436926768531050239078345442311309725324651242749037262398625504531786957098272633580805220855963355727719286147739609176517136539325932486448758189715415825266002696436300177178605397431399523081143118838676361188043509279277683644079059277257620494321222091760808246989735943662281570128939482509450431456466724384391442503599632537788191955716718765603363118600912064486673590913528370102361531669450359118299612490366188611279719993716166883899188354670555591449251366997270513784854717438682726058457723073175311833962391266826106965906588784733804426282871626941592415368576790071847614437447743823677526641351291891191275578997442822907869616552891898868340698685478718337670739766534937158755343303809354321830677665428059061818385615331721877533564118991325655813301754042851495216468542441940827231945149593474034483748422803983414047912088953375739116313306226494103964944262654951644253938529757245489677437898896777581149409204073441528874119805194772277817991721418864928963136777268354484794226362468929442503527802696793789634965956290694616172171641679698977996015797847863705226838413013990450095033513070133457887445364576756424313768094861203843011856482422015704840570986200125287738468968981693006759850175791437163478070044320485049134753677894919827459269489965039706065659682419234877816900356809149632785488588002863033256568859954601763070998866233748595671970359965020262423906703149654752809322151981)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1043088257840977655677181981929855638449903538544179766443098634886452818557889552030114951169,1307904423212623236130460206726055971198476965872217844600175003781439088266940057074533019652,304676167236186241733865477,137391368810197116507261652543895769341648942411785,41524357311824083094052088781795448304688341777127198639496544822072487946,3451291170123817711105727716287077222586989406808609700692087899172875,23041896886558697577210145881337869,84415795537810231953065727845861863438,691534197045691902557500233384742230437925,703364615022898152623367240154655827267140582333993034567583228049470357803081026627394063863905013116984,1897366485214716597378488807782194551242618938577667701176485484330187561792090226,1897311298298370035262029776751519752146955109062107006094521428414615530725355636,10347230263158903129969085657698032270405254941283152926867219076575952019932197998043145911906422,696970071039894946382862043457019874259095,43732916042411844723871769250250141320888804003671769913796223955526135961,3109834742898240070094595469467,421291755240772731988764307564760593705199232701617197924723110124,28272977366039533716739846939437674434199532892096331824711102415542071546,1897311298298370035262029776751519752325415529787981785695132324781118087616180476,3451291170123817711105727716287077222586989449121898884998029925855486,37488323858914101539071,3783299521305050683868794794240,2436561008569273250905637695746,28272653782499025023124836451463992480266936793344036257769226010538979587,28272653782499025023124836451463992470962340822849625147442576588576567556,28272653782499025023124836451464030597873557919484065583792390139840213253,28272653782499025023124836451463992473620796814419456893250190709137256710,28272653782499025023124836451463992477608480801774204511961611889978290439,28272653782499025023124836451463992482925392784913868003576840131099668744,231609579786232012989438660210393026425569335564749422100715468072876675707145,34683500108955326230794,34683752310534458978571,34093276356190658507020,30256281531265033842957,34093528557769791254798,32322316867520503623951,31879811257309774590224,37783489987423336542481,421287737650459800434229054736338368234197872172339711532468187410,379611415068972046080717075,309522350535453520957976852,2258268626773776076794390753557,2337507670063300966395765469462,19148862833158561516751495092777239,253908023169185268706937721962045550872,80427462354872499639150111715442340121,85079273245348761317871070309357367578,5709682299700078653818151453847635870260146459,15542774155660247328866548734691055674307181206034759277598731365764131848684647133470,10480729452903960010118774514333625984951699647765004032585945706947597813228749094894204474863903,1897346582676113726894938996200817031054278709075300824723696744662895583193641260,8544901584948687827951769813944278633557045661833776645404108241412554579617851791397121982116143,100622078070474570892407390854906800948996378116423761755560633415948268429981815358317716492953727286,15543055790971945371862215729504489737805523337068051012447468576171285001455646191929,421287737650459800434229054736338368234197872172339711532468187450,231610131629350721603994208737452281227048046864050260343616952002769597673787,85080409377202842645930999019253575996,15542774155660247328866547931148449809587856253436780593926319542310472261441256599890,231608916921993686464767620221517092729804116882191798940727889787203152163179,109625290238385477457649492281969434623558860058991,369436499898697986112026230070796902885151842883359282873169427062638459148692919763214956039445727413337374708642162,46773717306586240529583034647882011863333064159619,15542944610662855656726277026734401953985046031990769470497820378646738584419441750480,231605383093062748445219218577513351543214233226625840979681147121484679393745,15542996485518833974381826786535682851916195612275751885178642885286447015963699098071,15543085437365624359075156467363608569905915948264754905348551084819331974462497010167,1897368296232688379300508389536497413525776052273683633134852369017267446224957946,8544840468896894004221883466865141815397546142288329999289268261539313777271766831384313776222719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6441667791156420306691830515175989252414382363165996479500636647517692796924644359020760482697935862630463722623384628588717635196643285872190682842616844856810251724806963465395251209715621729882492965164152863440439070446697373095351377986496391576311206634382667815113902555897873873321549376705484685880964875820210352434671980617628270980798774592866162987652930237681554948832638546612366646565761313780367120146473353865538099791183643902208604382450937669409100556526971087020023223996441461886496239061949807848847807764104857328951859600785049624592179240945099523587789931385177632596089841086202585801243314349353883782782239616158421226432972447303492691914516414477925150041343503931213154382971104008832214259482891081268511438473049236389311105681172521256358363806517048457393715812073793951268049728000861471025870866663711391602920754609273057679846921319562348480080684546593243037830647629122000098124016883516171725102974616202151622174068447608975737878160859041230425578545254098285298938104279837505573150331681014557155062970460919942744416005424696722409825483530795728713565867573323930082809409465497989338500802406740775758239364697882659377777400973404627312703124961772313617062875766587958089068727916282636901379886031977841605841227301779285434215569529525111851513728463810832860471392474930787789341839005365374077396709011546479265455979237058708761263892303985028796912816464251382323468914601569349394406594174698951296250000923231075021683273612347379843346380276497311771873004140851512272737307137751127884671209174387042990193374113492707692918990743258311305457294487857904563552516651981983563198972096249417219110939729903987679379722375291865906864689695534358341121940179265679677113071263569093886089042839874352807899540140274795560293773541190142584793803000612781454201260235455172469648668589386018500029654557068127542612171561194128702502669366241353357179936012579450316826242171907055745686791814921398257676313784272940646059082992831730887636198087300186157297018241881581631797643081091562537864711729711445472201053185293200932667449698555873859263864520629371232759121825963509425227838975397457103575277766777469436064196828728825079166744591947875526613277627823956429253693877177155090003248431028463658278595467729121342099792927022222934934474131097675142005122090779712848139352266916232441933358072698344635863043152513765177802155700832255870913229725017496931432931527841725449260926251984609923379950121228641442814420424873498941532727221902254966871035990061720400544633788079630105050367562079760082433855282738260956345895976774127100268095614185182886955163278168428536268715932226774007325137681753834143502739284474139560335471182683044929375303828246638720125175030536030283878416570667171202125235919787238330334771744301510435366772984088068684785978914202027584773898524681103186130134889303704611638693873299515020990429091659444233095830429405597747722441329055871368112729426824162325873637669922400381123911038940901579101719136543346913175946751075667192720471098839500243670633038390558)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10304583255039596334212659381973736,30505942512520507894598563736072992,3451189146832566685158300542747868794566329571200054428665007051813771,1263089631733264542232554401574466427952750548887434857501203797143810548842799872309889774478,127330169878255276531039789607750782395928870262895639362943036784637039042727592745284508,15543226250499007428668288963671259988325421791588366302675516349975401381752315229094,16771870052986848982499217930693102550410671015,309522645683327904588477352,33021405712192889725773028151996197818684114931788809842515032367447323561,3451189146832566685159396668975866971754982334824591640929749001221034,1897351107019630486967622613517076163160048079750517444976353257559243396813337518,3451251682433963015518168512141600642697823654005867683133144987251633,298638475717465376837383094,249909630307245490656401560242137871287,1897311298298370035262633163164816186389063610478049435054472748670568509307663291,1307904423212623236130460247212049496854095064504416084504374449782044268950972251209781261267,82030446909818969535241121923965226679356277010430788080306315686531080193112027862878503206315275224,275661947133089577313350617,28272882958499134193528608473519984072131088612139933482514208430855468014,231605383093062748445145649800392600904807790681761284735434744544443581248495,27278721407326007260281449520411811605179457953050034937174197328931468280,8544954550868558333496058555142129999692583829870602787808391798591826548798320201999036378297341,6057092922135049667618173119369465618279271413734680867839]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 21982405289930935443844563456961821045263860169858354517342923752989521128040169824237641885943818668244021067983889602830413055255358762810989054957111416565830725152449279235248220784805669403385987911618866533737712246319576783154229614432989128553146013939397508333872485686230055103767788080506218636138433493504691598775618161635630007532875303170903437918870485850264815512741775058076930948204289451327404247654766197089658742091893381206254250106601116888234031051620883351375189176447671920231427574551236210807404619442322741768915830122354624137305947174775676440751952654709812472558565011306328772236296527761874228518639309759841063786721907551335036800522602983756591646196548209975282112158807750781564073830954544278122549674745218749887653812202524885491793298659786013934858535809980203278753256338303598585474158654102241642240415812947017192660776643841141721377463087119916903999765608875415910646750513798056366940812738778133648350152354531213348676114312484885935331517560646029977923071115447948153506394467156505619205499605757853607329240068989784575455515254703549832896862322526642888143667642893835110227389242397299343406678227616151948244267572205559126748583953675790312026581986868290919625298976200011773746011149264401542775200936319358263436685914395209340600962359962931418719380068499400467355923060140454642256447395183210998535168633785435683376815500447457872669834238601471404812891452284678955404382035354100568003726727488972755078649772651849896687850931148836568033359113215202770971742232710469308252355093855256830899572393574860220100797457358619856808976680039300259211734434873301375270590420532095569308922943813479912934540449597044287773496251614465326804069988450513606860246888480532364210749389339872587918583277369317066294541425235572037444042022939533668740658232216029569610982766014404214428826831299366881939462720168469035435566323307357645691860853783180947332788177233873858237999424599302132388319864357020195215919218921445467093434544530793900166238009802322184780144733767776513452154732612079191715302044076819500964394705219788697648793958715737903076614408564262870024828036365935605528974676221898986768741621382873986042821531857837640254329206587975691710479381033187360763821780498722448060416920130207704196977957294467189392897622257659835358036270457123388867571128445311879599930279346364211609199098265936643559990085154506535370080325708603117070999456939483402457786662451193316840767381245594573203413033340103105564741069447847329429266397492824814772628836017960702180509790593458746424443648949709201993153559759296261192482641155169301234288280699095929766412013019743883989796652904127965367380381715612301949521865370165849194032242545843946071529377174548782391588988654104807643114766183359734032936364405336411793394379614557485277927488204341084925593757557400184654859387964)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [231605383093062748445145649801488860953614036710190272801377680790862324216950,28477513313932414715351006578979996,15542774155660247328871490872744271876467168740581017415649168061525266131689696834745,421287737650459800434496663693342487133731810757500107053274674414,28272977366032101383082865030432927128274305197331866822624636283648914672,3451189146832566685157204416400083912574548966417512519758154891539922,421298785594716365071219820003736089897368632731235316539363079645,231609027349935235113788210197048524647397356419730004389781719455804433380833,231607702214639942535817189746704294501115089450489067547243553008414654117348,30505942510099851485480014347810277,3451258265255759402186447686676246852480162505998183313647814549878246,28272963844921153874732816643051143163494973124587660045838338696594503162,28272842465922184164268193628766747929680646893571018364353671031696569854,1897311298298370035262029776751519752325399194240121750592000201216626086426359295]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1132144137346483797162946423125793682470215702336965677035186649305755837012351777354848637094556890043938579342636470597189237382035176903827656966985281562828533037536065663753425019891403306209135814668889906390146710295632806364495259237029671470790113526626477911487645282903379344980722212774454435573712786130190177125201605824216057545997068421402067734361933921308612117089098202773923573988244703944058710916726092020750043935378749705473171965312084344067623767397020315858507755113531434940204842124590785249419391381183660393880322296768270950867683911387733855864509491832529201125051144198981978498017109400795159796119567192977025943374237737961768678639524052476225347415038745352647403430858419282542006859027945648031502983670321236252196189527581488061030948592586322558672811107452207786777304329973868542828674143410800123212510820134840979947751652285752055940811318408851897801402830420120610913971177578703499302522377117128591372383601758609694775197192242024921333212506454048796644400117561032710922006136580704351922463306004351935304794601998915659061077762424706545835670413913415974039940788065638284182896212867183189309131232556983422029446277350792644760103407431958755358199162476687375350921455190039793713369416091872052917747192441655796598915465523994235725229884141623916430407147065056582026878732861464781470458303069222703081516497259751649794848991727769319328596877885801535702782574144996315121222234292821256436539756020547057813635528442205724353525929582501232499972043118518145797680574889871108256213034765996009152810834780817634445101306697383903653842152339411509662548117748881653231728087511523049526523715493011627084435108044645092333564996734580724115506587248906459210567964823600275534409999643218998888937142904316546021834618081158274822255601050529308613335675209970091979602045647368037137544677700443606304714054139700521974635137831841353083405984043399701974927393048927919868940900618319491955384332365815317803464652451663163852473820507879902298409533440005587704463596153229593485663226466932437127131652889920118828493059945890124430617880737500592193280776317037145368799111989783593661448049430225060415828654205431189343641512237557859154799570265302603248424700500153207886864657757569575639453775765100951594264737038191696903992293040140419758394365834818508851908875636913351078411579655113559970429320915041369227413576869871866034837826810134104040986830193180427345492168580479026653052753836740394220185193707810724078541838631097375694137662856344686889749020207298111639622398774107556040733865270633905644497054279335336097703756819874886018798935053383411721754841932034420281408888018626931358241705562445713153879953267379515284804697461711155312655383689023396077251468569329511583745051347908834312186835065966799503868)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1897311298298370035262633163176791000545308680828587846903035669176660759250122286,3451289531850726791349220781622453999450069961497517095439249255085746,3451189146832566685157204416552532407446635558968850414764391872083865,28272963859738127861828729851103623988464966751995200459015379679137675162,3451289524619260389899685561459452129875594824873507903803840126531516,3451289529842054236025482937195001384023616666031474168913615230252992,3109815400085126236027799713729,3644650234838872595242509940675,1897358344025167344751829504729947755983746641676330093529785984263031901643519941,1897344773645858372821935360577557494072038828142038349147679672813869555216463817,3451274715078391621614769730074065907599962826139588391511605503768522,1897351107351089559497843684422690345257827072760404675786304139022838991992829901,28272653800602990411950586919886071460217739949112992860839084663495374798,43732916042411844723871769250250152215241782163562808631503463955848148943,37635519740046482913232,127330109599728717734031003653546830865466740544943818481028667114063111433187650419210193,3451291170123817711105727716287077222587029078919191672157005969012690,1897311298298370035262029776751519752146955109062107006094520542862791608961251283,25475914766627096899858909533485013,11151712112845665367448994356736367393067907034,421287737650459800434095228487075701555286995911526962168060458971,3451223704436967541657999630322886905299228788413228253574612781021148,1307904423212623236130460247212049496854080083746945806649074782377424871044269895610805303265,13784834399094117793823573716118581680799311055315454701444195914111550959956002049061518071085034,3070196483124643542324197963755,15543159520779817547935692485734169008524082292089397397295657132560560935221874046958,23319278725499609593839,696973397761173752458366480077894745864176,28272141490852386284804825423796233722634223986354859761880583896115886073,28272775135175144365094004509887628314297409387555992256955634910999001082,3451189146832566685157204416557976925317370574384264408494298232698875,1263255766827695813455123735332400299161596,3451287879114703068693643540316538109241175835729424134913234901579773,1897311298298370043492164695981739625993759877098625782249572057119407699703674879]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 289508977152128777818753998045360547875125647484354119066200565266276991285351503346604304926118268026144731121799907906207815425673840074022779351060811363021521255952524243236854985421365408790167113547322818258499788562388374416388210243401572965163275144499007493532986325976938729554968332816277073198965846174026522985026197082370028717700145344431878339371810344295091198943351697640541848741129739748167533733496374010962017726631428722121773281126741825747063917312502632974389625290206823091239882152976059294896264524176969387755387814634184161368873429053170101809060434670678539122213219045600054195257683815597271722706250585233858690108302256134024771486522085798110111273293452229574308047490487923270632386806558584296681380065845981828692895907728622639995678142104316902243749856462716936743439245995785559187466748265032889160985044555752289133329033952479011692132666153665450535973678172871453543663362718333935012352011832200618914925946476389986042648127508880748573924053047384726796079727210676226009314479486388936219029213390775218964570686202137552321323168304002364134735744370794280194077300937858198707223178017370723465678440214763345011251576028470066748915776563238922315259318890609930490103397761122539839102832046009674670189620128772735918502681399277290031422115037330787265190838797911863204923774054606912940774338445511528410615835565618227823699035115535003580924539942160486567555961849678277527135467668290944199147770773674083378962381421302518173959619591250619215400979650246931483898422815260483917398879429115116781941246079772160502478934669429623079146884139231416570923881708011734336732451176777578443447212147445701622979643870893295892199997571547786479106949617141276982989641643454969844337105399202066841845142956301595034250885084329381005845913479563144839234420363813519933960965760333600487241560364828469281400718082548026265430471766535656166486403422886246911738332029699380472967345342281288790424086174889055640565193075487319518792527489648458462529594826845155756218302910687050231850096894139866276564299565227832241608123691624313452778813220398385738088385586840621471294019315644554961537175354144802648906704936454746696852303165388328450603257433792780421135915268869522190212749848234672213243367536349470203347232606120680341430032077841894460330962893498782833911640369936138420646161301550197495070958071572036282448349312258009896125932333768363706273076825655849994685169260374610591091701421763933625961962543791596274175052467959565849919637617814739452471107600111911554460416988502947395764065217112561891999171414037053597361386957525115208758494866538543650816047261091021144046260073005177606639054327921695603938403814580263307802552026736042874170457548295452135596444993453301523176718868702126918382477957991616213320910239770471548747144331157192344916746820364449740373565615413755748293326179560984730597076045293546)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [231609469344797325765180638514385776045164770821010496800096978985842235062584,85080409535702689889463579377669159246,3451287879114703068693643406359601143627449519316698883734636510230893,421294969116861249969315391488945276030423619920718597577189013870,3109858921414632362676747090304,9479485529816033408996108089566648431231681866990996815304489849852592067088540081423951596173701,421300191665505091687710902867074856272825855323316613854014650784,3723869935610359491758892267937,664274385007897570729283539275122165594536,1742361374290747351805715025663670698817962,1897311298298370035262029874849197319660442153912117415065037100022568481297414573,51426725787409643607693976408244429716088607406877164058884548,43204940484966877989668929101764442565,23041411575373391781799358620023239,256941970136786160982332921822754880363794350983972227018116741593594442955212,85080409535702689003965818445058849231,421287737650459800434095076038580829468694444573631955931348515280,3451248387005327359748631687077439701241230294390526751352332550584785,3451222058932410220451957207570518783632992114291648085399331884939731,51426725787409643607677621586740823909753330165975134401116628,421287737650459800434095184930932735675163672599577210902803298774,1043089252669486789047993479215893217031978300435539626766336496754415288507954302581222586841,1125519960213681986526350500336928311132672244442773979,421287737650459800434095076038580829468694444573451811946253695452,102811498417846962650114041295222796667082574650477162065226033324096784462468966402888736373497182719]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 718072153478476026263599029348512098706540045982132922354397591582430292225643822925068306019093552370155766660524725347776809138115348540723746143320241134478938067636191402483624677912561748724927250249689981034667602750866236090799508865345315132468406891648817431478154429823989752481024919591528478855734521024318838824193426981501010028561223249049198909553542455906472173084304234643696254801606787666220642812096024499042054413516869497779465234853942457494522362916786477947651629802958552600471182092012218095691703454756282779818288649408607885901464786851277500816084347208004679905029818559770526629622474740084732953831200913331296331449671033272556518609855455760623424971918176415439445651783552083412500399801910726607164322366831872362995855644375987233638635793108500380823061812045182920960536275249764307743607605870824062723450696711428515536321417714182236645783802095610089199909061663433875485353526955681322016851794142650378905775884091183103289202309962917446843993555099937727446123717198438362587677955018907533054334245599737632306383797476486303597113093211513274293348909968269919775300007147402618027548662845371890299330359989259325951610883343162322975525162507748519237046905931821923346314407195550635595316360343575562147142064729388375929775787658726655466449612383529911776230343543294475792811107070995263619098553309093645749934926922660639444356157979890465871724756784145950849321926915188281449378730815203880314590264687616146098828633449066803425066420322283528346094109024402231439693454811457315322577457076843962176878582219859679770192827511247227582203378888839892571475089058572371620103247869901909533188620962187232397309941633880341047642338144027856199702805366465834129574530488912301527795918197845169187211711817123983980474210153656442402158914398536293002846628586285251667045866177705254005551574795319355395103260652441359891915152988958367156363229488715612386407103038190767015696052857127266034696374269063509242987528838812035941398130565834785305345115854462721140477916184655100787089272808939422858183633154769169415023301029194818996292066899678362454617826705015985059997359777978291737575787300603371528509719864405272577163484443276773246628204798558693752344431807339506073298720056669230668723734703976069765059143282904599615929828896583995508400812468420366829468090267609279192489946730874859538762405189375352539862911980249951658848261990959236986189957277833444130700247563294595822303132509546923803790714786184953566324885740080654795319159575912682410041919865179851147224885889963575069597845581638254127361267259382515401152917326529242393804618362374042445105642963041278077458930629101963740139834759740840043272358488738229719081603356613134557090678063680743118400055438415827637407282437487984854578502277179792859452749915775889181656254862721916612873218089420764952290990)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277676487720903760702834666350198231170988747080858516304]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 337 s21 14848 (Replay.Compact.unpack 337 14848 12994684057433167124141275642053907686093980405687038974230822745997313615254323341691440350557339811837819973737178645020397276307577062003683171329735641929038376430717670902948720789074333960590095101090841662977042910062713740897943679763034484873858834993664274103827006118599942203073187980904186384055313183362977117152008798924802404181037149351903364314758271904493579871490138714556421462265927906168990059413487614870195153852350614202725097117428521749598587378929760479501342954309201661580753379638541689401405628308704557293821025767701422134108729761674593450740165927951974955167772098444776050206848389176707159027282169302505996604301744875101309793832258675402721802107944512528250941469338677785358495918172030914263448132837966531122760897330298466826544764907828913560537361975412183948481298982637486342194895052206040188904678130887316006266804551473845997652696010657076638850026844016022639706432415745473205814012039282817172129133640906756382815713707027247120573394530164781734623221770349089877387790212856313085270940716238402850290960392885510805229220032366797149811731610131378929340349146317246116210166537276471678583724216138437745701718380956631650499741055479112067736517998420003743431037550336983471611483316667181763962041715279103956830356539643931386623066563043450602416122537764193200807598281244902642822356819517443109405808337141751522949859080479376882774412527168902716851921981169884342463920971054464462023879817101707322081147575915347733122512991554208034667562676217676199804578447728875487087870273112360872425093790240135186357848994695283673125083859728712081773979080478753639763073459101739711588091954213609507044483498571246864757146650087650813885576663425584774078104925091911686071094845684248601508432819627149168457728315170680480098689100435859497436288968525)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282465699966116035336212203342518848393235347737149440 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15184
  rw [show get s22 15184 = 115792089237316195429857282465699966116035336212203342518848393235347737149440 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have bit12 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429857282465699966116035336212203342518848393235347737149440 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=113 ∨ i=121 ∨ i=124 ∨ i=156 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282465699966116035336212203342518848393235347737149440 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282465699966116035336212203342518848393235347737149440 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282465699966116035336212203342518848393235347737149440 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=113 ∨ i.val=121 ∨ i.val=124 ∨ i.val=156 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
