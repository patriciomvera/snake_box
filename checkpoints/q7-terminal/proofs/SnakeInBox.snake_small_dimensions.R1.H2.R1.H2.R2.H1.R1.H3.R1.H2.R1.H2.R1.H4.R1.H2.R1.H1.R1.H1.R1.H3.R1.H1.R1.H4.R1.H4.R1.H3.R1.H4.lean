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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (leaf 77524764762243) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 13745036271621) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844950634499))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46731190509587) (leaf 46731190542357))) (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015)))) (.fork (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 6715326495144419672198) (leaf 7896026202252887867526))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48930482233367) (leaf 101715631349911)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 119307817394325))) (.fork (.fork (leaf 119307817394313) (leaf 119309428072601)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (leaf 6862900449933387776138) (.fork (leaf 8043618171440365453450) (leaf 51129505521691))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636831121435))) (.fork (leaf 52229017165847) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 105014166282391) (.fork (leaf 122606218076311) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 18144022437905)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671490523280) (leaf 21442960056323)) (.fork (leaf 23642117529603) (leaf 94019318472835)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 99517145063587) (leaf 99517413499043))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 96218610196643) (.fork (leaf 127005338443943) (leaf 92919941079177))) (.fork (.fork (leaf 101716705222823) (leaf 128105521225897)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))) (.fork (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 97318390292645) (.fork (leaf 103915460059277) (leaf 97318390243469))) (.fork (.fork (leaf 130304007577741) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709974640019669132))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 26941189349415))) (.fork (leaf 61026184060971) (.fork (leaf 61026184060967) (leaf 25841409253391)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 105015240155307) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 97318390276241))) (.fork (leaf 132503030833321) (.fork (leaf 132503030800529) (leaf 1466419)))) (.fork (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (.fork (leaf 63225878437923) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 103916265447603) (.fork (leaf 103915996995749) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 103915996881045)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 101716973658265) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 105016045559979)) (.fork (leaf 103916399583387) (leaf 105015911276715))))) (.fork (.fork (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 138001260044443))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 1548349) (leaf 35738222026797)))) (.fork (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221912093) (leaf 68723839311917))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (leaf 139100906021045) (.fork (leaf 139100905971885) (leaf 9298023808194401632412)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 6912860231) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (leaf 69521130762156212991049862) (.fork (leaf 48933166964805) (leaf 57730333745223)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (.fork (leaf 7181295691) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59929625469003) (.fork (leaf 130306155323595) (leaf 130305886871749))) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62127843418129))) (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 133605092925651) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605361344659))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076869))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 121510330785941) (leaf 119311307415701)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 119311441649815) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 123709622509721))) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332555800609) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 123710025212065) (.fork (leaf 123709890961617) (leaf 123709890896033))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 8634112179769926238370))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 66528037642313))) (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063176) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 132507057823917))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 140203907735787))) (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485287)))) (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913489))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 70926084202545) (leaf 62129722695761))) (.fork (leaf 62129722695729) (.fork (leaf 62129454063665) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (.fork (leaf 132507192074449) (leaf 132507191877809)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 140204310421735) (leaf 140204310421719))))) (.fork (.fork (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 139104127525053))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (leaf 9445872513899808129212) (.fork (leaf 9445872510601273245884) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (leaf 70927023841393) (.fork (leaf 70927023808625) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3326211)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3244303)) (.fork (leaf 3457297) (leaf 3277079))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326231) (.fork (leaf 3391773) (leaf 3440925))) (.fork (leaf 3490077) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (leaf 3440927) (.fork (leaf 3473695) (leaf 3522847))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3326247) (leaf 3244331))))) (.fork (.fork (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (leaf 3424585))))) (.fork (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3211609) (leaf 3539291)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3342687))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3539321) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 9664782352) (leaf 10201653272))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063))) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))))) (.fork (.fork (.fork (leaf 15033491552) (.fork (leaf 15301927012) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 10604339230)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 83572547584016))) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 125353990062096) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 100066161770526))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 95669054717996))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 125356003328046)) (.fork (leaf 139649654702126) (leaf 12214460470))))) (.fork (.fork (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (.fork (leaf 125356540198966) (leaf 139650191573046)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 139653278580836))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨(m.upC 14 0 [15, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 27, 29] (by decide)),⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [38, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [38, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 3 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,43759341570,39464439811,43759407108,39464570885,43759538182,43759800327,81367350284297,151742536912907,327692318838797,433245435105294,433247582588943,50583172648979,59379802542100,332092513292309,340888606314518,340889143185432,85771840229401,94568470122522,376077273894939,376077810765852,393671070552093,499224186818590,27651444767,55572729889,53959954466,57720410147,62015377444,62015639589,57718050854,62013018151,195732667797545,230921334984746,459649822396459,477242008440876,477244156055598,28725186607,398961164933269543421546545,55572860978,58794086451,63089053748,55033827381,58794151990,63089119287,63089512504,63086891065,34536232497912903700539,239718501879868,521224621297725,521223547293758,521227842523199,486039173369920,25503961154,29798928452,56109797446,59867893832,64162861130,55570829388,32174977212080062009421,208931102888014,195736424386639,208930563919952,477245766996049,477245765029970,543216462696531,208932176760916,204533591281749,208931637792854,490441517404247,486042931925080,490440978436185,34536448719079703908442,244119770468443,230925091967068,525629111111774,512434432610399,244120844341345,239722258862178,525630184984675,521231599505508,525629647851621,525629646016614,31947657319,33021399144,31408623721,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,22281818226,66311590003,67385331828,65774129269,65773604982,65772556407,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,274909317206150,274909316681863,556418657849480,556418657325193,556418656276618,538822176313483,538822175264908,538817880297613,279308438048910,266113761120399,266113760596112,266113759547537,279307900129426,279307899080851,560817778692244,560817241297045,560817240772758,279309511921815,274910928015512,274910927491225,274910926442650,279308974526619,279308974002332,279308972953757,560818852565150,556420268658847,556420268134560,556420267085985,560818315169954,560818314645667,560818313597092,30507002302834934255472677865918631,379611858025047785011482793,3723878398533908715133967536299,33946116849130403926190,2416744296976998144255940923568,2416744297419774144179768430769,295012731564574974149791923,2525699939344351588941450088635,25962752021863400147132925538177212,218841106616742743149580479,25962752079892577304352679485509825,311907879299243541086212296,23909610725211147210953,4026765515,6174249164,10469216461,36780085455,38390698193,40538181843,44833149141,7248122071,11543089369,37853958363,38390829277,41612054751,45907022049,129757137703138,120959970414819,120959969890532,129756063437029,411265941475558,398071264547047,398071264022760,391704363136410020340699369,31289353326164871090410,394124871286943072905269484,33945864629959086248173,472847183614190,468448598135023,481643813507312,481642737668337,508035851194612,516831944216821,503637265715446,516832481087735,110874169593,86178107642,26714110299565811962108,220047817025446136090661117,37635807919851809476863,379619974628471217820340481,257527913381994995692802307,276870726549865660946780421,111947911431,110876397833,473913975381508598435877130,158197117715687752731464747466059223309,2367220645020199975997378334990,295012731600610359648588048,2060145022143449308805405741329,116243075349,295010370147117758516138264,19797493857452180194914308276293914,19797493857452180284986300823703837,33650536567599694778654,31288614639056880046368,116242747684,30830500685095895032031022117589286,102286266663,113023684904,102284235049,110874038570,101210362155,2476152119350389037211321176365,150217206283132452946403880950904787246,102284431666,3773395991840173693419877044531,696981374102783336584288512231770890441012,113021522229,110337495350,696979375635865440794415236090395668844856,3723878398533872666537954611513,3070237586602510439716137668922,696981373615926277934134157719443315626299,3119751561396466806824579043644,2198811231504886504404969623869,113022505278,27747218134252147839296,2535609513438380717716632736065,3783299521305122794240196153667,67797605706495997883648211980384342346,3070244840157428127491185905995,85080896402656397139494066357909393743,302266581756288517379789136,105505788241,461828407236833154376339794,37783526058004213338455,37192671763905632932185,111950074202,25151356591633120091278263918104926,1743223907391919235605163544927,114095001953,1881880445346907620353327534434,101211345252,308304273905645255665324389,1733320387077744279796490441063,10304078169458791172989369094705512,1733320387077744297390018793833,696981374102783336584288512231770889916779,309522645611314291016175980,75729922594317519256485578309858745209281148339661022053994880,23204007592449161808782309384982914,25475914766626949163754738743677316,25151356598886822673028004585443717,25151386309447765522154602164425094,30830530399284500837764638853992840,3109780340941191454815375233417,16877015031739133515244394089550218,1742383307444945351012292010467320556065171,86177976724,2050233034920795848607724900758,3773395991840173693417729036695,696981374102783336584288512231768742433176,70456386216624323759461067773664432540,111946928541,115170382238,1742383309067944181778282147104603235062175,2050233037134693367833318298020,250273620774712451441103276,285332469561573088397005229,4288379048182891887777912721838,101210689967,70457359891139638563532955323616924082,110873776563,149813151374939005244719935179436677557074437509577,137394981498228242949207683512753455737151463002583,1143519817813162639794622500962392465819649270565016032,2198831785457429222151651529185,696982703006230821012279327862065770959330,1709716200788819072073887194270859068346856,3733781919438559667073520112106,25475914766627096899847914417197547,696982703574227489305465605738508566008300,461828407164757958756635121,114097164786,115168154099,3119720129029576518541408604661,4594210436187886073,2259728144674020607149614009655250027418111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 379538847482662152859095169197734057860303776264396922924591434981721128728735884118054969448770962273398543008256319865084884216238023909200543631821479004751276085151249829544592329608195559594221621713991795343769573803908489098027948264678262220207043351715909653421437644521757356518852541188188379639259058123874010689960200085378418901137580635887443917682156925677563873174987867874820139923932905466374652632087647593217887676701677752261169894724647596103625113178465345450437222485272308059236804726597840709356610929589673043562099901397676640826771463245794483731851042425010571076598144349796063119114381002527535895135255468716767766099931413815007847701411399628524119447690333001270775697372455392108761491925242196275903943370152109334505076636038553480156814957925653249002981705694472168356180471851677158966424628910606505015261750601419126213318458702350244209653075362273814384602541773430973782227509545243583576024766295862260680458102859530525719533834651136162037794593570034261039163353099558073736931642826692054472204731119594587246579377573478896982946951576728663393368969283316293780894948179022564491134595427049946366430587205266133640600197314174321624890376429334590729612729987473425943314712140847322456070737019872138102705407912135983166529341276344043525885088793995617825754372200895603507603336203917771057552988694721874784432757872723483060936365962774438599158117342586255406600379715012850614097181151687590324779147904273804353886566671341117598385566293324958101190996018203925023072163604409738200249844805637478299807824939746103831491347678451433175906578618913069958433384495777587794462877324011050201730931782725378139825884721387157632006073858146479972427206543230647297394211028332042667020587302282977319690709094806112050662050126574881610091692699517808877473838890142196003688414019634771405225408220065468924986814092087290972622676279096267405547546386137794879353391817623353985502748389450827748278170818102728186882092199630122631305074442866104314678943529841286866093759239183671008893847636175711053603474457655840451471267094948138349092843868584568257299009208667606943635254333892000824925191447641810187720037484176070153871719842448230080517726125368198056642551153771335651530856854301916777995485188978399576393472858732545836696741780234289400949694089443408312039396220851114973358656233015569835759897300238427320101266946069446213910019757766894743411824373716625180305007612914681622498262857984751918649963657592232085361660756337736423434414057598800533332490063851390613278911717683018479728896482847933954045503699579574306174712360890817883895695409325904970001077841386996219436244222411838187639777008378895899563508921362531747094322338812081073866827272408463340247757722615579887754075296334595310304191707484091500993347374765965057682860272602955625768301929600087571180103606546053706700975952577367852127940434044527152995579942061695188309150583803502239766080026938788683489457728311726485834582954310386318759285117807464668799686387394548320915201938454328365770446303648321729830459297142855111625537552018248419807998889930397875150837184239467866582185949065668803749259579172921667028506220936286664214540243223728507685004665740932670405348891998807530364459885921822994068079110349155543322425321048008830256580302731132527572364560864408402419376623992568529019797679159662780742419491053263493859338350947713985304086062208779785878697867470707888741483670671330946370806289079077821077717417175392168486581121579180063352989306705704723901181887483537913836028128154760735606933850784043269940482154457904732644671979242519964662695532414125400976036758385792464671043997057188193129607270138909652816017324714827972165890199743317482475887743118787165200901951197084908057765781209479281959877006531423719578089731284592970926879740023082131277419391554629506048827829467451546318677821132546523776667211707778864523777168560428147424795102176783777090858859907476240213881474825487957457822610914880347750942139123072204208337151476674459627852949253784578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [253228318989209752806616308309103350272,195868859424670205243167233,27585315141253940271372237661835779,2535607095586705459667439325701,276871759909884336914338311,276870283918123871910334984,250275096676392127540924940,3723878398533908688737902825999,116242878992,25475914766626949163759140548284945,2179035628556287330485604749853,250275687062285475521106465,30830530399284500837764638585557538,3763492480676610742045980365348,3783299521305122776637540635175,3773352469772257303688145932841,25475914764209097614608468057952812,222467293797830252358308397,37635645825446913348149,30506011840789780536677421982454326,34156776173469107190387181735416375,85080734083956028483959120700346536505,3367345621852282965716307153466,295011403236850093464883771,3179172683282165060019737006652,16795568475838766425506169052107328,250273620720460315686310470,18287738204281398575428935275923534063506330192,253892933046530587658666959617190629969,102821302866,250273177998602546657006178,3763492480381408725488492253795,2337511298759113074572677255785,30507002302834934255441878655406698,75732031466826292886927067570867750691536324387766094851019387,1747775317240073441326516306448485392192209,25962752021863695313052498299491064,1742383307445192957154036380741738002027269,2139417919635784194912359682962,3763492480381300654491941311380,51427093613278215510984847669357679276556936147755592875676605,26043881727986117841469447912264642,2050237874164552062214156882883,212693274963333812545532422753348490181,619646375607677079559776032239465284192238054881006536,1742383307688611611982316158767547052463067,15542885321493779925140916984500329315831422719309457801518420415985820212905204683752,30551087140883816682475,1897324867683827538192806707492374664366944601545872558382310507892639062236763127,1287132443084119632729365583719948239600025463938257919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 201603177415684704053526315610309140472187007936994497351991604050805307687591030029987515870158591970990808866975250797867499822227259519966497578153679141798323199938818951765066556710949603665337504546018524991050544628872860351007518350045074692037104682035163348300980598114126889562777953382025074542927762980035247257364318655772596534584598018206683908128261173054786344488154029626716495638939952864887788971556531200688651292859661421790325977932858317521232018977859786641526708806766178549188306782900854367264861462770695135294175965681845735272445795873864228488026277759206631629456295918818876662903007953684928363064120938382776271403139903863745870162973939560814669102674623439065139394138928968162571711118783176692362023360601834584546734750760386463182189229728115853303089574482159364770374825459418528344319332362230380449748745947288380904169981337625781843758039976535642864483805427397683278459582384615736315293601845530893178652123961150412942516816009606604188292374345896884049976494043437740872011877015373886173319055635851421628828989313940783561811344368934546353318848778603576339021396807315013086996540860343743163340003315686358341262758516478999675010104958586563390736674079864680302065016400410009811403194854785742355790099861293512588340645402732001771753969542145232689327286231015760019269384342754592702823509144171665980064427967366950846698651990499623411638183009702832007209615895915785446998393913484320182252909897321136277390641070873152242066027662831694403011275055355037423431557169234863996736588028332826142217741093488254656772612949468931005100696081016948603371948992400731575626089970880968718850272731345306188246607937456019879090753052308177790447153940833794362120984060386638463545238950422928504022270419296771969789729114378241193044706448683359969778017297022839732269373473656202740196896749099472649844718932022679760766015078949242979636885077436148380173660033720083741025241748045106984035796719659661082660690637076114280334501582299678367578235313390011098259740643151644961532233633033654232990884798219639980813766397555018305359078039131405433141034099580041800261647741899955230335008459574243161843232454930338799827995645170616944276861061650406987704701345576139900641659633768981522347010973019546247839258150856753758718164083970452398377801758347057470582703974761768096994730924131778853925678699545918312413053928935342307058434626251534227074463549999587123232791245312115376953090354991992985568215463073135000958026127384953967670616322238285678634564451410326208449609546398533341713052594336650597300730337818879434576649172000112168426346604398958898722819818068999985685644052814088425663875033015105444388526121903787748295922012233053784316638869539398687319574516591862911786402502183636100627755359418833654436784250366530923728019137755772610639355925087188491344415991882992560179548677383162384130948879921397028212961832438956863889247080267630906041454333529885)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1742383307688740362582105116774653260207135,51428197057961778401782053013974750255316659767709908943672584,374776154674522877107836170,30551086949545167262987,3109852885197285618142229107980,2337511298759113092169426703629,421290750904516022573225589466892985067306703898198484597374620942,3723878398533818651929728488721,5149771113015203768137693495756294678276140813466791049242011807683874,114094019875,86177191205,3793203032468739777818263033137,231610242596568547533334380303165211994992856348025507954494102694967362098525,421290750904495070120020576053201785315312857351414411725485544806,3451213831409623614424304908268732348165693138385649147540923833292151,2693923160129055651053305206136,45280524862035595910307483603296292241739374729806207524757246337296012680,137391145840891321011219562982034641532146113320331,94230517133,5076196987966389382354324668663639874071764900257854952901,2416709232076886589510595155400,628656665122742027949248395801804882051013686970684720670396519892,75641229607522744651317349386636710370363131205113,93545338332233454292205009550910425115915267249663]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 387809321767903417637966151447819288254108325098391099200073347037417348709967283105679586297966147377930855632263135251870128199057573577781086702965717224834542820049461346594453950662894191868946820648238398299281118729278300354463469230538232112904698528699435132543250978124258507706040053885893124251173294414625365626242037295062514781685411090473285440233129340543575871341371298597365610872864118723837592741633997971148745713597809653273665301286657024249278883241364725921365780673861350633074755585551214234775129718356024391342916640266834368322493126513899886909959031867738838740838685314708627965998266221360814446084999311748045345597440512659707170295017461087124264973521972845418473022637116570684851794332532789495282053728760101408009303386786831232431344673733373634390377996896119352737919974199916369835293949765238294131663493344120270733582993420599759260299988194824935082801845584768205907628770353661683976522907623037399045757802942167594358260427693679649118885918277409207861796694337612473748079255944035110155216930056121302097168100804351054099413166521996293005110747980408108969118733214109163641556305905035831473792316223774049976996553858468221146963043044430915294227473111657758034991302761252157727922860927415966110237206080982779409748231155447498145632924837080158846411677582426424639782749961337293642309607707887017028232985999642358405653808596073426509146394215784180291103943186968195449972207041119357960666990816853060222256906102062935295729658631668310295770866925612713296473949352696446239588443307831782921230485751602786788957131176065623456623780836643847320523068151236232515100719923119020677440872905518019328851002189225215715543865417662400538686814696788895950966143556167405837916461330417134607100338825332701049491443869829267515073204937577637603579646024700726507243114410195284732585156170479152343084562274164309951828638158929757094665757968855884413172450331495830150859506234569728257569986156479276114140224789405887075934226822640080973777239185591865934358127937608993166516298280133583223500313500773049522494260123504386708305268134028676852742740344143217527307929086865196616369836519578196320384877919719336537597330452529381497490208235854686869117535656811770250071690710856096561375877668454597682286980436438975773409669437801785517241563333688976404295353232094217868303632256146024958988118087835752653788641406614686154109936535130767477487400374038762795134861999286248021223226399815032788496874367483675279112539708873626367194813537533851759863454575148112268688630750635185987460695256579392579615495910329420574500343797628009808057173600070567338598600253881347546807727612356889980763663542349453995762870286506215213885225321916103860804600031473377198618319722727257128530426122707002822698976646129724531612180794621019120631856863980723149428976548184428)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3451263199559597285872696873490172986799770245765645670148028605830823,3451213831409844296777171603551783609592506479013608149583436643735533,4216834755751170854401139018316325543186891129318397612215106793701992019980309309225234655871280323084767830995115087871]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 768693303993527645888585658989304884536836881063217072947021922985027925775653333570932779804718914278121187269068122919049137890673286897514213279062987128998310242199630501382008520442843794680598998574488249225286064332720984291744897933990528636585868227576863484289908183152044312464800948091366258106074577944923156172692438660985615563865410319665704151812578046990747367273662049074598762010855057498078820419557988690562829260940632893374930177321787043033759864119718715474249221826508557777439900581909057029790727216318368764350607780813788201259621248011106574946555547029239041350355273988097374101539996813122412778248457598769735098861527744527279020525257423474851967831043328366557821424716511352775966633329446080296517674604341250401359373445416569187566142063007899469458258648511265344965059236781413167619922749251239784715747580154583807861258491874265597938567730735629482215144851891811795631654664337829164129756333592303264780997057274298715533312811832354112096761022170772897021490422675972480610200377468494752565907904958108817673861000520934978451208496743246474938036099753975834138419744514694274593083872220997285175674250492017514821636628692033280578309824086590895206571305427056522251177825528929056133658229822585017897240454181544549267008199319360019364999827694229004057220501966253540268629472958461116017469225841971950075888832867671883622898871256688946346588828812877131567250404095307808090219733617070301851900734956835340636831360383527766451636176136648845401988551923464313136554422390301321138573667572408758268155646031643214826768504925296190067016448014848575673676015715886761715533978927496257980809363950821315549993470515263884471478929232215922385035830729326752321800637020452136426689152225690292248499195991558309529735846926142207001130402551508363050456064861199025368860848292635196293492810127092616206874707977958278359108053411384129085784455351424451801103278335761264008727870168065906960338289545521742862846302470874250247890229039955053200011277912709135235171139400641672685011121177895271062515802617552592552877828203111286054394499599686397829363651552346998226985265682878104684413277596047741073311410674542437516130440368888945090333104437120801739295447404362363943805488764338413607711265008323188712456343176421624326334994793061680336301450542307016956642581529045742458293398115759217863630077470655292847967976130287049706508261238309142775341573913776999217541768199922943601725454496832964449760013491190360599598356819867849262148177805935013520264336433545967078102588728515432318939069957600586066360297297125849543447123485697076181912268860025931344849347026048133795791223874063000128211491226520886961833389649326820198123967338062545100)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3070233959825105641224507955218,3179184781248341435964895008792,421290750904495070120020570600041417549280876209066474339153385962,3451213831409623614421746432746386727468723141511689361799651399735798,28272343706907636649351930994247340531718140181877298570517659089764260351]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1283926192501018432188586633869610502039726434037612404781171315352770394563800584524403692224259726043931889303303717780395489325071665065850104221061958475810813839174596144726286747929486182783839773449171809187738991113014761727901263199868230303156942033810533041928118701126438244855614743575552360136094616677202428220820304694887521532912308381338471058131093810384316972729994395154460800793302625188966857101134069617400356451040497624866906917231912720820100632686651791355628807930723985594366072279798047448616149367305557374415353789510173038544481642109304281960983060990371065500862566641864347764268337421891305816183853518654562237709714700560929056561108240457287022313553579532530962986378050536843856571325721771044319391582267465868791477002864983032595016615374255182151695539191431603533483632520655022030930596091528062058025924727622111567531118233228362079669182508421873612757002022187990969006205062589399177552856364046395152870142663765009328051395176573199801363486332017245487139834653876057823193623105149628581890368295123755828941699581906161398585313414544163914500143575300244980171425210406959355127246281602976659398519572947945823841651832253192738935874936862502556720149953477768119906877162471444312903448328919986131805523040324519131935554999413998337172735756780694590813695045304985010692950291271049922830587946464341841128080973094595433660489677823116951965805672238808879335624890473469135191072588192861419868735226724024471390564828880515625653770292904751608284422183578833327582927948625921046258418260395914251170386420174542002051332957222532545905784463325749415816889355442378003505654713536856119674993775453458953594718586724582363405925053747992561513572173693635761691534875426452096811931078907309706109002243038553011071555426667137705641075647561305964959142524313933722842652240360640797116155503568701998674109262384729258948653722205525693061506395246269305961938056647822740288566846150171928597573113285986657402296452903456361789084279568637216235770051266111597561119411687997431553177518553888481070480325899263374429029315600757144054993815208120116880809019246912433194819201812594867813139838676101981447447404689273541083657663717958767923059931351413862274700296522255140104632639650897865346886944831203275657692012372161525332613539351070213884612686598841446682039515585610317685078487419121905732523726372842733710271800628752170041919515103066385800771163187466702564918145980810389306059738864993442868188783344464496331366590199461068222750806862855213965089484490379405334896107038061572592731228228906228256396768996992847805382097822117054549709801676953433299579224605818622140403000382271604724405304617693446670478247645290688027248801633218534102623004395769144500180697137771244647089436)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [34831632655246777522692,127329563149991323425126389474728148400836687910758219568428266468662374127080075902753288,3070237586159788581942008257034,18824344290380910050531342291868193,696981374102783355927101626065837685217827,83086648750900355681845256572353124901,374784271350003903954098727,3723878399124258614864468777514,3783299521305122770042350180907,70456386216624325530816945786311744047,9317956058027188911068416241286539404453251273538647956019,32470161148251430591029,99063208502,3179184780067605682467221543479,454574999821002989960436281,379620269776376397172644410,33649959941898096777788,116241963581,23909826915584906828351,4576057476125530689,26861378024972473801283,696981374021574437365432458743059357407817,32321614270791040506450,696981373615698460698393135481845781011028,3763492480381300700669818608213,680645826567375713745676341840716476750422,3724005336778040008708384889431,25962752079892577412450068075027032,459410703171527897864084058,25962752021863695313052498836494939,85080896402675740690495679971961870941,374785156793719442012576351,231612230178178564069467519937706736115695958822492543908091678061916706478689,28272990836134014797722069180266563241403023079116063013640325193354091107,28272653782499025023124836451463992471627035950380497690576175907721878116,231610684200462044767262197632760131453277613803435353417180149834500512062053,28272802093473093082324075153973583981846997583901216966001959268663597672,30108185147923100736105,32174472685761461820010,34535655966782998518380,27451890065298370402925,34535655962384952007278,31584104809011551476335,25385530408289024744048,26861305980577678695025,285340291935891636538874483,423138205676134613663029879,1238086331854510674207962864249,30911660032861337989466484223646330,4278468278593876283036271450748,113023031933,475123491568991181428038271,28272707708975181022711379449251814230803937798503500509627094856576703107,28272707708975181022711379449251814221499341828009089399300445434614291076,28272707708975181022711379449251852348410558924643529835650258985877936773,28272707708975181022711379449251814226816253811148752890915673675735669382,28272707708975181022711379449251814228145481806933668763819480736016013959,28272707708975181022711379449341087996311905827302165192703165881650158216,28272707708975181022711379449251814216182105247029575641854800322629966473,28272707708975181022711379449251814216182105247046501488827199051988376202,28272707708975181022711379449251814216182105247029575641854831111909055115,231610021551924682938051620450098319093785309725912100883161547180417083153036,231610021551924682938051620448270862162412304833135629928623179908351422634638,231610021551924682938051620449367568275119858266810258466803405666191070370447,231610021551924682938051620448270862205968447799015753251935129659617753963152,30255578934535570725521,34682797512225863113362,3451189146832566700126635026139077040743867882420966725643303658625685,1267804147680352996499180034711,2416677798529620899475105159833,37487062721259959589532,28272653782499025023124836451464052375945121989184141846448961562010884768,3070237586602510439716138195617,231607591786695102676520432747294963221787195736409906401072479711946427243172,2476148492572930182314990344869,2525695107773648276458404780710,30587141411496276169712471592704681,220051213280179667255106219,3763492480381300689674971224748,2228560484715800079741590739629,85080734133505068915752721102109678256,3070293205454462146271476521649,167502525477800362327216208234809531060,696981374102832883205835612903788915727032,696978715322273227600782983254887592303290,287752387290192760381086395,15543100273228162169628182807830141414493334139189081135462607677337354316386061425341,1049896470536797712518548265665,25962752021863695295038099790011074,15543241088171680272800898580945677890629212622632868286706408732047923374753940675270,3138925056327649805029766477880289047087209445185550490334,85080734133492973311192002537898941161,252563705030938630862968020451947223786,5709649635920062280509241861798669367437466348,2238410805652363463629657447149,696981374102783355927101626065837685742318,3109856503120181183861853428464,37783490024808610929394,309522350535433726526888691,127330109555257321664152454537211277799267022739242293155817090571008142328015967216376567,2337514919485481402737951382264,309522645611320897482627835,28272694247104406250480072317293359173094901015392583341177715400828164861,1897345678823749201550503095573356334373952310320107827873485036592769790827731711,5397395639021407137048467986849182812005931777,275661947511497510402857731,1897355631142237394680719881644024605594890961635001347630212157054778595083197188,45677323562231731524274072920384882694458347559685,2535609509748491449034037271302,295012731672674566862412551,2535592584787124932802786138888,309522645467177112707242761,15542966853599718443317288971364489404732077353560570948433816556338305865861414427423,1897311298850523242727275349113635383084854279733189356565789598668517741905746722,34831632655242214120230,15543159560588318073805955611281477422792652691967797442441784191049431530624860986154,231608254516120530824643426455919153405327927137399988697384863241160723700523,297428959638095568348846899,696982703574217583366856150860193460919092,25962752079892577376412466640624438,1897368296895849224760003879929202849476369035487378330936663184953362886096231223,1043087759971321196503022952534545765637679321059633059326525763234168162765651275663553764159,34978918342278345530177,309522645467163914541177667,3109856503562993133419739552581,35568511494295473494856,25962752021863400093072132722432841,272040040677724198036314954,25680966475654404545356,25385314167316786223950,15543241082743263468242389719384841881260938861404550617886650320137931807043340901204,25714074064434744971474952225306577451899612429104711260412762,127329077423474575340578738210035194307254276030055305279864954553069910690766776240610140,67797605706495997293460516603259198302,309518217906306064357268320,461828554846816746537982818,3892234614885201898028365323108,37634727000958949563238,231609579934539693236241639583778243885731943563650202779448730747704013921127,23909772878988867476328,3763492480381408725489834433385,3723877189608053051911195859819,33059303711606328695661,3109856504005751019983640271726,28272141490852386382923455810113172763237114008545122941871011441740258290,2453621747778924149931650584233389005322750253224327424145916372524031]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 96917001289194875171065488659989611106157791840864366256172465890802297407736857424857752341687763117999729623383737095376324184323152252193856649897262375979405586999880824964527672657955430561407226103765046518839682395305643299644512528099977870726287647595292256746319368096295480449282393121017341089143835692130443373080609355355141769239778525070542647354204326525938751859174339909617687885288907122718156047082185318484475205917153977882114599685773077759116533144144313055545039889606353733575092964666533227812170056280547392375957339919250394827929056214027428486324295562164480315642459607678089132086470124641896991136949691488684440927928804026361025162548708406460700541388784829586764185413548470192852886966563107807850693110782890814855128131000892917673965903220865833864280532615317349167498299586704038202288512017515865171954925924759945114263077403105802779894771172400745593212048168131422367366168338105370612020746539640360635270904491228355344317736614321903008925910297915287401866785306903030481313647117358380074721102619938256991554052361136598185274512273245635528596842962189989191559756770062291872059386966250828416137343342982860305526295909781920105422414859525915059923661007872359442897314977954320777992952771130642336892741574578770862709421862446543181103768942807973102183884677049429273257572303829715351657814304303320430203029199686400625993899935850521575794409508744055367268337590109602270012414574779876385387312016431287152251490781732043682943356699183908258959223350364287735281496972805905269153975760828406844380511507403756586222332125994923535415174695289906951286443934219036986051934245503951565385263053227177599403237507142610388740582280907265894175461286521715825221631971702358663875733666833378982356099087647318167876134636012891672729343106427139814201445756275878491846093147178837312869388673669731549269339166075633211278085423556766490579888741819434905537695665021743070890667373884944160224258531744646892391844848309267631678286019479647514502462760214866255203151782137279890786387976662048181491713266057714250794918262035373504177142352241524341087844069515533832911416463095471428058063132301675187157596386896964401370791833246092978871321877734144711580996555134429818524319873142895077874614972531954002684978970501177979583315953690174833175101854297977290563303425464309541145043871599787926917394332853921008247608511660769378763928949737755841689609567894295069124993896532239417550619345346679979773438455681678161850110399500601106399720494244279948191746374969150845715090983995687816928085879121854428805706636745622997374590424953532499316320597683925006802768003500103468570682141224518843311934191459019232494998089352994483019569239633658241363969635782732992052786447549297764023120157924334494305325917287034459298833611113772917210668251540999064902668921716196603037760506819913941887704386336206845209059618740558662656500291041761457223517348665035886899108466134820669407482068716750926350831418020062985970297712550143927136550288524217229749396807153546225477742347251091946252677816316060132858920997373968685579554186696765231632710390503490582964180305033013791530319833745915917143723905385135759751212014445744371306054228772433581282948977692380094586648841786636451636087161122791000520679505870704801346371400491301846290155391004655569131474174370307268001827927877855075863559567210684037217187507396416016763368938912935361273651486741780616469252564649564626022059423325775832)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696981374102783336583550101968689448754187,231605383093062748445219209597681916383708331031686317907244636683449718971414,3763492480381156539303864474647,2535609513438380704522493205528,13827159004460654736820486876101890863656541225,295005647204103770776640555,550804898609266247932789832295062168526313796029455411,3723878398533872664338930375733,10142403258357445348350679956888630,4169522301286625155102569798713,3763492480380742148762907876415,9456506980755398565444871166386267023679069303,37192960029470452227196,30698553024673011178622,26861720371111921392767,28272141490852386284816798046502844155335217064429836385856411675759910018,231612119938974743444100954940240887713505672246342574618190442243824905264259,31436639006588096060550,231605383093062748445219209594393314692261814159496611676450273405608810945671,302264220284781502705278088,379621155166037737070304393,295004614078322860752018570,309522645521233511772429452,2268178192159897108293098445965,1897368296895754838618595935550624840444057545862412521207410442812401209882614926,2990941722028486155076035452047,8600633083084024112648552952437904,10142403270453049909069244167625873,127329381009959480147381597936734462687905327276888391691615020632509924810932231156440210,85080409565416877166995646704291880083,85080734083947566003203784101304638612,85080734143412215417198796830121139350,696981371668389068341547059906725385378974,169496854308714830139764693340192054431,2476152119350389041610709867683,211586961295173613380836516,2228535088418015971499210841256,2535609513881102575485661977771,15543085437363857269354402831992600241798911713332855396899116640332432480564417568006,1043072837299161398625369497889180372597197417945737713770553478091444495084490110670635703618,2228535090779487476296339365223,1897335724296486446855894517772612008951721632703599588363785222711298320382205289,272038565226472660842093930,10304702164991035156725125017771371,1383008570636776833523569594415105037835629,231609027349935235113935359701621487262988822370379081112545235366068165025181,10385851542738602978499239236574648,231610021551924682938051620448270862162412304833135629928623179928145585151417,307088411101351443051355578,25680462072496139050428,2525695107773648283055474548157,10142324031407546594694035724639680,309522645611292308568743361,2535609513880958484486842883522,309522645737434879845342659,220050179073383096072576452,2535609513438380717723344641477,85080734143406172115689785660422921672,2416716485631804297076852039114,16950613574683404096775558293548837881446440396,23203720390355915493850629102050778,309522350535444721643167198,309520579431803452097076703,3109849250450797303408620379617,309522645737417289002294754,45749042318667342388708,299506940806650678800346217282360752065613640462118279238524280295,75533788104105689699129985723661763881770400655179954661432809,3109849250008075445639591140842,41633787524699768848173171224142894624286489944182315498910869402060791275,4463010184564008389983831540181775541337520846787347422700,143600654019658638164656490971590882828598527139309,4463001203636090157884153396267064135656675333557796937199,143600654019658638164656494598368143500907501231600,36560905860186850439560725390018544317316712438597839512346097,268409573870058940658458099,1802649865275917742887087382005,25962752060549764244564007510253047,233954512971087010327701327562836811256,1285031179692375124935211072210750327496187,2337458097758224101335254605309,2337514919485463383940321648126,25962752079892577376419072032873983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 343698291508269981134469208346796660628872627050515442572627896363063864886703693817024647063480581106791445669464607960807656495367165191103641798791542805906364322188715858503858408559289257146449881440689787636927114995718985234961538348480855989011196691371074923452210443662327214085003542107169044662594984949625420335181744210556307031512463093715098659225896264749905626945205691233357330634739708411965170367370213077161574167400904320682230485575909796653550282770360705981497488835159022713879878448544700436544389549195165976965398598364211196295059139234975675244511068432934197816258398857697304376859104629465493991834154089952665874618550831652649744966421445982754722620664772956614214355448186889817418396538345191680467068753922356283356314513441536284149250974870446836999789973477205930325041375868660651109124522585830010973344636985202933839983186621676871164426178309695802070436260925498944442388794705366989544416816191964615168127525091935300990972942153474263829543806797483401177713007018946027446890153783030764941165124148947825715511786144090761695988017662653649199577124328615352744806899134900584559131445355886468303076769074159905346705990621307329498295913190397391897289743818209382899200239213587673459995495841625322299267424390536800772115077694348868476473200079380567160167252031397726519552288173557419753079521399355634484023861300192558418162720369508302195115546903850472413564376401354641276806400323726163892873806932925270268254704361295224628329758957290819259119821221996815086947431856563854627474389675840207349064399457950400910887494275586051344304265080969880476724386450009404036901828125238936099425890099949744103122964578925589570405734298560174141369001273991051311524051728349479178508324615561140608925076788275360810341614666268463534572013125273880690561194217234760974227216074430371509600454164415995968399514726050247272745360466223311588945159742403715515513063946089848131105376566223867439030142166355366762831353801520011155944987653616412260562309362594345519946561423309858566391048550989616424438376253846556722791523316766720461348905216155159212231679857949250007148495309935168484797366319526416535120066449427932540882778017487237997181896099263259295881907847080679057129158490279813769689664962379803312346343191542650953005438570928728351182132209375410881554529988728809120396690754809511065756308814080893503057750692208567326734575222336845660502261774544680898116275450026657600018326800125988138420643596456363920113729065491220294063478106774778623574398659628944840457829403524110972017949090015190849551424079878235945182343000704997081774931466890836875769984862391221893214982820826886330281828324664925727006394852904931465232513078989826284038593633737629952798210772775976686008073151251855373935546739612566421510448199238414765448278497181962749468440296523617858102202705639280126811499701586376103951821017693266009250648270091108776477056555620161407348810078966736934974379804285399192169669482886504075288739041782122063315561027798399370745725610726432040471925321015950408426916943079751673165262737530285261535875746171704895523036487881202748382875806632937494870078915782837566092435963650728742479460622837799859165334992697749805541667409403981484295962962353855429839172893153409306943699916094516969882216)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2416686261453242200233012403712,1742366690715794128486685006638692390837798,664292329748109851069134687919590429302311,411052931922660649335397928,25962128096456822802567497016450616,26861594019615182003770,26861305789239030292030,309522645611279106643566144,1742366690066757079198713634446748274171464,276870284008211258962714187,25962752079892577376412467714367052,544799951615733661851011665684200647465544364098526797,4463001203636090157883487808673886947857784518068257627726,85080734143412216745436372754591620691,231609579934539697454699208047706697402110372127710401945624131015526258220632,2052668318001184734998562443533142901825308,8118151897426450867127362466395190929154842403,19428586233555589079239756737488492012092261721071445653853692607763111677689158606685,16772076944665936863558944037448405764874739552,162180582872703585534407842293876465615,696981374102753636903678039636835883294673,1897351107019603527020151748652867922383799598563092052617945453646859781746368466,36560905860186850439528061606188721471353293661962407085285332,417995121597758163583100297084339476113983830511167467698991669221,28272788618431853854143801106774478283807052343844060319118035803475714046,30911659965154702896475837209026559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 132563884246230116570139177353606755914526833513742298496552599843139387247208864906914300513572837744182879710651808015175285632933520421841390432310924552078880016507324266002419381922417477983240321503452023189625085892924218217690218456009652187949777855294914138527362694263957403820475073433635587958212738676571046331935807918141850895217029958258852304964613343232093229734636236616472168838698068967201634452927328574298290294683884719019171518013558209665167160036709494323108851943151901136862454009712336474362228839185998876597830009211437767193869462717224866984939496592921531505457472366830171442058932836774841563753088918902616727466655309731288993318850557983260735384034353057563985538598831375237696272860189673968447200677144631291203934383932329694815629717807984384539592132307073882103721804607738065472920900306411784030958610771389217708568045087607949775796746113111381646635562501451092655213852879637294767735777708444581972897133742729276159561284104068782843286572646337442268153063130500959063379821468568904877322135795695675073165794191669262644880155213843357986394910153342937277085816225960563999564726755147658024000044915443481335713989039818256700743386938001182615589761192452821812124717589623098166893732838450746236939834051869836994872331777580395765267610877135860258137558102930038689923213890943381113628721097616814963308075368679064467093025132355268875320364879073553279929086715263819476082880505363656105920844071718123613176656184441012841760902570221677453935189159300013828816878826084936311754637015251500549325391490238549849862191142692850179164139194774044172178759997427102993622785723847070535407528671518426237224373763162556723295937738684536576584692125802047428514079169795391257416423420987381323306167031718332918337590124910172992756189442799231128722755742346440622719670867750292259915658648841316046312221254420353593740857606532715957856597458907624878192859276090733861918551718635123738741266843234837357900688141791214187737286644983844040799934435897848806561063710761792501171295125261851235647154016960364523628969990788188471151386092708019867643996848111167980614654930048986015606269125432925480052095410267164154217426272255036531488637306538107405838242252619874802130463891411064935615611883528720049673788646880780000701811341928667077348980738069414010396000468555869712858195826840097551848525981839716919152817641339719255967563635989940071557487337591990824198979599947849034848495700595445749448948725983297200391756268876367716894657248689456298683552086533433389729222245219495825478236449826540351025053226335420106707508010904871974754351562198955371519923271798192702997022970518027524657397478812695515961613407061872685596499823948104588290483801714736421967175087110286220011793876700298091865881000901316487748270329551908130721264392373644682997545506637212865632032850529573090590338051836962679408090802292170)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5709671392055145262606748402170314427034279936,4463010185294937663621504130280678012361480609150553497624,1079610658699827540772680605725,1715106215930280768305070483389440180625451,13871760494860150426920839419245234446411767864,276877220524476501689409593,272037974534283957713117242,10304702164991035156720725897486396,83086567492464192441262722798060347453,10385831759876785952599403114963006,85080733846238899648816541357413539904,10142413171556249846133802480869441,10142413177600879592720896649568322,83086648671663730686843616574586232899,309519988901836724865343560,81121816020803975778069534929643003122013058080998,421287737650459801896176723326033483636158169433146201416536072648,231610242556103946169452117755477041263045396729931070940217670840468917625293,421287737650459800434229054737002982232090329813589642498471272931,15543241090885226107450608779473603175604254907818111134754343568360529238925327114724,25231961350725362667305395970154981,25475944480814817207829395441787373,1897349297326591787573337200199685217351549775150712713077716515636600484347683310,1043089251516012309282821105427825736219973396283195162336124029433682211055597829616802111987,28272141490852386431957323153360852180252268943787859398850659772099633652,231605383093062749650667980989847196262719552656278733065674546884403690119669,23319422840687685444087,2047347418577496177410013833326671870894586,696973397761173752458366444040302439178747,220049883060782388338893308,658863766751371575937848275891231029764607]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 53628360836555248894676437385983260454426727157882186219484978182271872585457697288887224493988165357009045030741883656958253521599736666441526534595183380970728014104632343186457783057687271025493427443103116353038064059005735976837216140985003948530240221539088272847719921877711494913271238919640942044440423698296515920025800313295148353577788507864252953109834713592756540518264247971683728240228137286136971946666261409957915939056395797074891806720973860129629672722519279543899501564646460509150637797191763812962644567947115559966770874447618437932957503063185805644300870764061556185694511681669519114198853865106984667739829108195495735788854204455183216732173730724735458580824660842000523732938643370101809010596521468074882802341704710989500314052415260794072083267771348415503001150068778436676589927550292129382026270669367654078466708498950292399997097182412730183823842985835021557342204218909745694190480111604110662399978644364399328039922432798994844355815135494742903729134904060525673914037328278395308747480493259961048922964407581842074075666731367368727608772004337851753638406085790713635282096754825411961570107354207391174583835028528130216337732683106034869911567894490420080084294517533287195561786518779499545808939710531503316356932698797450196503239550143213585589333606480267566910555372931671797937542190114521229629417670099534751687773205602050203483400287889237445264425987717720667603962272599440453376582524057706829197306251166647064339264220474379559602001759434825696856596772197907598794388126996779733344801451072731380340275131334797466946054927846040054672548075449066733035608769343904814238975672249270335220808030789589626603539892808060612423969254354274820244972408819768392591259843802770115002005181359820642376974430039005256414456605033222081054410846100968606641733640149466086182861850205512235381267430146260891756968208824791536317027939164891297297306484945078269891858476879525398417780382593467410284285168511697813804175111530929379181006293831050532639327486894707252893392408335705103122394945072110882863045514920442533184907935466490643177485536286023027248520718584559440154685565217746585074061290925394766793240861995719685611317190422066501807745050738229186347834044397730090516654619882482261936750948707167577898883684081117981216757876962211736654733768550860139194900630032026304831947278243280510378577151385443507645924569726993049019748254577939256355082019521027504253451860330768099067158472796634641744348467363871968365322840163593313056914614690618542778681224564231657927203596546151749982628487559196561302480415403226451228758778475667500887468188228556428086277045951811848027915535376030692652660895497805500372310289387712105570045465289469630325812749097650404448470888355515906271983249212309577475251667889026421868037029712097361390858376564263258026459490053013200214553461009455949645620513919758651866373450193586856310365011916569777363758266591355302435177000794098997065512406136251025767958384293042261023517396379156753494308138411110461693)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231612340983536324575469755139343042291495787954437790688605386212539836047873,220049883060782391560118786,218840959114889518749458952,2440158234111310266081387371503382390747950310051432450612311786660366,5709671415984737790900041144030294450558181906,1043087760153461223822840873724198025867256101539900657400488609463125906531325948121620324884,673526460478900730513585008696683582231172044959949349,1897366486208743358691307331757614959900690909787172525242208792778731261189333546,272033695033774018862719674,36560905860186850528731031099844751390845366436768623738233747,231612340848771146835420301492893221209231338946856706029080828984152105591791,383169562539985425053913739992918777233044778777977852,4463141884495856229828159517394344139870274390210610668543]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21560633917148940028108683346695838776288767488110153605394724316011692244514532016756762364468315099445165144155608143997293813809932147766657318424799895282787854266519041292800208527594681709256227351407407613384908063498172836981751865407448548806222651836754682404726878639276433926204395296836919157739403175092170364793059286253295362622451913947197009438443226050581519640867045865908648758152479544578101390859797973426498456608829992098872360631267198097653159568943847519174231670630911140030028961678877665806050656479353000703944579074498541229135207444998542797859979737504922515361711467984048460696022388821917857932781209450241448809902841789001632047556430442697567511981504150270537608162378496794685893925772745988756837265008467680572032524590615713445913926520082253277891775379858077943613906501963211485063549655153823404988577184530533225384238952955186521260944478341170316605513796498630018302754788513193242104775989361682421984912657131771909985968822796575987909141949554262300861328345231546429477143333622580799607872007174816759927501238381204460258892990975732691151177091063063824300658453439820223395453720095932967168678242554897180509733260265409159874644803083646896786434926710396521517696593708057217153411833099830438258022447332737548496244140476733221198062352233847009207630678653666126554130269939097568207710772491811328640541554782321851932849196497688259685385064217069009114867750829510332591794956180895380217246302244274103898687918001218877502627240866517222744945189157035030121518217708112571570888254660837352852107665727353950320689172633162050951108146556127984534476023929598151904336557372504753844042744285653060040700120007191059172850179418762840242869696690923490935078313751354840131774131901146660064349940614249440971282705055876425987982051888404620547954368662048303384323181833439048095540330567165421645520717458981489118545303560424492306251861446747800027372600620943594057698282939571020982057276937004017368303678668016433179063696925627355695552295278523878938536779466448422278508290051364132609527559439029118482450673729803081593085483038464095484731715073591852883583902278826964001491389571988545497599124410593011405571039123678754887678456057480273832023137352201991544712249722117165583595995234991652141945410340952792341793760092074574309657025396084807916518395208392823360115458522906797524572672162994125879922562032043149716344607301268743913213344800202817975594875679174492175478865295979502306320179050823409178581185299354510099215500790358307533933927670985837249935885087088783052967209973032507369742889293213515295176810834605206366797320586216257780756517423861915918173630770725369050404006699486721780921907474635777419868423248908327458618952573929889080183518095039215242375884882538582304001167443225592921769061821164007221822)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [544817124572248074930195253588176774886508104273765376,9220037973800803105525060447574696068088347050284975072309,763324409901330114944106238778874816321777620139516982,1897358344798378671118891065830258474461950166047271233608680237885169652370154555,1897368296785529116416005232604602351469643420722097421335693725867575973493253629,6007927340609197902083401641850901210612686891575967393279]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1119254465182866915385866694389152874675924312919543638685257041239203427562386240292837303954640270956068784342621153830927860439398370827930800104713129083779680758977472392513909073478872111712890594562713043130157625796914445245386254353442950183897458919588345229048387986020459595760032182758359928645393165730275663515648258518711779391020515982407886868520403294206569045148419746867770147339807201814812858332215486003424667689208792105584109877893109519140906097450315507220410604327969057192318557008295300660145536574293802181850720026940347113268662037130451040801423902120156524131875951208414512146496466382576107895602976698282442659967939137857078241363643798242108435635440548010507825337742013487675296267311312861697145855549522880688094556211196539573520913826505038793293857714662726587006296173578237781999543693170318221034331591727972413260325008644120203378182165013108646942449123259852415145513353213263130023290799622288071619963645061957585077109034958606585535625789651608771589744248724576321308160897013579594843803920325458741991910408051119091566081675549728509174398400516464815622262887841349085197026887828675763246267650489524834716126890919529584633714681400289599166414343123300918682334112796637298454250288743567780719419495259358715266584557728795800609240240901935556165106358045410092832172528796253076828157883422062270809904662454064127180781825492692847818236249885191325191034579120200678092106045308391847186797201421473846077529239481432625907016792703701790684373745551956618323351228441650712557204726195479206105896574803534896685616303799401492331564723441056882914499351206685571407986514444358399500043739092144177839118049323269100852517789846089041168635580705746203015905723924222918568322060055533419554254545401658388357280531065134502654791125637244429533368893896523191947886599597278255818395609016450307104418805330126862629759538464283717638604064138632639264449768484128521171489582124288533933971219839054633226845535606671576918939664314788598248107483383556305237270177992338808094185733528074782495312085293721120776091939902697682578024340017879587620818791785868620863542301593474590942118816531975125458007665999854642362338895618563496058705236573033482774806266494476026882391834252553158367693372934460808071550009349745299593245902484022708497991491723843179235667215069672828102498652817382904565528344146414868705952376483731416234554411470924503915450392082438662418715000968866215465151838086714248692494304315997563262454261425516214615976567371623179077892764369052632049122456432403539908492242295880704247090889837772141070414824124788061021355068182761010780540088348527310695982057523071813668804587362192962575687905734324016013032886394610244353025980816174854736682844083105203777679995055044287513795273197563609016370678509955710115459051162042988990853688244743965788)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277676487720903760702834747479836645777670442869863655158]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 247 s11 9728 (Replay.Compact.unpack 247 9728 29594233461840827636895496789979807479205390371538904865914007424204830708240073191875049449609621511652019756944319693455184218129467343073323521960221211608948523433155338688900284312540384987006217855133548377797599330392117848166747704550244835310237206066251318898769590910167490939405587936042755135681679434553196526335445933327471772259593504048563610381064345598789750164371122044639458796193031089004117929532158415637894228999197955841755139581523383911289246224338833325335020629682033283493376947271773300780315232199083157300086744833767713945489095319203616066575118027236850637545215991386460690100247301441122330037512900177829953455571609307582503913324455877859875462483431028131831927958352559909488560836397430735000645990644684538536529731980234239059368994070424471852677200799103176866870238353600940394339423420114406026882325974171836220550220547155281109271909999238899058716975572995127101287859943041661288279365686550997077776797714683664475861202776909204710308273525195841986301504380321222845844921688044147610891130049814677426208298835921658927060672947170861382511497233465517110076584108544762346399031706901639422078852048505621200989706244160204055362668766127976061303297962608140688490102060505134317058186142362784205046996595584725689341235293163108867992123533257685725998560465364501013363980212178663428167446335318704217948430424884267401245823735486405154490793048647972246092059938478114052)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282465699966116056603860135901172814854148312222662656 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9974
  rw [show get s12 9974 = 115792089237316195429857282465699966116056603860135901172814854148312222662656 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have bit13 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857282465699966116056603860135901172814854148312222662656 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=113 ∨ i=121 ∨ i=125 ∨ i=156 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282465699966116056603860135901172814854148312222662656 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282465699966116056603860135901172814854148312222662656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282465699966116056603860135901172814854148312222662656 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=113 ∨ i.val=121 ∨ i.val=125 ∨ i.val=156 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
