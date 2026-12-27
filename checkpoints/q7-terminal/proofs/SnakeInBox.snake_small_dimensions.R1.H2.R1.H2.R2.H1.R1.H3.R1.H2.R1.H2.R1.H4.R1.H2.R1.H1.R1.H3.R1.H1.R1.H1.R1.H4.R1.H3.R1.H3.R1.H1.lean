import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 11545476112387)) (.fork (leaf 37934023614467) (.fork (leaf 77524764762243) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 92919001391241) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017446539126980612)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 114910844559503) (leaf 7674638256168252850312)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 15944596496403) (leaf 46730922074131)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 17044108140563)))) (.fork (.fork (leaf 47830836387863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118207768879251) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782210711) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576584) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 8043618171440365453450) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 122608365592727) (leaf 7010483411371519295630)))))) (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 53328528793629)))) (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 55528088969251)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 95119098552483)))) (.fork (.fork (leaf 125905692565667) (leaf 95119098552453)) (.fork (leaf 125905692565637) (.fork (leaf 8412526037914533249156) (leaf 30239321546787))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707747) (leaf 100617059377319)))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875364007) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128104984289447) (leaf 6789194545579406164104)))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400)) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 96218878664867) (.fork (leaf 129204361732267) (leaf 8633913991695749628042))) (.fork (leaf 1417261) (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488486564)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (.fork (leaf 26941189349415) (leaf 61026184060971)))) (.fork (.fork (leaf 61026184060967) (leaf 25841409253391)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 62126769446957)) (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 1466419)) (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225878437923)))) (.fork (.fork (leaf 63225878437907) (leaf 133602945163427)) (.fork (leaf 133602945163411) (.fork (leaf 1499191) (leaf 93696104730989123407855654)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 105015777091735)) (.fork (leaf 101717107859607) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 101717107875993) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 35738222026797)) (.fork (leaf 35738222026781) (.fork (leaf 33539064438813) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705591))))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705567)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (leaf 9371810785588751483038) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377182341) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 15503909063) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 48933703852103)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128107668906183) (leaf 74)))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921869)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (leaf 121510062301387) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553901283135817486237712))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 52232775721031)))) (.fork (.fork (leaf 52232641372183) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 9076798002144061571222))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603545)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 1794139))))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 120410684874907)))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 51133398294557) (.fork (leaf 53332555767837) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 70925010329689) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123709890961617) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 9445746397715736690848) (leaf 63229100073059)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))) (.fork (.fork (.fork (.fork (leaf 133606435217571) (leaf 107598678076773038304280612)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 131407277777095) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 135805726941383) (leaf 1908841)) (.fork (leaf 62129454243941) (.fork (leaf 62129454243881) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 136904835916005))) (.fork (leaf 136905372803303) (.fork (leaf 136904835915945) (leaf 136905372803301)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185)))) (.fork (.fork (leaf 8855486620552901755048) (leaf 1925227)) (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 139104396091627) (leaf 132507057873069)))))) (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438291503) (leaf 132507192090855)))) (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735727))) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 9372026984762366017742)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896979) (leaf 7986896947)))))) (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 136904835801273)))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))))) (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 69827243696235)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926084087873) (.fork (leaf 3162371) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (leaf 3178765)) (.fork (leaf 3326221) (.fork (leaf 3211535) (leaf 3244303)))))) (.fork (.fork (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3358995) (.fork (leaf 3162391) (leaf 3227927)))) (.fork (.fork (leaf 3277079) (leaf 3424537)) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3490077))))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3490079) (.fork (leaf 3227943) (leaf 3424553)))) (.fork (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3391789))) (.fork (leaf 3359023) (.fork (leaf 3359031) (leaf 3408183)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3506491)))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3195205) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3490121) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3211615)))) (.fork (.fork (leaf 3342687) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3449251)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3416479))) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138823) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 16107233392) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 17046790270) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 98966247473176) (.fork (leaf 123155503644696) (leaf 139648178307096)))))) (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 139648580960286) (.fork (leaf 98967321215016) (leaf 139649252048936)))) (.fork (.fork (leaf 98967589650476) (leaf 98967723868206)) (.fork (leaf 131953073193006) (.fork (leaf 139649654702126) (leaf 12080242740))))) (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 17046683727))) (.fork (leaf 131956428636256) (.fork (leaf 139653010145376) (leaf 139654083887216)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 10 0 (by decide)),(m.bitC 10 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374274,39464439811,43759407108,46181904453640,151736094461961,310099059052554,362878838411275,433247582588940,433251877556237,85771840229392,94567933251601,94568470122514,57720213524,62015180821,62015639574,195732667797528,195734815412249,512430675628060,63089053727,178141553659941,169343313154086,239714204815399,459650896138280,486040249208873,521227842523178,486039173369899,21745864749,25503961135,29798928433,208931102887988,208930563919925,490440443531318,477245765029943,490439906529336,208932176760889,204533591281722,490441517404220,481642737930301,525629111111742,239722258862145,244120305373250,525630184984643,525629646016580,33021399110,31408623687,31946543177,31945494602,33020809291,26576785486,22281818191,67385331793,65772556371,67385397332,66311000149,67384217688,67383169113,60941766746,56645750875,257312835670109,556419732115550,547622564302944,556418657849441,556418657325154,538822176313443,279307900653668,279307900129381,279307899080806,560817778692199,547623101763688,547623101239401,547623100190826,560817239724140,543220758712429,279308974526574,279308972953711,270508584964208,270504289996913,560818852565106,556420268658803,556420268134516,560818314645622,379611858025047785011482744,25962752060549764298613802255945850,25962752021863400147132925538177147,36780085381,38390698119,40538181769,44833149067,3490025613,11543089297,129757137703066,120959970414747,129756063436956,129756062912669,402469311058078,402469310533791,391706724319651455163306144,186939257491620,472847183614117,481643276636326,468448598134951,472846644646056,508035851194538,516831944216747,503637265715372,516831405248685,25962752060549764190503219527389359,2476167837747515523381427867824,110874169521,86178107570,111947911347,110876397748,473913975381508598435877045,461828554846805749273661629,110874038464,28042366043830084112579,229723062631056051436032196,113021522119,696979375635865440794415236090395668844746,478750269027835068952154316,325206063315004462007980238,37783490022612003590353,113022505170,2535609513438380717716632735955,37783417958417406103765,67797605706495997883648211980384342241,309522645683378482124132579,3070244840157428127491185905892,2535609513438380735319826698469,2416744297419774144189433155814,309522645683402684265074919,27009186215327559356648,105505788137,111948763378,309522645665370692764242168,3783299521305122734857978089722,309522645737421677652578555,284130628156466261864091900,295012731672674566863458557,2535609513438380746302056534270,1881880445346907620353327534335,309522645665377284733538561,2515715411848028972333639930117,2079960525695456527984223686918,2535592586705838537843216519431,2535609513438380695724521132297,2466273982050450724810612576523,2535609513438380711117683921164,309522645683349892941975821,309521760131528172617109775,302266581756288516842918160,309522645611314291016175889,29856974740725743986936144111046931,301058836456188620449812757,70456386216624323759461067773664432409,111946928411,115170382109,461828554846790351815905568,24177890131257704209623073411109155,479948568225676996370370854,70452816175774495827795735522111000874,479958604479581744309408044,70457359891139638563532955323616923951,110873776432,301058836672297609680687409,22716853402797709424417319644860723,114097164599,3119720129029576518541408604474,29856974740725743914825768682164540,22717170333583424735482398665904445,28558900509164714133691705498046785,3783299521305122741453168021826,23041728506161468258095874416709955,3367345621852282965716307153220,253892933046530587658666959617190629701,3783299521305122734857977958726,102821302599,696979375635865440794415236090395400507721,2080014525801965732134944946546010033033547,3109780340941191465814249509196,111947452749,113021063502,114094018896,309522350517430315079471441,113020539218,110873252179,461828554846790343225610582,309522350535497504375312727,2535607095586795566837647446362,309522350535497500080345435,34831632655246777520477,111949287774,297428516934256594264887648,3783299521305122770042350178659,361484464525216039005655398,70456386216624325530816945786311741799,3179184780067605682467221541225,379620269776376397172642155,2436488466673677744489534001521,37486702611429177889139,25962752021863695313052498836492660,22717170333583424789525594193957237,85080896402675740690495679971961868663,11330139853836081800205657275473722423553692027,2466254643221779512487256396156,2515783127635229228480132157822,2377133843235266637691430244735,301058983453607876630286720,278084522940494462989242753,2466258271770738336373847757187,170161387157173928150219480681946943876,2218641246004390513975471247749,1393962083348219515827364025311779136082311,170161387157173929478096823612882948488,2466254643222374047011697201546,3644650234838908650420291539340,188758245818256041771140290495912907150,32174472685761461817743,34535655966782998516112,309522645737445879256584593,406215605132538870822867346,360275537912893099765469587,336094069753274360757031316,336094070185633119124132245,355439244482743809409618326,423138205676134613663027607,324003336069786156507730328,297422908529495076428681625,493256788495342665231176090,493257378863210619048628635,4090253029095270880087980478877,115168219552,4248735956100614165207198208418,104430539171,475112864947218479671546277,475123491568991181428036007,106578022824,106578547113,484794307758040261008232875,109798920620,109798986157,109799903662,282920816586820935921308079,282920816586820932163211696,282920816586820940216275377,282920816586820934310695346,282920816586820934847566259,282920816586820942363759028,282920816586820932700082613,34536232493508411920822,4863988760683450811,4863953572553265598,37783417951811477475776,423138205676125801732084161,94230647234,2436488466673677744489534296515,2466254644403037725323146432965,2218658173474874514391306998215,27009276309303088255437,37783490024808610927055,309522350535433726526886352,3109852882245806566348700848593,3109858921414632362678089486803,4107742508908417495,309522645467177120492655065,37045314008291889779163,1328615238961551985239647757752367322894812,25962752096817538851017280992874975,696979375635865440794415236090394057904609,309522645683378491520422370,272040040677724198036312547,2416720116099134423836301365732,30992789678531565876414268742537701,34481304692310739782954165007094248,301058541308287839143498218,28883300220580402643788181124977131,301050571432054504695730669,26566230119793120907761,305895277640419090263314930,2436487257009826217531498336756,170161387157184803759869182131056546295,461828407020607583086940664,2525667303217666907345894904314,388084079850297963568534011,309521760167550372834742781,3423140386208715263]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1507158969456194141106588272744574761786922116857079925443804518906811849049746272618865528873320134423796450213937136154643456534404482292459716829757688267910314452611710792734446976410603455248578287227472695120592486819344012018077907053510106460021931270078135955308196546302581304347011597520005410789069731577553305708311680701824249304815178547192521447348026568309347784088739992557458646066674271375669797577150042923533497846046744040534548717126234397288431420005332571533706899710446099786341040912246755809513528181396112579467440337061405239912159290264024324758236606269756006157770759120450547864461120508621522148536127436231522469211886049929943161035499151241109602716768498461617749109422869855068674899471266203702840761795652207781001172947338447523375195349636836846422251832083676510177677439465452627277744264749780074173814180578257201624460573485036108770828678826421210275802887743576752580944283223775570617066773757853709805557862423980706440980057821561377995335778730806198048980640843760620774405421821410163464860481917856344349384272125614579704668030140442466179479112015503638327787732961130633698615996963008641744808890137674842998547576421001545756106691720838850526294230246142623783034928248193414722138636323775030251444575228713831682170361934852641170578790495567989382616627237344459269457504660442514424010450761640315528583340844361123590342961504933590321188424749960202079809508009120739672915264565297249086100979170119418446187538769296434307474644458280332156033672810326842752169374344710434924024164604683886286029724048399615844103395211773834280173560115596832091814876365173373637462491638366037188960958496542457215383551080419276825191056080257930475659380837205286289651425207400944290670325614411700230955650536560044126629611486807406363879806104583545731819697860968631782061386266057414622558025412405425062871072315903286177602264413023991205575837324415038432176755514745365425617961203666574365058585791227764573344512647482506554244416367164690426278381039426312149403887179354170910175703404248974213554098927165429523290876334878898257925352629454779640853358236895455305197604400060026796417686251927821262676810124645786462729716414905639527735169095002817774963499183534140812931276072019887207964054461699874564896348262918766711701653701214469728491334481388125171834144636310986570503131079515042936772544079678186929840440152019608135537158468619604014574762633572056157318047151116519835627818870345613904802741763075536387741248167710624246315781003037668906774317140978484771809594295055606461966859691168332320957220720407410511126467154382812342685546086636873463933539654228866225588866200092598564514683281105173918357090214734508972506762744336623875351993055950616621255144709326512841968665418037061006234843013253082485873164442406199862347711590258493052898436426303736221291267889407864029921600626718828539640890126588652673789893708234023685105173386042020037863227516071930660034179900543558491022233792563091378234848232144335913641742881662768801449186448088125654747415908221755704140965178058628336335443352938111143135439312840074384723651533131976652205764408203256657877721006715509628798555577689596440667113320204706925578746615764138624757861304531664574031097696243785836975671343213819345290185446397423253547362992681024519720899566196761291638670288998188547078900114898999161499182928409375934518509945583276710085222555243124594004187377067292496458854807505349338628389971037726092689187356502990108488954220847721095745130819851348166142581155157530971507893384799077554628437777469208853330244046830613291275774011607827212304446940885918677059510453848082180939763369454008337238130009327633860818700569104507215890556322470344343536081713648691400320285814521928674522556937973310113044184080354550482869480659797406174274872260687669970349363967510300327783199110061818011506401613331258815691045871710078052039461040577142036210558591022271139126795961727359643375831512880223708311768891386133754875644107732744557131571878317238125710886560859711923209490411386801609284252970325997044423987478530348436870979647963812516350542757574991689026474193605758336972818523482222623400339337103982404510060199967330541996981867870442044426461097327632312987007059918672077943939103879755208949083199369455749211374244410269349446658)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2466267943767591063765951058433,2535592586410672580881959850502,290175846811662643952751118,295009779797257610433040912,85080895838114635599865756829499789842,33059303711606328693268,2535609513438380704522493202967,309521760131583148199023131,1355848464654430051046900471439995635896861,309521760131563356989198879,25962742118343085810029934066700833,361483874157348085188203042,23041728506159402168703226862932516,309521760131563365848551973,28558890586300848794977315641627174,305892768721132862574301736,170161387176995470575400141674656698923,20771653705702033333835079387583025,244588336937372382973137612716209869363,25962742176372263129407868882031157,170161387157165460799181430658956923450,37488107906035924111937,2466258269556516533790123364931,309522350373304133230170692,2515783127635283271675660603975,256318840042486368486101576,85080490189924980418096507144166085193,170161387176995477069626962895728022093,295010370201167567222084181,33797732162838648164958,2505882025615091100518956274272,25962128094038823589387852846207588,22717259512422034579756152682844776,37340732067863076672105,3783299521305122776650427077227,76513317484,30698553024673011176049,37783417916627104862838,35569556421802632581751,2535609513881102575493447619192,279289021235282238562308729,20771653702080126085702002455220862,301055737187024657055355519,2951402603913293970901254083200,4209143639198070324804252406401,3525793483957514632296224035458,4090256657200985375872209490565,8600633083084024112648552952435334,23041778053986333224013949181923975,70456386216586847059251190246918001288,128617809089700860333219428829049656055407378109069,20608740580117087444354386637886105,37045548195469024039579,12489930944306560906876874857156535253035389596,50514233880658499576133231711875109537,309522350283243140362932898,2535607095586705494857716994723,2080014525801965732132583763304575209902757,461847149182795861154796200,1355827192138204139176572763836292007596714,3070244840157428127491186430643,305895277099934347951739574,10385851542738602978499239236571857,170161711725256063758011176283042091730,305894244640800547561444052,35420883443539787682521,156867889997223168094216697181403484891,374785747035486605189780189,461828554846755158048346847,2535607095586795531661597348576,3783299521305050719057461842658,960849276335010646989219394831348487276977704111641320,37340209683300512240362,2535609513438380704520614154987,3783298310312817347042902774509,23041778062448813961316353404703470,309522350535486500937536240,379621450331966117467984625,309522645737445878182712051,37272306354354142867972021413906551431710042624757,309522645737434879845339894,20203696714369596246749858442810105,2832519253416520878227651760891,170161387176995471165894145605902144254,2535609513881102575485661975298,165507790493534478637549062653671510789,297422760703314519340651271,23041728506157483707319558921687816,279289021235262444668556042,213351478877943934578174558548930466578,1393966071762502398335646880902301729035033,388114462911124956307288678124899919080918688211765864619040713829518284100392,305890849899371040868012841,305892768649057676350329643,3070244840157428127488770413359,5149955419769191545709782907355670434798435970463198606756455500682041,301050571432061099081241402,29856974723799454220641849069540156,691528879971449522330355999681588249727806,3644650234838854613822638232384,3644650234838854561046080099138,980083670035276188008869594834051577025347,309522645737417289002292036,1328619227943643245838070093899788701012807,134471443490243762224105332146567265596027457278793,3644777174263631538324915098442,9024387428850178427128082408408835087739501991895963276114,3109815400085126236027799638868,1043088257780284113991271706722915824887443982963862298111856204550844467766145559056642347869,1393966072005891295444546541985135723156320,3119687488328099291270843732834,11419370059878419647158365545860070397085094755,70000468031373033840698249806469145789919495051217829455981012872697403036981326763604567490001015807]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10660531343715930170198817101330817458341200306431446527486357889764219731674589349873868366664708688133528631815547476291033658807343968235155239044635486549873838270205195132690671622970028656385781347208902508122688613289651249727987877801478137241056025984995234183586273278173167384333917626212530218814223570158752964287432508045394158474438233832680852276038619840121679760270850305759385698112400142615021837628548301901568742968645918757519814023379777125114154004191627229234597434203081277248235259088854820117609154506061822484582731003955042978853755917808820376670648164068539518307976543976707424689212862552473300542247702094872951330735188726992994161592383929311621526471602685829552700861047039380144345204497468540077403628781389353866364473197622141681571942713876161715833588218435479180870211865333534226440420070388327697821075898749544886436831836264121912894484645794467192953599024552140956851255907080401066311810351926420374783768128997721032866959546508200259227400406497689932010780952692546638407786327503215372097871215257030853774283443518499653433733489344673931769414917608588898337747302692667440393857496754421721742440436887867298801332408371798991473205044993418018492171347689892905736058773031046418189690978913300929615827526057115485596211294037445008523009706887566068948312801856939896570198019076792252037761935493458161333293826299757718750748493180531618230679590725534486866059558459120413176977888416568113163176347816473436994096940738308050132653467105392947216416915985928159745270866079179816786557484311698161494058337244308861581546792466638890333973473455381010530347786504223523413839270971575611129419518906699741409911675720199457187887648759301424451615388020914624370533935616902870257317321723354226429918075314734046016716764731364508585854743282313676877951708912643878650830173935560396242113596089380399170923358087504655287964028781693803735309746866237864105080464916408031696736972275486494589855491739411703417708740162607255859288976504753770707923606376511190110476448923318306134078109439284340970698462758917443783815446168844784764636652554499259705967682937598959948569923453909041297645658964728861552446017506078201466924579353191108881897539769667706886991203288329504473300945079646281587669368518822406737053355637626118795422242646266384206903464061716321868364490703277816900260134252083345875807432900035709488818169692224148381372401833879298476299390308154254944325707098869077003824840179660607035196746676800403658021431573543430602727018129762015984949120741683728724800969506923812338210658077652777128303498607555541425813492569757383760512767116187619143130196882804566627043374556525592231672660679553670236830769726454820146682864673522330895185163221341961202001509847129293326296969060673863314723170526396574439435521033212795001577570573072856168042299942838927949322943307657857312360018557135285469422023321418208360726683016025174027228578383734472479168976746586487018657799487883045640824071671727887057375425175647685081878392777951611314169400454815407772605450170927079170111414961938249102020407074651601116812192695335161432289971984955061530256012857952290491960022222780305393189466746583148232202581211447153769208778938299351715539332902796630223948238133525700556666288568070913063219727730031410747035955977677234210079218577001039366)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3451289536070116275736671834860769418646644771804644768067412254692416,34683914569881133913153,2426604201822715916414916261469836097807825280003172795666890452309090,1812555803146926324958976578662,73926408317960270801335313725034082077635126551810031128745188,3783299521305122741461758973163,4327492740471632795092714811191520942702040334917135913514711586215194,17039772999334722879350224727990971728993457437,117302034469554313039347094283851737690084455643236942274450052125903143885902648617070757304718398975]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 200011129663743276591739710473849355118037582147532806474051790371142987251442954062684347850524659053311999759816100247029683116078355048593644666585587944923145287424700633716190786283601184389834860330623315890548755298139799351003813847669602128835598273812926873566314095304737087831150206035329576213807600663639518685626575752782071311464560240253700083516209445152910947775368091472032952441067698942460563733430417915340687180292713530244396533003801818136392217196376948024393148340200711319711478102114815061838554915485038222172555185677277620028563182974197709545043082368621298460300806057615989123863853950920089611690905942883002670365211700526897781566397069896590052666765515606886730867767515309798359642387859973375816714894336479589051567460040796593856243627373217536473177476008500785904492508287253725614783848661847749272325650716190674248338992509013019242173982007544082408140879491759901439961927830977769224810331607693135578653701244078464677340095137107353466731992439019290681107290745264818861458008848230460356330177329633767090707247217699017902240662288854474008935175899037628924151534787262757983167486011260872735909816181963019451284578864526834945636786286680082804979055214554990893445878112176234941599445785773993315841897138998475976258102227927516113242594388444781786859370014102347851182035778273504106725851391574615040694435925257511902903136562662827387805304122938446615821961899299007332886890059527380441821319696334462220372610748465797675636027516160068774795305138274303748063867165853706832972798242580919748465299210071840205445270017167854616872095174622992051051059196365526515377098526544564691455082793435921275121589649533040103747888225609617067737117139392431700526626517494209833481849558085433998091226089658356646565522477295742389806619045362574753352653689283068502751077981594919632253063027067227515146657897329363152806486201118927223509304105635209781197685401080630446736699188560193340809697552751188891712618821085428973461556024374839980266419656881145187982931570034703706177443334055969007457917246111051762847825950459628189610091611155226659258284407742010685375003261703243179528591389624662219574828461003155739968632715055657806827296085820607555519372610644792887203905532945061601214689544017148197308496170245489133377944016429838537793289486926838772411596219835413664689686789057104867912212009296207120236994901635697262312234291226805746166843554098242326655972769228278007510880317041216054611724639558504705208095675447877265889950225848009406096088653085173379160951997703065164692400273543673637336909365725259061000367499057382300552264945691826918196073532533179678015221633487189797076341832568216042271645911578173235512861541819514060343040640915925601301018094617020)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295010370147117773816501818,4209143639198070324807473796667,3109849250008075445639591138913,2080014525801965701904715870424972638721706,421299992196047125531079035863861573894271645409890295249726511012,22717170368644487329777069427562405,980081014338009270775059137010055346526118,3922011666748075786047642539943,3931915179092356450127590856616,980083673118519399100934949865848626616233,1053656457583983062156214042146859813224137335150679978,980083674092193914413082402358827340208043,296216333230312001515492707698289744386466947731892429003981789100,2426605850139807202786918917769761272425323240009570851928918209009613,56377825827973983311823,25962752079892577376419072032872400,231612120100745942380542485474022869566306697903131789934570375563384883943407,1882541481608969668894123827674541152086617454772236191660188562212090560335583224,15361071412648490460557883400499744954286767525852718856553577071047705955673285728255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3633651271402195050168975299492901051891049845426239683878311585704837556392013849605063723680494683830342124572588763826232111878189289319437484675491145741027672238739856545747129616389431019720780844656538895646208303126205819447622747941310517395213456822706860804233025989282994224220029508920211302139183626274737814397756527667367472464371087432216034653148107832825749085281681577264288835805339165578628793030717870265763768196303559654554295998898399340201414913955374442966585901419535897498515114922728819723188334273993500458838334798776750538563220009156115065476500706648893223879896132348142735090679399350269538845511327284067623563223969619395932661112100694299843762046363015475073207675726074019083771412446100472530258095518792844153304548779817349644633441489968343836403989841701185722028614291703020524581215261816306401258889300432127122540965053785273585644438546960634183732557367231923739242645512870677465860571238657737941911878115873883824606341376491719580246829115986346763785422779399069023493554749621473566069457410117577320775657464372493117856093330426250214218488476990620981752170930627361427954680451249438966099331413020611125700943757249690439471270209492765858569617971162384475538175018559679494452270971019047705333681575674018945602950114818056929359097898463306471653507024755918214980371536415899270440228471130722721488338453211286243000754656952031872495022508015948583725795396644429874278620422703798954132946708840800894531333884299901854738185143324971692161586205620334402248131803803218327619724408314822134677732367956342949111524102239500077759776451442221991056617068210645034912510126241405397328263022703432103982654050047104577654320531667361886778599652837964831561760132826110765186698682795016959810860470681485425271959485382683622103195308627826758702322749853463489478485164460262863486221368497902271020343159816417184582094410505126471844856390254135723908319383120280477331014939803068791360884768699379998212179709065551680014388885933571494357610125470956328770291712362275807609215702477296598094026191151860542216925001372203469083838092558899564707287101342839238240207436369216268413509425718555547777009562587319932396817041559986250203548825395901370730068118883772944696392669295903772268186074792859516936666803708644671308334843672277428891912479543753948252232691732940611871282298888909723949573332147133189795980098438581031770898551375817986002422833443013192155043290618113996654232013036055627049214788957254927878863605251409513486922478661571760232101489712728610781568983947857325573131301809802632276425239082985383145816648608885167547713419470532471075444393360697974478720381990090331089413763459368918770876047340283493712049376027617456122407363904139132071502936720992351566763499527228211628534044770785663817857596000507616147282525762471895498384127367240559349337353506742485830139984499367346333)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309522645683327902709422234,309522645737393088470423710,513810151120622790387407011,170161873984536519601259507546806950067,22717170333583424789534391629158583,37783526016212301486299,36749967916137334839520,309522645737428272843036898,499298908349729660140624099,10385802025136883935279261779663076,20771653705709117892517455813318900,309522350535431527503632632,309522350427358332196886778,180784176036588914836150370941794523565,309521760131525973862291889,221259253295808386007865785,3783299521305122776650426030523,33507798548936882687172607150037442,2080014525801965701908995551081076813109700,2505877189469289026188574595525,309522350517465499452086726,25475964284228668315058909844969927,307093723817687866930764232,24339961226686310160317237124536777,379619974628471217819818442,213349856354515998466567698872810674641,29856974723799454148540266781776339,28558900509164714061609924083751381,4103816290599479792122311665905450514641459673,25962752096817538851017276697516506,26043881735236867899202532417640925,379621450331966111025306081,421299992196026174905197116686871268552001065757523653564035930594,421299187329245390578409809495377290876895618509765152810034174435,421299992196047126992669892511106636577762886390893441012972034532,3451289536068939175489829876040458434134199795011710231626158680480230,421299992195954339176719028146635721035103395014541525167683574247,421299992196062092769436160956989042310449901129014717762212108776,421299992196044133837316638821930155431225483443269185663124019689,119639119877353050294051464213141002734,3109777922941762106782305294833,14604345177679506323814398453488114,478761189788583469438867955,14604384796597057030252070629939700,14604384811106233513545798992402933,119639119946684946196362259392931207670,54640307409275102879584191357810505509883498188499552324590072,119639688319679757180272311075300055545,980087660072320196240761681482016020896251,3109777922941762106782305393148,1043086265026529645096009109560863876030734246386224044821938423628206391223789740336997767679]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6924846168620144433373469110611097608577656243952988756413253664748360228707701285376826500408274790552388065385103615054899354283673287798713990392036393101133354792328498790662585313244150658482848757329036123433151350746311430870154808082205632684783316888509797027963262225177227469610628677590829771409475217534109490966812348036001243639251364942653537037592018323699743639667571681356198954769219869719291323757945477355140356703848153575605916360146232683480917547946870297464950409996822392458673487185389481031107647228049001140971944752822717969477954761684653635361189593865801776089386318968920698622569147974533915281981394299736631015057932518997547921201891132672626191441730755073379224489730901617331467624047222673404544792205654562715506255922853768995005359520036745358688640529245781299743803774230601085461032480724275219018050725753388401811251609126383795492393337913879147355526458310289109217944671462721633157659740760171696426456949418156044137788375802793173012571335713593912021782670885244146895871891869342303427883768480236139048621007964099618232954035469962759852836736634465716877900285880738980498042517208273906555538133184387105629143220192350916324588978787865223427788471601718937096145956026572001685505322322530367412322925135260044126491712763657632513868705894191793393867596248838204047872451967615562307523073853771207305101762882441126862506307376229722656340271742163445936514099079567888044074990723021905056188613682213004193869917707675058560438500094765063721315529689736326177175943884974694262445621057535903313919508738893594269815481477094500717050406124217176995805756984588043108576816327429064961734149545372803452393284353429008050528106022034413225773556993071498844770294566776989301686775720107530747418653517638980157657464652408090544756007252779851813147068601052609380938329044100893038880039806393053905153890152403646338151209906502876263699007541064030966305384524909251607468317430047927015930888338353455495940203352843578164530134663954160045356449074746925991558813801055279551587571432620479354540548377947397154908952368395233150451346076602510975832391794386593479798063301340619173092235171759710773037562714680386834878081962773377948213819199014009332543830638252996366978866812950221928570015377087677624433405638673272805681509916023333175754464318048511264714363211976768029982001682986077006719924989839524621155474826287440987235551993957765280877127561686374507172680262081263922447652228180935591284983333490552361205324335105774972257589987295160878575535866801055612393120682109020187539043504944962426658727467635994448802604130709928822961874982777796000942710731838447381346409911865118821208693872701372863752753759924041322447605993322546456176518618366242450653062753555487932676592183229763292134584871692100973288751434977955265784703787620460199410027674422284222283421637162793570263087049496031234001611103320615624394469886914134829283511504158805975723619763481641382649334084072097413663889455907423806401581248841149133266650978093264778513940769604284502874283294942851152195264988110580800638660427496676636635628231273641818043350841250765581020846002143249)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4090307440055771812398194137612,1257864355311818869322107755032,3169280050826692269940902631996,500954137036069310561805299013702625368667,307100217990371321048603232,15543196574248815254807607972038744032841164038568318310952904890193882475126084639335,5274040586543808204226472801376873,25680714168521618987631,421299992195915426695535873540095023688065716665901169501793065589,20771653682733623550872448503782006,20771713137704694328684462357486200,421300393930426491443104759030618352803457812374003589984644143836,10385851542738455350479259406703338,22717140643576434645281518821972727,3109858921414632362676747082488,2535607090125460308549718121224,20771653705702476253851226115545868,51428123453277025217091041198977469586892113998325706556087114,421299187329245390578409809493380852625850253829481712780326116265,3451289536068939175489829876040458435189033603684096335410221793844146,5890376439285625014426925409932515304996066296012415176991350923753608052464220916032783731803855690084031482,207402853918752475873754088659135702731179286069841996110584888477322567055806538632207359]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 120560571305647603950170505323738961758625439268347115894048461476811866633120076603471349284969857227760447632884206143192885224520246036217722529686700790527614709581943272178941161649485943671035839410384539825126078534407013890353858550722108270869530418452190509820063014980719997531594286930451442794350481521645761489504291836052484161314564614631203383916533897641153928205114795943719187560175223132525385453619361363418572512300930810968799596553687248570738624762320538615734058644638351654072782364850213239000179361793420254001848558213914206892235371900943823025012874711919695657066716522294882901393678703588417812710734069535524376390063251795950764843166189013992367643320904214906696704430253798077613178573955256021658535899289411266783860699958304686534447400949785430144852756326086033278914324770526139549268736285241623483740323220461428133615557491531557840344201063957432715220096391061764137148772891711962568258745169637960999496564385576841767658045360838339959331160708286672875912718066317544359040884566086767683233686673392493098008098669787246717977833738850197520715365807880136838151730044173265501608513659025559944611568836607853177970870657660747206222834519738806773961520929905325942668011078813850610986984740151119658014106080656823136972242898893242015766851300036469347298495350240644722558589672719659739642435966870831374969179855031588693093874362987030238575260264064807277115128688483725917417846264424970462872167664566146697477964023025304355981623612109967362419473131909725644533368179282263403820366812134153177078470553091910335047766134627979253908228878806911125799056817151339386247349033661835360999223466266192506790232901111323558136773314023567811814503015497332094151995469279545047321855671859670094266583885809633495776135827027333076083621813552372483673703183280235760152236195735907297014295507681999924850850976786591098943067411184569198774009281474384560812903632777902138604900611711211999895236945676654414615957219660381560925115033537278481054049905788539307773192534029109471732678619024574388443469816638507426473094728824523087058877654843936916111629736881022972421337738459872557729062847958588870155274360002247553638855132643002022708311744811440952752149651005506717714186438831179859170579023957525007731748447536323817075176815899142602989575726431488045066271446059843520921563147743198011268427789362111864115777851337857364828777788272694306835713525004783288810201351677247417572479972325763134574876921404993446237165794189417749601802783978878076929240853767493698763775098252840313812730020377686099063706259488000901329673518135104860817662460136261374322100424046055463305199210565110145886665550603655238816288043500654859876596443282017158431593189402146708464783843851231013519386603774816558978996889144611651747423338048019351684086932937947751475413718675003721663284307584884945562366508393061363545084890931387158554479671403982664134593535731426175908661767286470340161013826774768326869411356996937044898729033350983176157227585701179360865880711028339838681428849144509769398757885856)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6277847101230105617320683739980769934512287747058034449478]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 71 s6 7168 (Replay.Compact.unpack 71 7168 16532305219179223571366145414847472123586236052221488190565144955739580266159175957867002498076167462609385293022648061954222535443112034459943205238849116040435082360548208921023940268607831589416392856961260586306253297182630389038609102303686321666621312411823162303662031095662022828656419939266311784155351366655709896008359307012004779354880049485920089227028021343030800)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207098926097491184183963791096301288039577542110424296587264 := by
  have h := step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))) 7238
  rw [show get s7 7238 = 116696714934482728207098926097491184183963791096301288039577542110424296587264 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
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
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714934482728207098926097491184183963791096301288039577542110424296587264 : Nat).testBit i → i=29 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=124 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207098926097491184183963791096301288039577542110424296587264 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207098926097491184183963791096301288039577542110424296587264 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207098926097491184183963791096301288039577542110424296587264 : Nat).testBit i.val → i.val=29 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=124 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
