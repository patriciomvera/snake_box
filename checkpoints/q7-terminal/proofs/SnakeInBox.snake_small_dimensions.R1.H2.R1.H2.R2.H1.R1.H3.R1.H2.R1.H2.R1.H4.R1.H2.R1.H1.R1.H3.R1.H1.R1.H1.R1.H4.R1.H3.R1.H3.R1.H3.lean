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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600842271574514024582))) (.fork (.fork (leaf 18143082831885) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46731190509587) (.fork (leaf 46732801122323) (leaf 29139004497941)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))))) (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 47830433718291) (leaf 47830836387863)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 18143619751945)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507017) (.fork (leaf 119309428072601) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 120407194820755))) (.fork (.fork (leaf 8043618171440365453450) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 15944730714125) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 122606218076303))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592719)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 53328528793629) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 8265006124671490523280) (.fork (leaf 23641983311875) (leaf 23642117529603))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528088969251)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 125905692565667) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 30239321546787) (leaf 56628003282983))) (.fork (.fork (leaf 56628540153895) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707747) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (.fork (leaf 26940786663433) (leaf 89462576903014139050622984)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128104984289447) (.fork (leaf 128104984289445) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675)))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204361715875) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318390243469) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967))) (.fork (.fork (leaf 61026049810471) (leaf 61026049810447)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403519221931) (leaf 105015240155303))) (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 131403384971431) (.fork (leaf 131403384938639) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 35737416622121)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941189333009) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969)))))) (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497320592) (leaf 63225878454323))))) (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 93089501971846011145191444)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 101717107957911))))) (.fork (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 101717107859607) (leaf 100617327796375))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))) (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 136901614182553) (leaf 34638576050203)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554)) (.fork (leaf 35738222026805) (leaf 35738222026797))) (.fork (.fork (leaf 35738222026781) (leaf 33539064504365)) (.fork (leaf 33539064504349) (.fork (leaf 33539064438813) (leaf 35738221977645)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 1564735))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216672799) (leaf 69823216607263)))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751483038) (leaf 35738221944865)) (.fork (leaf 70922862567473) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 48933166964805) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779))))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 44535388921869) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121510062301387))))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510599237829) (.fork (leaf 119311307415701) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855)))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 103972048137830297584173128) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767885))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 53332690034719)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 1925227))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900137643)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 110016824868412175078228012) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827)))))) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438291503))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856913489))) (.fork (.fork (leaf 62129856716849) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (.fork (leaf 132507057856721) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 64329148571733)))))) (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))))) (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 139105067180253) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578824415)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3318163) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3178765)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3326223)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3162391) (leaf 3211543))) (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (.fork (leaf 3375385) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3490079) (leaf 3522847)))))) (.fork (.fork (.fork (.fork (leaf 3178789) (leaf 3326245)) (.fork (leaf 3211559) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3195179))))) (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3408175)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))))) (.fork (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3490125) (.fork (leaf 3391829) (leaf 3490133)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539285) (leaf 3277145)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3457387) (leaf 3309933)) (.fork (leaf 3211631) (.fork (leaf 3285391) (leaf 3375473)))))) (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))))) (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659)))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201194520)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 94568603549726))))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 138549069316126) (leaf 139648580960286)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 138549740404776))))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 138550008840236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 61 1 [60, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 10 0 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 4 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,81367350284302,151736094461967,81369497767952,151742536912913,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,59379265671198,59379802542111,340888606314528,340889143185441,464034445496354,94567933251619,94568470122532,367281180872741,376077273894950,393669459939367,376077810765864,499224186818601,19596021802,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,195732667797560,230917039886393,160547220000826,230919187501115,230921334984764,230917037920317,459649822396478,477242008440895,442056560644160,477244156055617,512428528144450,512430675628099,477242006474820,512426378563653,398961164933269543421546567,55572861000,58794086473,63089053770,55033827403,58794152012,63089119309,63089512526,63086891087,34536232497912903700561,204530908565586,239715280654419,178141553659988,169343313154133,239718501879894,239714204815447,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,521223547293789,521227842523230,486039173369951,521223545458784,21745864802,25503961188,29798928486,21206896744,56109797482,59867893868,64162861166,55570829424,32174977212080062009457,208931102888050,195736424386675,208930563919988,477245766996085,490440443531382,477245765030007,490439906529400,472846644777081,490439904563322,208931637792891,490441517404284,486042931925117,490440978436222,481642737930367,552013629591680,230925091967105,244119231500418,525629111111811,512434432610436,525628574109829,543222907768966,525628572143751,239722258862216,244120305373321,525630184984714,521231599505547,525629647851660,525629646016653,552017925083278,31947657359,33021399184,31409672337,31408623762,33021464723,31947067540,31946543253,31945494678,33020809367,33020285080,33019236505,26577834138,26576785563,22281818268,66311590045,67385331870,65774129311,65773605024,65772556449,67385397410,66311000227,66310475940,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,257312835670189,257312834621614,257308539654319,556419732115632,547622564827313,547622564303026,556418657849523,556418657325236,538822176313525,279307900653750,279307900129463,279307899080888,560817778692281,547623101763770,547623101239483,547623100190908,560817241297085,560817240772798,560817239724223,543220758712512,543216463745217,279308974526658,279308974002371,279308972953796,270508584964293,270504289996998,560818852565191,556420268658888,556420268134601,560818315169994,560818314645707,379611858025047785011482829,25962752060549764298613802255945935,25962752060549764190503218990452945,33946116849130403926228,35421892403824187412695,25962752021863400147132925538177240,25962752021863252519119547878772953,309522645737434884140306650,1851340786573205404646491160354512563736796,33588581533914097254983533853282527,25962752021863695240977312612389088,311907879299243541086212322,23909610725211147210979,2416152805,4026765543,6174249192,10469216489,36780085483,38390698221,40538181871,44833149169,3490025715,4026896629,7248122103,11543089401,37853958395,38390829309,41612054783,45907022081,129756600832258,116561923903747,116561923379460,129757137703173,120959970414854,129756063437063,129756062912776,402469311058185,402469310533898,391704363136410020340699403,391706724319651455163306252,31289353326164871090445,33650536567599693697294,394124871286943072905269519,33945864629959086248208,191337842970897,200133935993106,186939257491731,472847183614228,481643276636437,468448598135062,481643813507351,472846644646168,481642737668377,226526510551322,235322603573531,222127925072156,508035851194653,516831944216862,503637265715487,516832481087776,516831405248801,25962752060549764190503219527389475,25962752079892577304348280902127909,25962752060549764262585005237047591,25962752079897299832976133247766825,2357267556681259372349974155562,2476167837747515523381427867947,2525699946428766109927489311020,110874169645,86178107694,3050428136091370625695794991407,37635807919851809476915,379619974628471217820340533,93181881081063554290827707446968378520659747344696,305892768649057683332469050,3179184782133857213496648732989,111947714878,86177911104,3060342529211794655077980967233,110337102146,111947911491,102821105988,110876397893,3050432971794649084212494340422,139587144321126226558567657786004550357399794487623,114094936392,29856974723800339790458176694391113,25070326037989090763931326180462924,25475964284228668315065503156441423,461828554846805744978694481,461828554846755158853521747,2535592586410618575069825765716,473913975381508598435877205,494455678061052546466845015,2297839181240535331792960917848,24339961177120204072243441976840538,23041778044314926414897535674814812,158197117715687752731464747466059223391,295012731600610359648588129,2060145022143449308805405741410,2139382855178826834701491671395,2436553755900015486631912182116,113021456741,82956423526,3050424500902124420003460845930,116243075435,301056917940763964056211821,3793203039553154290014651683182,2416735832577565334771339530607,291385511383846930658562417,36750364204313750999411,20771653705709708026163038458679668,461828554846805749273661814,295010370147117758516138360,278084965896596592349352314,291386101679666085457367420,20203726420095426365493659035701632,3050355591687630447788254073219,3060342529211794655077981491588,85080896343200216257398988732896514440,110874038665,2436495720376259463441191375242,309521760167592166357209483,28042366043830084112781,229723062631056051436032398,30551231273664879989139,113021522324,2466273990020326973536880857494,110337495447,3119763651097492908273139454360,696979375635865440794415236090395668844953,478750269027835068952154523,325206063315004462007980445,484784271504135513069195679,301058098658518453699350945,37783490022612003590564,301050571450086497807700390,309522645611314299606602151,2525627403204806843238224007593,2535609513438380717716632736170,37783417958417406103980,308303240906006947791933869,170161387127468202615645079795671437745,105505984946,20771653705709708188292620749050293,3644777174263631533926868586934,470277161668759962972721591,67797605706495997883648211980384342459,301058836672367999631790524,309522645683378482124132797,301055294375075096216506816,84567036354,664302963572076130396118206641637491347908,3070244840157428127491185906117,2535602259293131225968621687238,2139382857244862184151906390471,1992894264339822927009259099388007521128907,309522645683402684265075148,1881890119114936044387171766733,27009186215327559356878,2535602258555153365631918969298,105505788371,309521760077484981921518037,170161387157184808187556202357419348443,111948763612,301056475002715806500065758,309522645665370692764242402,309522645665357482517565923,3783299521305032704646872273380,309522645683343295872209381,2535609513290716715134036709865,3050424501049752422387882791402,37783526058004213338604,3783299521305122734857978089965,2535592586410618522293267632622,309522645737421677652578799,2535602259293131203978389131760,284130628156466261864092145,25475964356764217491936660864537075,82956292596,114095002101,24015492156778941603716304036172278,2674044785940832235261180187128,295012731672674566863458809,2535609513438380746302056534522,308303240906033340366393852,2357267556681259363553881133565,1881880445346907620353327534590,2535609513438380739706865816063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 228838082035216036436210887079066242626156519202286944907802445426009278757546604211480523586401456286451900891085057462052710139769918016179764338615715081574672433973394771453162767859098183340901724846426885503416317236464675126852027343055180639482260737616574212624361487838908400546642206189233400719020405586533345872612335850001914505892573818689033555474538681132729649928961541481551667341273108255404365286374172327664443587977466082220793010382773828613086923999029742414146088942607545928696485568357148284193164029873699687558789371709779443027016972704434276089275359005634883974138154778353930168835192794087261208055908683487372650177918131347556008319409298769658295577813967528663923090765627791247033249342390815691161620685875732208159686750696461212316232355305693995433153377019738688093543340275602734604223600670253362263259214314663785129547343245979756715844694494772419903501610744646139736807780041711190921116421739196823589851845329501895081350804025682029049436466896082671117328551554598640895885798823387387833042702246876378024815007397654338763569761720302660471993006133929357681154923620951631475422238706651857520821069771745839313036440502865942121073248884824876066132269968080335244324279351264221880256982798038597804032970960463147274873382129039777161714425409088938323266226410433853421792265538384724321013979380761014772978306498458843641953856044252281179305496864784251037481574921802120791441719894323912497862883741104269578684827703807722848254713258067659700456413411455196048730691519910252101422967478926560194246756009508537094146315690326957069746600205687884703426624491119850292350945021998525265214377003919201979487443408496483047062088723481773865820119196737100168776641177914368478520896457560909574116516779446726459166647640862971338797615340883846798328215716611347538890830509295871303153286606321392294779311908157126940519943624277690690428742611677004027526794457028696971762049355280153764791008606903945646053480259248920950998792601437240024314693752119842507583399080580831766154450501061571841454008079814134785731916714917416020980521997914080595016915559679878516241197464653102110009555047419118221394976189156039762457141518815755870644533142644642067037529058648510698535807837660272110307651712372919885680074410547828022288393742634350709686526963046656107432918595211635615042002978410777322430517269174735554238267803308070060357406305166580231046305083563905103468406167599014746927103718620514143375147571058565649806796883213930672046284140778192898357113341787928740026257144476720553996898245481769895376877201292446674361703654496739964536145322058699479841139790365854152082096095386447025543306194625954062133773630562437910231876663218547898953233820273763924480182438177500036719414423359764067193011642785649220992643984286687516853795217566184691669142931154654728907984908501693321405538861429676324026115670687688146821149911921980381719808481772163801683890500654770551054667342382859905948082633313536433585523091335745326381880455421933906115514417415724090556742508171080109222797861109464728823059119396899603540426557128765800303353134153352077177914644590872053049679580727228130926502383956065375098576198878742725786466962494590413154393995709317393882468713136193248532373582607385109167088994903717751419273471173033847130693617183694545919135634154501535448527275154971909108937888660073653282617033056155654046180606275804175701971095468900026086395772359005497725482580830000147100600010551334667621018572361822814029145964332797548721082828294480199783239730526237343862355589912921431004586245715113665875120837534011834473727134452982395983746135910851768542267305108471551213765265348882854570046351625012130766824158305143174427691875344460338777685613269697807092311200408060243982912202640265607486566872392049006631517179566733567128440410188949721950129742424816384599747978627513988121281552326755877007492253853710649760208009406658213166544622684681190113407994716641822977545216524956035347928278359734347528344971231035686258149393140408933464131043900896087830793428479267771810227071691907734901050551862221106372245561702972000071635729099680537445135805261466865352471359330663481927354488023494410769983890830745539537831099114704333217615082134957057079311571179641566369223652165845962981378)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309522645665377284733538816,2515715411848028972333639930372,2218609807291405805607284118022,2109671086638305654581802668552,2377066125382031045289468236300,696982703330274003277621201394617241899537,2535609513290608606741472973330,1225163415457379762706074152793477763961366,2466266734841771506305476989464,34536232493505190302234,297430878405763610013012507,3050428136091370625695795515932,2466237713242430244858865783325,2535592586705838537843216519710,2357267557714277038278685790753,2535609513438380695724521132579,3169281252668854067275066937892,2466273982050450724810612576808,308303240906033336071000617,114094805546,2535609513438380711117683921451,309522645683349892941976108,2535609513881156618677163889200,309521760131528172617110066,26043228021892487421968038046601785,2495908376090808459675139052092,304682365432396756484657725,301056916553430933890142783,302266581756288516842918464,304684728327017047777120833,307104350853677382243488323,307100217846256132972483143,3050406367162458202950262493769,309522645611314291016176202,25475914766626949163754738743677517,2505862680440595587326104212049,212693274428525581686989955555348353630,86177976927,301058836456188620449813091,24989077542822864908519858592584292,70456386216624323759461067773664432744,23041728506159402222755218484400750,766334008262746995513106654646703157139000262270784123,309521760131547963826410108,111946928765,86177124990,372358007887384040822149760,43204940494870398008804077117526119042,2535602259293131199580342620803,115170382480,94768239249,20771653682736427095553918586753685,37783526084388465644184,37783526090996810486425,2436495720376259463445487063706,461828554846790351815905948,37783526090985535410857,37783489961027002372778,3050356800613450062417428124331,3050356800613450082208637424300,24177890131257704209623073411109551,33060294708058748064433,37635916008439206875829,30992789678531565876414272769594038,116242420407,479948568225676996370371257,301058541254246842370396860,4288379048182891887777912722109,70452816175774495827795735522111001280,24989077512599129068293976579412673,479958604479581744309408451,70457359891139638563532955323616924358,110873776839,696975387951878086046353748768250269405896,3060266366442401038075685769929,631607277945756658586032111525664624612042,2535607095438771179502602064587,115168023244,4612246824929923793,309522350517465511801361106,2535602258555153304059267814112,1938453072505124126963317885607733932200675,84567102181,308312981777792938081489638,301058836672297609680687847,22716853402797709424417319644861161,22717170333583424789525594194350826,3783299521304960605267365434092,114097165037,115168154350,2436488466673677722497690833647,921967487176932622981893452475806155290098970120557308,3119681441632695635102310732542,25475914766626949163759140548285183,29856974740725743914825768682164993,3109858930269051490465220039427,309522350535497500080345860,22717170333583424735482398665904901,3783299521305122741453168022283,2436495720376259463445486867212,115169989389,84567298830,3119749143249625618192473395983,379621450313938518376616720,23041728506161468258095874416710417,77103986340849304360926141043612717844,3367345621852282965716307153685,20771693325832790189002439640716055,421299187697053298754773717444843545070005621399306497489665692467,25962752021863695313052498836362073,766340221518501880409790238815838904758191773853717355,305893211118361985212912544,28883270503974387380156560709915554,231612120100698217124097015593065295588266572779634179430338225103757414142957,301050571432061101766022126,285334240503053957113156591,25962752060549764298616001279071216,253892933046530587658666959617190630385,102821303282,696979375635865440794415236090395400508404,2050237874164552062214156588026,3783299521305122770042350048251,2080014525801965732134944946546010033034236,250273177998602546657006589,2466271570988042082564615312382,16552120120127886115034684236895231]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 97158558374333370450243616722926526782610549601593672664472567073508175271460297706806207511176898518887186563820285041045610160283193307058859810908245583121974752972533635939335346353873934256347191359518072909740981506107929780983508290978608760052986645900493941832599107288219889603626293673404694421498920731085268828929187728413217257547854255213394654810316898296992926577972852125043228487035753629766803418604709329905058125392742930361190871340785550623863392607759210910646422760225413245238100073163875626080835928954071882702658931989870771769115491349804061480629133055662014435221436300568395587312531833169451331236965822309140680804548633753696410082888091191936256564196444793646929549916896895150639305682250699182942240486575626285135383443745010305673588481180337581008149981794067268303574347102432965601598436658629369850499028697229000172730130847560892356445640863056203246884711582355146934274229175560219637086357347759464388283760588840555950616149902006172418620594489997173093284681394245952557981199048873801954661125390108563363453780167348855942344774771749924790291208397314833337725726956492987783156955083049223453752065760036338465717166716999977862452598500514710382832271047822439065643681964280657131503302997164311795016450832032776359173604488666521583518231179475159009582589650708826014769658549010552523901451531947402889330665753787853418345654759258441786185763169492848716469960454247802855974963308856926155235945055933817196205676825985608846090952705840914228559460638822552446896029815568050358671700425327673796841471070826419842945988288319539547624251361841921551720699343422390490983673321336485052169702425339365622711532181958101176679183398537923676468322738068437202788024858443205178459010433728579716212931665924419049851324772973742146925547917850795238811698367274736564374106081260755543270043719407168197341155166328601151666369431162459600372200171662097497737901432788239446857711679334161754317722238358606926006801303609705032901938397664314017393799125289868351084369998804484244791406673611813539518345605198373688247159655992330987357633861516306808019822526594427479309018211703591138703495641581650698321554391687285720684656914205923469851586695940507805129184562118625791667059783213756339487331472025824904199555925576567291864758452375927486736664233666497989327963577345035842107607320399328561324486472588793820066406841322462983912073322465946028058901437496174821819863404885754672393456738859649911579900503231406599775202063371822214641968629715700047931849194999805993897028982323962569380248083973847959474278887585467796204141744286974852144271741023838528167442324093069391642901752372723953780000661688909367418696956833524740730389016131270886163649212492732003854897152082316520040093570645633179933176116031756973427538682643171566238110023648348350007597273438549015723570898544490404130722964206407585813785526952692264582177972340050670761205791649680238773867881497941589022215032886643391246805474321079218896666827492539268699114036388950699088935580322157148107649444874885609122509994703243702345464652725376590517725538037155629554582587625977905619152707194356928773775097486514519419372343044292936874216081045997213486399678183130070235642647333296479025642976739151733634112689232712757064122892662)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109780340941191465814249509888,25962752021863695313034906650448897,111947453443,86177649668,3179160593728676871368181158917,113021064198,86177518599,3109852885197285618142229107720,4209121870120538982411681272841,3050424501787622185336264856586,33650104151658132509712,37783525989824021271569,2535602253535675161837867930683,114094019824,309522350517430315079472432,113020540215,86176994616,37783525989824021271865,110873253219,421299187697056293738520800633269234444307133024127152558380586369,3451282945614285158305962309535771415779485163011763710773412185937360,4209121870120538982411143484881,37783273852029718992339,25962128096456822802569696576837076,3793203032468739777818263033301,3451282952444139657309831091602010320919984277916379149631176817153499,6277847106710513537489487560769382225113619662486362822135,37635087293327184107001,83314826832836746195551464589345443590300987692541,28272909926676337164103400907736819549406333388866692949799875594184201727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1401932635136312989425334418979716225792364192343242738406408221307812852855751212985873470918863323459720760649349737116081828947646258324813672196072180642607702869994402381793244666249933171286248141102930124928752861341157920328132038545459603234199027870647365063814433221933841052509107524140370295727581812325581602256819254536251217520904799700894762010374769213224524528479527264922693380112053276690266209791641138262790005176308524412150388233147604850508120179051032958307585107153513913420743678436055178162212914521364639014992709763330870326881641047248875764309585543817705388748708953460756727918113078426012196822507849659710372597780242978533611212044701663008691127162068924509396053393089887379570140500025404370660662935430149032760017914983399061799406395498151926825798911775497070163030141993489747400033685219186232422331737362061486638433737193460260391069438589380496324337459742645099483607134697887216555654625933160755380054845534433880346028520794437673228938979626993517832289117394577899259948487513766490014610468704725899802189291508764566592273730943679494884967991800096430399949484859113016781008978192092748823885776021685074332600678674043360415999765188075030889546186539065329117515992441308428201850243247413323297837977791356922923051224440885336786952546277435264176559948837640041098269510269958062746082526182359589622629977609945891091857988877981362709256753026324499320963332080688326010615771404273905606020715829356379107718955858658205651517897650969651484169990416566698324650129154084638356792255873938494875631076885764670850912157525381466805008722061941132971995575044713532796979996070639656501339304677015223714111365151338682917452387751629596557575215732583231463231045304624470519357716641235875463263124345331422161632441990914884501977276073124320621164128118025015308682530384863220210803062370436332615657977205568671774342133958887121175007562715968828492853728602179169944691804229570329435973652232990390239010178977892899495632574213006072051757889176776619986324737496575551032136543694555865071303266952988866281789866581651077312649544643375938341796136666931124566847178127564167109116990713309556957891469012008911737183681856744259595005678162903676963899833849510753273880772618502249931500357664028399035154308743706117094318510366219863244767867398549470708851172343586107691689631718239350839897077459482042649415324427454049745959223464037542833124144001958464614588167194567940840437467239942141285760602401194452152170091081097152143959127966624806567986082170025721083115174162201605925435195727374108257697355427458806356468965664573385182445698133226090153555382254610999640980535967750181831809311333748929611221591520930286792978716846788200725697517613469143877052855672824108077633154998873359509533219066805918281435671929278445314821654028621229042907540414529011204918)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696982702843971547809695795325185538790943,109799773863,2080014525801965717620751525415156205393577,2535602258997712979467032630954,461828554846790343225611947,309522350535497504375314114,309521760077465184000841459,696967412583903376551116235834102146799368,24015403004543193405155310282774403,29856974723800044570495402229897092,2436488466673677744486849550218,372366714822651027402135504,372367305118461386107787217,51428123498175817106753026090770692260946575754332160801019887,250274652927480518548494323,2466199027616526871086307973109,28272909890472224016842443238913962132516758877606625020499206565692086271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10565587446024569004731814697720396379252404982640596342226339700616256697658580349458949553809322442851500252793956268272092534515450341257991329394128538090864152861665031481791196064330549363547332715484079060057280526163492682937145309269636839767614493697042314763154259871264702578122206440417596228938033015198124428152582773186055941581060123634565644620943758804049405891824867023806513799275327518518034173457054715828520241501838938795278422285813751434742765648487457511743893850259011495131647264754923644489842613429791785115219876878297699433966123634376211181549748810066910822904950219654030283495573756107991617105379067769063588286545565817843449626487844135371954215772725300488567582053233014308408859304794710298072802807776099773781343126568479423979727735514378094489648577507350798824546791838800866366120675847441809784199322343062355296028323740216142742828414378554380790825040565447461472144848794264926765444117171555994836501099745916500250263050572394367231352833828350751420825629729752668952491026795678098816597313856499507858688925443365093561451845139123605388573585047668670937203696044336236216174960428309574539543310134735912267280257408727949049399931572503333046999970194020649911435058065245886132425379333926903680777585333930480796039290615142131230833829412261467403046758365738785211147655427614082887134806913864666124535332003341903116913992662370958347798100101497988032962468302219925777320072512305219816821795956149800421808718645627168334643900645354264677527971828451749240721884565704089147470258390838890053071353612176026795382958851761535956453386039200973952985584822959683666284963700894952637490627332700869803550618275218900953650378753340395184451524029696794576716381594382862995973404913414849243557351671857763699093288733209588331197719796347384725016684169232050510637780376328695893790651310542322885403432418481840415789891619061654468307535751701768397250534452276695201283227682288352089474538493980984890863974835080394164825166133563049096417632824276564080544097493846552318658361815716545957437491110501490853760888784905481250101010810341825974659776832185102913913832484509089573623825670636112250225995471219665292642491714876947038847637607338142361781054219176232755706965811090760278869463368615793078417092056504284585664028907448831797059872843687718963261113958505287751040283119927664571622432748711599262394550874390442468392994793054504732189159761628955982663443982738509106308590283746353817671177296359816821948375061033825918703939845425688424484801034283794066056332656846592136906956388046401404027218960470227422367975002652525283954099257697678991190062390314050618693352738917537798421667088284531413267575137293757550121136576446139048366853341590801026747357127105600472487784892558128103422459520439899596167045672939311738643556074800)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [388074338762350189234427918,3080149569840360739476367480877,2535607095586795566837647448110,388084079850297972158830666,85080896313544063617944993504364599371,25962128096456822802567501311907916,309522350535497500080347213,6277847106710915174164187755082343791401918493434116479055,1897362869031305698698738247431857360470770282138257634626187844657961043762255954,305893801864919384413313108,28272963879485186959583510103932856914155348268586194723647478605380753495,34831632655246777522265,3050424501049698372594478258267,111949289564,2416744296976998214634350712925,3624823851101936661010415196254,189424401348636873194902144500269455460,301057360662648111433390181,489630011036498777707059304,3783299521305122770042350180462,361484464525216039005657201,70456386216624325530816945786311743602,32470161148251430590580,99063208053,379620269776376397172643959,304682955638110932312692858,3783299521304906568672933288059,85080896283817780883480220993607145596,116241963133,114096773246,2436495720376259463439580764287,23909826915584906827905,302267467254038449236809859,33649779844097590302853,35420667275173707651207,23909718829193849739401,34684040540910610684043,33059484033738884520077,288967363785980987213879439,32321614270791040506001,696970071039894946381681397786508253993106,2436488466673677744489534003347,37191554706249824999573,34240472037204135483543,102822353049,25962752021863695313034906650319002,37486702611429177890972,4248764971648702732980422973597,85080896402675740690495679971961870495,26043881718313825678707287722989729,3451282950234845045740258004949138479657843846637581533322578328721570,28272977359456511911390934162657670127999007225475879256985349494942898340,28272977359456511911402906784070684884704931811625491047482370894334957733,28272977359459726179858187596385347071647731056714899977110654112114841766,28272909944777289544147058910782824167574634224553764912642419219200120999,28272977359459525189991025447472809404816220102623105573391995957473613992,28272909944783316297500684400540369212723381464917426431258574428310509737,421299188677877386597106545252238092523177155333391108447184787627,3451292827079402449897932882714582406967572680504661035109845948078252,3451282950234771509901000859170113886323946239850284429140019930634413,28272909918452029111906120798190171601059255690696376299841297528409462958,3451282950837741117332104971376004144974449813641445788772789180602543,28272977359456511911402914822508107057290838621692926537605709026143672496,28272909951363928014548271522695544843622146200791119820751353669317728433,28272909918449216627007762236303317246657026144829991062505141405622376626,231611678362019803528721914136757378564550657912152280354487913103734325811379,231611678281139959911144413810573265493546044467538657636926935847201305172149,231612120100747587483463381317339838978766106305609204586841642690414390286522,28272909944782110603455175715734781214577505574347059513529452485149628603,28272909951363928235203682702966659733079486771854612263494693546433091772,28272909946427615160776381757889750405777434418267477100749722970923899071,3451282950234845108597982014133274381236154440929417243937432767731905,30108185147923100735682,32174472685761461819587,34535655966782998517956,33945143970446965807301,34535655962384952006854,29517817271173190392007,31583672463447323908296,29517529023204852635849,29517817253581004347594,25385530408289024743627,30107896891158669957324,309522645737445879256586445,36750039967126250625230,360275537912893099765471439,442483380261475680100227280,336094069753274360757033169,336094070185633119124134099,319167042423477278177630420,355439244338615427194230997,355439244482743809409620182,423142632894712303955417303,324003336069786156507732185,372364058473490014717515994,379621450313938522672109787,297422908529495076428683484,308303240906033340366493917,279289906697023172663089374,2971186666981249111185874327775,493256788495342665231177952,493257378863210619048630497,4090253029095270880087980480739,4209143638755366494641562392805,115168221414,4248740792394188442878695839976,113023031529,104430541034,105504938219,475112864947218479671548141,475123491568991181428037871,106578024688,484794307758040261008234738,109799250163,109798988020,109799708917,3451282951038338623717732826842786572629059284437527966242818543753463,3451282951038338623717732826842786572628980056275013701905224999803128,3451282951038338623717732826842786572628841406990613739314436297890041,3451282951038338623717732826842786573196976656860089021155540772755706,3451282951038338623717732826842786572628752203980276336906185153550587,3451282951038338623717732826842786572628920635153128003652029841840380,3451282951038338623717732826842786572628940442193756569736428227827965,3451282951038338623717732826842786573846013764176942474721852813908222,3451282951038338623717732826842786572628752203980276336906185153419519,3451282951038338623717732826842786572628861214031242305398834683877632,3451282951038338623717732826842786572628752220906123309276330699168001,28272909934906070005495667317496107614940386749814886562277128846468618499,28272909934908079021365911535129540261175499925557788366714163856558430468,28272909934906070201691015874159782406158758865855611172459145569093196037,28272977359458520461316683077698452020181697484947829203131237159018600710,28272909934906070005495667317496107602976361232089668425962515831319959815,28272909934907275552343782039991769280129329344251691561938813943441955080,28272909944782311568826342030766011828088858827420602322596355681373034761,3451287890565411781088487354819746704168826150869755679338091210774794,28272909934906070005495667317496107613611158754029970689373321785651403019,28272909934906070005495667317496107602977010269196985279416082143361374476,30255578934535570725133,34682797512225863112974,4863988760683452689,4863953572553267476,4863988756925356311,421299187329245390578409776827605452657148881569583768268216113434,39845561740338169026844,37783417951811477477662,231611788816929527573030459574380448975791109960913688454390939132392398297378,423138205676125801732086051,2505892906980683546669371758884,295012731564541987458783525,35420883269812655397160,522736861222880464553241431856947595974953,231611678186770274352389424916653057567699887072185804745438758779316910070058,28272909865788852138953383049572531731609779521237232590702825323218508078,24795342688717003561267,295012731618624756815862071,285340734711818994744170808,28272909898699746803448473449956574893331074468929157811250969458731030842,2416735833167861145145346496827,2525695107773648276458404780348,4248879824176412696227517307197,34240472021809630517567,308312981777792936201656640,34240327906621554661698,15543196612244861463754831709758111653090973221575369615771876390033434632809070729539,270825064199759061132024133,256314706512447436019898694,167502525477800362327216208234809530697,1897362867705914247706096599533642580315767586653253285485865681056461443568671051,32174472685761461918028,99064256845,27156778182317086841167,2060145022143431263619228375376,35569592490168375712082,94230649171,28272909865788852138953382318821713066158320419394816232561315494715365721,32764300128355721910619,1043089252487487575765522242512744135228627686696796466014409682223884154912222735150751848797,2436525944407211570107343935838,2416739461273719729718365952351,2436488466673677744489534298464,3451282950235041279999834260921900955580215830116710939566471660869986,411048357058066173695498596,290175256011325970941253990,77103986340849304360926145442464536935,1257869190129599562512445380969,167496845283880543170105514426300275050,10304612958346393861710747389565293,84415389364680805606876328701983332719,30845766654107052022128,28883300214535773545715035251448177,443691420259010822885677426,24015403004543045831202720606361971,28272909918452029111915100264249932668588699130308585142714063577953507700,277153449228916991009379161167478528374,24989077562165678022353925388540279,279289906678997778231400825,28272909918452029185465906759752836802259912993911217113540775393222367610,37191933081186291554684,5174273840196140618334971227265175119138003326,82955901311,3060299007143878265346250643840,61149356139072222536005628373580257665,277153449228916991009307096971806906757,36306615475246240864647,82955770248,339717010757789053105084809,33649960036439988279694,27585225980556892053241344731945359,37783490024808610929041,285334240448990937893738899,4090308651047897095818109196692,309522350535433726526888341,9898816217095866442381053704083864,3060328028448395935792596392346,1897366487865283808268888737787656317227375356886380372600462562761850503780276635,3109852882245806566348700850588,1897366487865310783025900790179221974296725484019629843253030405974981104343357855,3109858921414632362678089488800,2337514919485481402737951381921,304674986644565520563870114,304674691496660344432662947,3050424501049698372588841572773,22717170333585195676965467746671014,357857391305911442713319848,2753286254460964184187057281449,207960035433521264924563882,309522645611320897482627500,28272950399513259847386163625350228806791434171256904419094678429703772590,28272909933262775233184603925512225964272459797104329074184192667717376432,4107742508908419505,2436553755900015493231129434546,231611678132842153294090968841331497408282568592093525186205658725572607383987,1822468997229237788991648176564,15543241090886109665809066009737353242388176011484775465027162777612116131130408606136,2297837972314715717163786213817,2228552016921805903403476982203,28272909901992362954220846547728379623031924218247397880407248458683947452,231612009672806042049226198036272273071910970459970139831965452445106809248189,2535609513438380746312258525630,37045314008291889781184,2436495720228595432264582240705,2297896001934901052658784934338,295012731672674566862412227,2535592584787124932802786138564,32911838036754411624901,15543196621293989845016067465996264606889120620370803087173547852619429106485008701896,297428516934256610371115465,3050356800613450062417428781514,309522645467177112707242443,309522645467177110828194252,631633201055779883844005971854961755232718,37487080986365644446160,2931643918988356115240302418385,1897362865938824500621375400611784488159837178249417825348313520368424284685507026,36455018197933184129492,15543196614057205352757717423044416708232411911464201306233336672835214103445276367318,3451282950234428206953142483179665007724896752728712127898081897126359,421299188677877386597106545252238092523177155333391108447184787929,34831632655242214119899,25962752096817538851017280992877021,35126023839124121131488,230931840426270136929819106,28189921929233952086500,297428959638095568348846567,2357267556533577324573147830760,29518339723916216670697,24989077512599129068293971209984490,2535592586705766480249178593771,914746799889189085788320324952080806713836,295010370201167567220513261,696979375635865440794415236090394057906671,309522645467170511610943984,25962752060549764262578405214034418,28272909928325056431271524222320213314198907757509927161413055895435123187,2535609511666376301565629471223,13955308070362652726132898336479736,309522645683378491520424441,2228552017806835285577062619642,3060342529211758617482721499644,379625582438669625524034045,25962752021863400093072132722432510,290166991149301650295331327]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 41729198256148107440822329844266423193917794692331593728384528911044479592872049852131750845623574703951617512761620532800727105491580546581791494790181212066257874728464178121736219925240490690990808823471260979040330285854319260168945119010099593169900550044376575935219899831192214756720279815829029720827368588272527886486379230537456484783951570491664335710166028294795672351460738299320593461827178098218409499627651399072478300807095686332414891429662888516190527279960902579916308422814972354046310570570707586645105271115984054254737573187499447036085061976392704454716749061673285230015866479808094747054557257740220459533256560579086667235933253295740358846530067990178689822381617489398154528749512126377201249116275982722234477826696052397865151440056376107018625104240146597364546065047207845031825842407837387443138812745345076867238746278067443117332013386395663354114628440058409727913049870294807372499027254703859441775679124509254489498618564516562116383403857105261703295722572070098765226799307837262763219580769288974178313402791668933420426727496317160395975829411936740424195019389266532966610070181234969014968776882756613518255086664131755957485353171308839440395108464926400537186672832034149645414789934914634081482309355114131586239758441595199966033915427728909140656983802221043560967537960185725877270381492938234954520898273491333652152472219434447563526372759519118193707713232150853800306602743703201247102120344190952531266124720064015774062855309550817203247513291816305350964769898084655736065600928065718918139649606835157330569862045349939978248065664550099989301913443524119431873793048001169177152752518553629987925634692833500821975380956713607419702484129530369618334870302438213747963642617497704435872860115941594552024124975577468342628958718725913150099971223830213800462707307815571062259057381309592172121337972808688354271625309228095481175927175497627601597426761151342321732396039043693069161711325341457707809438915362549853855092466520644150391015658178767330199346265158988321921822745365122878800310183915521870796132017509414782089312887861852570868001695578265703441900017370592962990463999687093384584601521749682669949007919455663373381555572550136995347671327313928558540771089628729212179158695555171039146350329954238017863956753441643164424350013971409743297075840836833225889213886709631944737956850989021895468881370410792991569477520542560960031349321227170370711208014370341484497574032982879281028089268388800746811999181173719947942610096147633873124404108198939589160036069521859965456467238761343006941500721980076912397835974575530363562440025268112184570663675946712714401034920013487412487905088339884912927409320524210037531532906727633747174723117516269138945962043285917276097099799721083411767527896015776745505968466580067327724754490095747913046704662880436088521856101290639599327457060329747622291222283214054300096260659045314035823257445177327343794928301153505280518548276058932215474262460609974735564539017305788279858956209035801863880937517856647360364036957373897932943469059640740825801158712270938738016052969758765101972102806284793726264258225461504358450605584590785677580099972319673391360520864868529645101828860300112333542938022653022051944086176955404278595192802409169104561061191857998125981610684064476264705803887892945841488164682225205248119385245151732943941499498762307003473368456951369300896312692877715392926079492528592090517494316079763652107501710118987663607065586923535540470988031031775208357814554123499334336262358867153930610932104898586461768977171413495118482259493651050903489338637449848878922072765573868555249088126981944633760646559837848710658172606048689198456615184548464197053520631350003003002739987472171939352239905519772349874945088454534142841401225357234586104358491579114942625375987563265911042875851284213395278948631849153351878562596716566380743959292871323885918517589200353789979121787685120765993928735368698350363739621366873132107005)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [35420775183421598571008,35420847241015636498946,35420883505112438839812,290167581445112009000786437,290167582453918325531744774,15543196614057205352757717423559347183315648309217112715593062999008161106951324736009,33101942368427631102561061720889872,58492928428080466500660679877782149650,259947093583189105867266580,2476177510334664067738701994517,24015403004543931401038843736168982,362693684952231313743911448,309518217906306064357267994,461828554846816746537982492,30992789678531565876414268742539805,2357324384901914691888170342943,3050424501049752422387882269216,3060335275214119078536250989089,19311171596153290128352630305921572,301058541308287839143500331,301050571432054504695732782,28272977359456511911411894288567868124820282061305135380478475075687717423,231611678348552996039263281249478036250132815062331500917676194138736275921462,34093618750726335109688,25385746407323602491962,2436487257009826217531498338876,28272909951365735231333855137584285361811941996834006251199116412957137471,461828407020607583086942784,24988522910625383073479552463051329,2525667303217666907345894906443,301057360770741099560049228,28272909951362521355245337157033201446267485033146158839131384086124206673,696975390548056228293004827296912768932437,4050661917871631396599383661143,3050424501049698372587767831128,1065681701128784267321395332142932783121537472054205027,388084079850297963568536164,24989077562165678022353925388409445,309521760167550372834744935,3423140386208717417,73112570400034631188710815706995169906,3451282952444777241305710663804901171525350035951400381859401766443636,261155133526676654541412983,28272909933260364286667811703008320753756811417717457887791028098525207160,31288920883831541242490,28272977359459726179858173711941375575450881598653865081990499457622252155,24340010752750362402902629859859069,23203690676168195185877944975694463,493260478438632557954407042,2535609513438380730910772796035,2535592586410672580881959852676,231611678348552993628096085099370889021578522226873458584756839533681482570375,67798741600669224645452894423341996681,309520579431856254428027531,2227012519653604516969650643044061765900940,231612120100742652376573296330143935385612859430736160764811483488201118489229,28272909933260364801598286786244691287400395618795598831793692523526789774,309521760167585557207358095,28272909944783316297509663866600130280252824904529635274131340477854554771,2357317124706043034587751717524,295009779797257610433043094,85080895838114635599865756829499792024,33059303711606328695450,301058836456188616423283355,295010812923025336249752220,37634781048553328581282,631635859755516942799583184777927449516709,696941492232277942986023552320022304397991,36749337333015270103720,2466267935355065087440246282922,32617194543530491058860,309522350535497504375315117,28272977359456511911390934162657670127998844956295529729338915717739616942,305895129976429699126925999,28272909865788852138953378664800005352000949036045209645071024734455372465,2060145022143431281212756728498,2535609513438380704522493205171,2387032521352044518912463149748,2535609513438380717724418382517,2535602259293131206177143954102,309521760131583148199025336,85075865751010491825319086883372407489,231611678348552993628684641211295005817416157050936867177071499351477655083714,3050406367162404153156858976963,3050483742104280368357863660229,1897362869031346128745509854893596310012786881159553653687708465482177748231166663,1043086268305198444811449946066748144950577228912277857239684251546683766974603148872496618190,3050387024349290319090063022799,3050387024349290319090063153874,462827223952971180708198306239507592026836,2535602259293131225964594633429,262368634679266714182949590,43204940494870398008804077116720978648,309521760131563356989201114,36306507388855183973084,301058097577487400984386270,23041778062448813709110373809429217,309521760131563365848554213,2436557382677474330519436204774,2436557382677474330521583983335,25962128096456822802563099775245033,28558890586300848794977315641629418,231611678281144897027540743669090354837997504295163714067103006481583212239595,2535592584787124941598610725613,1897362867705860311357716725036005783144733095197457184641350205435205989985852143,28272909954657346947742864343202874249064019406276536576131583247876266738,28272909951355892637727067165227700151610469706857660520415511020336749303,3451282953046373613003792333890112203686301220319735090307479876049656,302264220284781517201021689,10225109599637741990550980380364518357369782053277582629640,29856974723799453842295492119534345,28272909926680355343011358694895313071981982738814690716391686976528358156,28272990839433862071625866470713042855628091832658011794749766148752841485,25962128096456822802563102191655695,231612230582628779338858296607421109069191181697226348247888008140607810607892,25962742176372263129407868882033430,231611678321561778959612998339548549375605545220769466586374638428335092177696,5665004573425161177170812983153790784528587558,188755243625473333767035448267299756839,3451282953047182782622721820921450649899715157823933890883364129250092,2228552017807249618943145876269,2080010538117978362873132813987379904912179,31288416254140858669876,212694653870081251430629978591428778805,37488107906035924114232,25680714304861597834042,4090308651047897043032960768827,3451282950837373252551417795612181703853838124939587876346519666727741,28272909900349067936710496617202280631040545446110848922874093736926550849,231611678213728570291796527635550545919054071699892961586282506995432227248965,309522350373304133230172998,615300976753017211059428764651775691266888,28272977359459525190000004913532570472345663542235314416264762007017659209,4486124022847380299,2228552016921805903403476589389,256318840042486368486103886,85080490189924980418096507144166087503,1897368297227308307168275030609070431562161966790603751290571702920883495603444561,1897362869031305669076642814432453653884698252366693294992701328455730066308897621,170161387176995477069626962895728024409,127330231009116555211759376140461638476381146697489348225996178175138311854679953018624861,282916093842033505268505438,15543196608628677661861222232204087470073453663754368297867874397568565248190590131040,36158464879360094444386,295010370201167567222086499,204715229611569796703821343606667942757,33797732162838648167280,357850307612056555664677746,37783490022612004641653,67797524626382444011397843746247809911,28272963879486593422706060958857772316605391696844384547244710775684504441,25962752021863400147132925269547898,127329866736474420084544705827218069514795732572405059308512346316919432970589673286966141,297422908529501671079779198,25962128094038823589387852846209921,27585225986602111447124855753579396,478752777568851908727479174,149555675508627120747522684244203805579,297422760865450700576889740,33832128924828120125821589575048077,277153205770623905612335743204943076239,3169263123504034417097611058065,24988770503469386293974805406063507,3060313513663706087304756206485,127329866736474418869837348792078842926278699964144034894673562073937656869382830724914072,13630789516704225927292148277975962,3644650234838800546445638769564,40641149253296855611444515388341057109246990179180520415847362124650257319,28189921856644709292968,3050424500459348492647939054506,2931567749578026543114636860332,15416473566350498960768513977293743,27585225980556892053241351174396848,37192960029470452226994,35422018535405181606836,30698553024673011178423,3050406367162404153155515980728,37635663597914204380090,462827223952971180708198270184322293865403,61149356139072222536005628373580422076,33945143977044304174013,3060255481682175350000681491390,11419293806716704555684149613175411348932271043,28272909933262976174065773140221771727172493841258982952672930327084047300,3549205980934085573,3927605124642085830,3451282950837765646240224885358805407970492190642569373082179943177160,51652612997558112590793,3451282952444875332992947493706592813039095535846170293941416242355146,37783417916627104865227,28272963879485789757524502232886227465690801412451253205184212703946644428,35569556421802632584141,28272909865788852138953378664799956348017042431444181236868036909132061646,231611678348548058923185821211670713025919490198458243648216871723373631019983,442483380261466868974722000,276876482798848542256012241,297430878387744801109089234,372357417537512892522470355,2535609513881102575493447621588,309522645521233511772429269,3451282950636481477090390156953156531225463904503898922666045878475734,279289021235282238562311127,3451282952444286776881754216937863885109271832341377290671687818189788,301055737187024657055357917,2951402603913293970901254085598,3525789856442185959491767671775,4209143639198070324804252408800,3525793483957514632296224037857,28272909946424803068295657245918672188491332908525246067852525889242700770,28272909933259761684901214581654987073451959303790589861826916229403548643,2505894113692605527712733600745,231611678213728577121920751842019181635056630788286541399210536372956035980266,1267792054142494204109090364397,10304553583165017636569135665093614,8600633083084024112648552952437743,23122858178429835316226752189701104,10304612958345950833597208045689841,33832128924828120053757393903426546,23041778062452503310179474363816947,1897362868479125541162063217373589741833730648181667605242647418366368394555333620,20608176124192823071773857920719861,1897362867484950482035797442199143965514281697324888374679902849590800032369384438,1897362867926904948640695880874905302095490031796545960172889835345291859129703415,9087618921352024811390322480585720,1897362869031238288958641096168789582238140452247094774585222481099469290350746617,70456386216586847059251190246918003706,67131287827721168169719828957738572795,61151628056164430698994070552520236030,1747775317402065271117677877687680408787967]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 330863951647024971602235063023659119938975611602701255169147191959519511630248728621739250589170269952848210318123530771225899138250361133226541133756127500220652039058449979553358086399768325175485421333824222792173699944704763737901361637233474983745084288469840051287534196152962756522220468732954918991938236253966652436254430656184896187716767541209890660691843635102873017483702885433750713827340089097023546020760262136539246471263645832237802575228032485382332021887159175078138164479118963302644385482991260476952313783185348336607261612980999381968245883300357643856647527241152093670237645022259232786975498133419515351426414996557438883288058344602210885753092484507553683664670299549786633559921498901762635316241695540722629991380922699339564724432526273178228435083359432003192472486202919966636675855154417596983137024779002182695588450873511058939278616840781945259890297564275569103509026414484885476856966431897737924443288380396695749909954924333213542750090408464750247476762616307068221123031122957797777639780607977311299607922201669943934631661645590063137597365962849569053165973128604636836684697161749924818906196256023424257669451633598829541169063730767143169351595883224747694701162099438747100747898489763061357677590618085405153811970362849963740962484086646940304641261524635384773108825859620334623771743467583047060454859690330848274986934505291477384735138816912561019386376987744921541950045349358731397795732298767386119704972943796625948393119452247523201559045541230409153520617969364264369509458032634157058695767468923584669008761835533765929459042433282137080800704733510389478413810420036145826005497470605254459698047829022825416436996307853480358854386278254458818431160648505032751393672482018819099588990700744696457637989409305250049872490732841805848760205859200431078181024828663262951727716988192537534202263395841766585334264068450566565869996609597888062740438678260272766248319618235029769093733621339669806889518813527727272885010233550592305308114705114696062191360786902480075359809305961015219088285261885594111139374834292066009539609487072543886210297534377629104111884548629777291559111698793715942837598379193177789781639742571991737893067941366128431242346481232751551465534756270725616207160374320402138299850156817091995825659358677844298650287444956509747029142707508506803489648741713765899962261785083827005930111643075019469527751209841516388040060853919135590777058771120024292468668916282103237070223013407688478068691160757966770715074376102653050721217707415682796410096535314109158588283296153008714126594438076433856218329493133874420478839384902752330034415921120957015245436128871855335031052355888506451013547586474452397631814494007801726911212226014722747022690747185139866758061114534463943207329345886790035613991246408086953602806725590397436081616058317328936109141810445462989051162010195299027639214234638545787922684288817798769291731374448531221033116716194433482932823273205039639983592629824751134341540298613963089153347076535246374757203492049094890648651387955754852892233584772376789544742099922269199663654495717871310516701297946665097979412973041456399841941343776147449100386804655685037622428362397792569880147248139183416723970781304340141217477362869626935421776337429264806151709237099432225258645829536813934424784858611663152572263472315374373065998639922664235510896192070099470450869209064805827576695483688063670894412306861509778161238128123421681870845078565402597680953254594807990711770902764920054699839827171061454072164932781343212748251627279131422284463876403714086686653952019829669283993715420515075669499339004811644319024608200332737819046729897580228864194776312827819669008251987921297316705566917146445704645585388817004077379737733972238065054159586625026498112599706478470649087048)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [500954137036049498684588010755249750547456,127329866736467182085318148597325088892124098304938067177706834633257596029132658808101889,128617809089700860333219428829049656055407378111495,1248182324174529051580930222212465619796093981994130440,60664682252001687756168255950697324383790985523155014730849298,4961077789709088819756410569849516814822457746616255908024007530781715,20608740580117087444354386637888533,37045548195469024042007,5709453598047630196519314090189965456724237336,2416744297419774144188359547929,15543196621294652668816120699481475045911537154471024806756505185189622931463622007837,127329866721645794331442128576486935092547459990135546248459337319793043627143074948226081,85077488393296385530404268844738583587,2436534410725430145565474987044,1677068371670753600593998911891938563759147,50514233880658499576133231711875111980,1733325222781022738313189268526,2228535090779325331316591238192,15543233679286778834496573100399015788839069974018062395457908012042214561677438786610,2535602256193681858647042825267,309522350283243140362935348,2535602256193645803446979042357,2535607095586705494857716997174,231611678065387979552112613076574927776920750954825215479736584098708001299532,85075865770822369042751486915555171505,1897362866711658328490906526323301808883769012134117319330479386817043938025413995,2535609513881102575485661977964,1881890118967272017599482240382,76006560420846149990892802952962258230037730565508,1897362866711658328490906526323301808928370502531178565613550823362340661037374963,21156302937088494745496064622614145800145132353869460304211081240963508898082413959180157278410318437365044537768801148345855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2865818262794551043159336141974760621845440722679730577730383213433983046498134594386197625010676183016921520246114247196877811916042717153138989932764582197229882451844998317444823808396791720423842724330666308010332211310630463787770415712677844522808182153249366203292515401257730725749269972881398589921482436338416971037784601486953085681240645147653517508287737347397071718355761858951383499030214010399714055419191713923934712973058729889363185099863764329599101553632977618779303954173199554725287443499499397202627632229990200020003605210083427272714968900764923426992837302502140064605203094502366948984582286198472692745221249795988505722687108204594159462263730740386476651007439143777301202102643133267304313506182185993498142123646749213972221297788283115670551854163578448953038483722824287749585970033076483746415400814283999351606392212286468562395668416161576638945451793133666976577292918969114330701754050869519703635307916018033740391849129643672562634053238080416896615591920840841179565628300657560301479890140509863739721022589925361944811921249470977688050167752770075428063723868454130912992103748434424825690975626249477582496576476536136180521475980799382021190181961459906161301650987856931532360596966633864204732915517689844796824434188747959855749543858377091467591630200580034894820701726986515541004788918310072302954895199682878720271673635422864630387251839465619094992351113859629418096601090323552836161028943699095643379025485965740844151950088307128954079767795611915512945786651465199923851797098107677624069563302545441360563228822167588301338009680229359225120739211293887599223044646169602878724514107089230642309996839636982032043781636182573003697053967693757310729620853984157493864323090628281063010680649215205141576192321832531529334815479313389769196181218657051134303952790619169766500898751990965576705079020495580387858224712823401558071523122386787989354280735207471454247332410814261170805866868618586598404548809886615850289887583106518656278001315137036382104590891463217761756124593712276370243371787854544266812488799264596615685156319692214378007512289318837398981865594231861501756286458404554058641463714337851799094252858764175705944159718991037062386071130992735467538595503398508873954169646965929594938411806842838528925501154606741926117983457443583207934568564248347496169665574153417967224685136126909950899637283688367515685965774357323770389159129992037113487644213583457420685348193319361891915404218327456701645704798167318823450264259464449210531816122105907879688810372343739830757178489109568063856966082435807774120446179311940285969204258049257245042411640132049167042839323879991857499797583333260046353432012746318676707025713616912431082888672430226401454205277667598607745510075958626318539001039323252085946810002666895976247510054844973461121434224717455831578131872399275077047371916934887902365503027273274782702911861139207060071217995223175947770)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [229719520423813146037165589,84415146312492507355898273542662561308,691534862065506381993547226121776928300574,1743228743095197694121862143520,307104351141907758395203106,304674691496660344432860708,2080014525801965732132583763304575209905701,461847149182795861154799144,631639182581701491216328069953291956657706,1897362865496950968164356401541451002821989672953803106626267590779564515144932907,696982698705854903083654755735878830333484,204719610612044185464650930611455335981,3070244840157428127491186433582,35420847467519326854704,2535592584787124932802786139697,1897362868478950276821939381380963648805058148610874105123941873481291493222030900,13738636664841775665732691451995916993192435254,272038565226472660842094136,3451289536472071370380525263119931988381377649811346794364521077972538,28272909920091306048624151998551009981939234104631897756868159073342463547,10385851542738602978499239236574806,28272963879486592319219474682389305313860041796036530660511977936920682071,309521759915322405422931544,28272963882779208666157262955478482848820489096169796759479244037703605850,1263261083739698764995389952987931854806620,305894244640800547561447006,25962752021863695295038106232692319,379621450422038109479050851,35420883443539787685479,1822460533715320677875035840105,231611678213736803037524114326701138721677966422701243077421950829087582756459,1851340786573205404646491160354512563904109,374785747035486605189783151,461828554846755158048349809,3451291181574648945315955477085363344220188052260230156849417104039540,2535607095586795531661597351541,3451282950837446812337379358277381575283313914709871483734710480182902,2525695107773648283055474548343,231612120100742651572908114771417963840771249436650114339317114638590920269433,960849276335010646989219394831348487276977704111644289,37340209683300512243331,1842265156787323341012868406916,2535609513438380704520614157957,3783298310312817347042902777479,15543241089980048243622970720271196103073870446456245546368001367874312540398059167368,23041778062448813961316353404706441,309522645611292308568743562,25070019022813981003711078533308043,4169484819863274087598871453324,309522350535486500937539214,379621450331966117467987599,2436525943521749829174854393488,2535592586705766480247299546770,18199259295180862886298241711057086235334221461,309522645737445878182715031,28272909951363526451652760647689325321266829906884261312626227608095202973,231611678213731868733637160851224844901657530117232482816767926201230046437022,160191284663678515975019082395018632864,37272306354354142867972021413906551431710042627746,631635859755516942799583328910709858901667,25962752096817538851017276697386660,2386996251363792715008245800613,309522645737434879845342886,3050424501787622185336264335016,32322569069099636367017,25680894486230087540398,22433835080338885353136,2258205755103839591112614518450,35420775183421597589172,307100808070002313457344182,22433835009961551175352,37486918810581583503035,275666375576688145007287999,275668146464145609403309761,23319422911065019686595,35420883496316345818821,33832128924828120053757395245604550,307100806844889060970700487,5709682301693920647495525263167330859948318408,92815524025086943419310223926078316277463020871372,20203696714369596246749858442813135,308312981777786339131891408,170161873954815084375052454067580018387,291385954105731089848114902,309522645665377289028509399,2535609513290770771524779253464,2971186667866800910915966475995,20771653681523959663336487344152286,28272909954657346947742864343247551971351496472652466145320495332086161121,15543196614052787668866128528814925651434659020979970864111578387140764035280456818404,309521760077484977357627109,2535609513438380717723344641766,2535609513881156653874959261418,28272909951363928235272526737682345784871335308496686476213617511476666092,5709682301697571530745411503067556399972753134,696982702843971547809843369277776825294577,28272909933255342507193800335523154500016157543732374354440642826427342593,15543196623102357856261599538155585077874473346218292439690725029962803746985854541572,28272909915159010687112415744165888764579785281606102264324758205272858377,297422760703314519340654347,28272909951360110948178948671619888503128973289242375534640709896871255823,2466199027616472814692344635167,25512912494913927598254837966653469760196848650314725309226814,3114369201039297802521342525226253632836529376259121291071,3179132788434969867679571943232,696962761908540610617079634732965478309697,231612120100742652979175125784989297897983216165598073156069552154533520383813,37549733305516216919355087254947757763032488670834185838087652401700085586,231611678348533247774790416634322005532406914362829080149880476469486567726932,231612341010570323166157435629498444182587907186626018252674238986859513290584,3451282952243787320279188245815670804386338007186283592296740401618806,3496097430124663032834954895223,2297839181240535336186712072056,3793203037191682791815397777273,421299188211974795469459446143333498126328089628117780163669696380,1355845140529606680952472286009100484779903,304684285785520993186750336,279289021235262444668559234,2535609513438434796092506742660,3050356800613450073411470663558,5709622378101785280895357130144215877060173706,25151445730569651220407800007073675,309522350085040771729629069,213351478877943934578174558548930469780,2535607095586705494845100040087,231612340970130409392316403428126785811639990008768379584050782155830274727838,279811905220486822755186775288039219105,61151384419650298246720488980674387876,94229995429,3451282952242904590874297196140909226970319913824470840446541157998585,1897362863067509294147410773180742529152519772161076438833100564198410071913177085,28272963879476749725612686344211225068289134864415000864349388779314061311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 247364272971061346393552599201481317229794084313500202551521561821021687741744833167579264393539224950795073376310099318118386280756670495276378369873158231104906540771981637500258096189997441490556599163723080852894287006953987451232203665179252264998341626917053966995829907360143295335428562320411324307582058503074662846629890968427183184817349226264291330953884616815753442382867733992939693469436081563227524195912840021498088878414549832097771008600345327437301003005443030993656136263775756332223415665881132180133678534199511421584647555599428898753067556160470256971936331036330295017349244901782419720459884774976566943151992288639788937136312819342903597060030696765591778647366370250376118511321736039746567849273991659690488607726293978776469817108039492712401747314534338274072335427130945657868684904139526161291013490102992313784272444626945022061484516652539416701496440940815525313873185249752192576556025708965029818541916821076034853576204874019121681356294796741850561700770508516407670524519365220386254036400316425032549663171470717590682940810516702943637282517201443512577566287911107285732214797620124276023668055777371864440427761020301602473960561752122435624548527970095154265880517596659840338916182193629137255020002047982135357355349598306565617065369577171130625252084910378818950989833956288331168997878176380806727966164337994585015678315466226848489923402327580119509672385563746704136598672551011469501648483272374841681950493789685606352388466220234164073555978767414802810312663728133002767556614416789192405110612426093013864185095001056169213367991395489091707620906620141068530600299448649937214605110875083724294271346193554990670635583881800479074924388664049357126771877545047816055892637176858215246808101786473171097628742074321526414243209971268661933058347909269853460635871048957784466807892785202027170690456501335057372906194173363618703235295146341565114026558473758757664960412840133802655171381165599476042652655614069841719431181773639317958581700597846674277235241245291929996389285155243495698599994334103936223585189191200434664517074997220540791394147536098704924491298337196189605038224283314236889603548844238543434393914785010807793915899390127767875303740996942680118413010979190388357770089998326985298289553389977725386567174005945650738803260660267205813754187412951101812653703375859651233254259733281446626006600926356666793920343845781870289443760472561722596355345579515339867730343197991255157601497689111218271402979747741081265716775290631685693343096958684614939575196063107617937726044211114891072915021897129129941312567220827665784818194362622794141538067693056132935565090858082002954036071817379392077213993670171742534891655730066339304330183345340491246837858675000703376441458941288319868497393134664430132255374363008139860148909617389699100887879816671894441779412531842185325550761573512185230414511797998289823699981875687033149082619271506438452313005392674061379262195647354374779555441446795547761830949829128687405670621984733090419028254425267546423515076582525337654229579509860748088462036864297538760398547184006957784777559285209302427102460834000535376483259236950224182810971109022273023497734551032054994871737411964397811252130194777334476435655405291172674654838705044380192823953458537273832662167523766292153687259215772612839417)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [380830377106427428381630469,290176585546187106449334278,309521760077504764539871244,127329866699403761542145589904584324691382878789402768132668335628918312086942204520472589,309521760167611957567561777,1897362869031346143555654281720666740247874552229016253955607805428009280188882995,309522645521213707139391540,309522350535468914121023542,85080895838114635599865763428180500536,2971342618559463272348664602689,309522350535444721643167810,309522350535468915193946187,6277847101230105617320681792552464006386014669289596231870,309518217960358058122059967,2535602259293131190792571592896,2535609513881156653861535981761,15543241090886109665787666214027445415562905793982718946899281674339859860851809755331,1897362869031197824348639161806547497632680475693868730888523165065757407774154948,7133802972878184645,24015492190628864643013307981308103,231612120100754173318808051374962870817642003334682223269472036392994719310025,231611678348552993628905254718300331380657143655456407028247503116456898240716,2525699946428766116524559081678,3367314186239072009213235208399,4583651697994761676614228658404949148792318224117412362769629605732565,3486306342124979222029353885913,231611678348548057316198725122751316025733224016326420027366537380999231086810,309521759915375181712629980,275661653210383425508516061,3070244840157428127488770416862,3050406367162404153156858847455,855683115125493138998285067226197809598839353922764953662358000766519324291274674696644824104763455119593,301050571432061099081244906,24795018356958080573676,301049538324314381729177837,23041728512206245416510369722671343,766340952447808178541761700172303636600997110866682107,29856974723800339592247008747102461,696965421338087841423958048743962008527103,2505873560773170629253314912512,4697656368816818272226467323966174492680190625205531521492056491389484651605575236029469934104478364606570758,308311358410130479964430599,3050406367162458202950262366473,25962128096456822802569696576971018,231612230528669384855149396257186773851707428588435520646775318754134416335117,1393966071762413243682193445886827522007311,1897366487865364702918431548939753575635647465636396836498562647560449289060524304,127330231038771091405417643861058040748014769687986647653243116742418349535039246247567638,2535609513881102575481635447063,170161711735153545493331768184230846745,691528879971449522330355999681588249731355,8544962683097330852626503974834072811894871892778096450270877528579404607183797593950070564397361,3644650234838854613822638235955,8631829093841191302476689260191927645102911893593710272824,9191293624859300881901064310158159818572906834695046536134578746313360943836361733684567260033054793807202395763682344391706633519063309390717264199,3644650234838854561046080102729,15543196574248815254807603150366264073658932802377641768817283166080066236926885241162,309522645737417289002295627,15543196621294652628349868407429832487396651410322473554694548279191368576096223011150,134471443490243762224105332146567265596027457282384,28272963879485588792111431742909445217004967853826272032963159642875011412,85080895838117053451504992681966084440,4659313303521505520550519718565833496407145732264487068005,221259843753730733472227686,9024387428850178427128082408408835087739501991895963279727,3109815400085126236027799544176,3109815400085126236027799642481,24832019504034823285075838650150652332978637393201759356449339004038217050507563966840,3060342533934737669077263720869,10972968550603923992478006673278454491239424429,8544962683097330852626503974834072811894798285094706522933618335096466041667394853233100807741887,3050387024349236269293706846657,2040893407793371727794957226837932077719179923422862660354480388756477917789820774334161021598810555236466405783377047193429974655476,231612230582628780745100745794374043877397513068118582737471453534191174459903]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3182240637186151797698400602527708962605531631242430091291634920649471940277683632245229446395515883200657221379595223763995146280414596989229677869736333173090126561091573745559096155014360652961694892781468272547766326269153390391853573705665884486143188374754655941658256942000068361129180519439498004883201417718056424956753701236335275563074695176069462844049348681764357440976816481453956018117599082544132301637852077277229856193573539512856761565641125356538476383021216165573486215395580203870863663313537374066885483980745270572898699463089287961010460619335723277090204718366544068099417185399762671611610307525821321975933073239647354304009030456666131329895640209605442690396649461438695681371967024995974815150942911917100836087716283064747842128328380660752897610385753899979156318569575281814916341376723053536583144809917459882447132882644022783746487217927525573975120912581926475691668207432616986159155877403152574922444767024178544692927712429305686689838222542127041805241345717221486656148487497786606871840341182417404146422781418709712141577271918164419104459010510515834581588893945988534606169366804378183132669838584509871137701584755367844579845515112379147602666326397208510223103160835797230631088686206268039027059982459049586602731359949399901448697658091847178327365239262709040633124994264373792333914437328203836695043748498094142210088985766905107009307966561993065070805256925542008011330921166328410500793829952447783961157864323901913043878877467270032180353021596153963671168664128868413282589646001835676074847488296796183876285646108251668958705796136324737535055888543782125433626581750987146677309533427583811332812280225659083291960073977922143967329143050371672521616019920624953974422783855851432441597207652021204799974871510281346563519800215473020901022038720623786608602475344828070645098843614623006070211496594129564339108856702338478873164178206135327281283692632933945878957681485515200842132481188115769359319747099731723134653723399454710015103562997619464318995479472478572624069719677009714572416627502591806533193937118889649684088687025823176590751280786439984432650937393986533248459885485630498793916186677065940580792357463001787445977136257079334153807011637447959235674610636683135530474279108028681840680610880768685587113469274388488665505865309288274087935336436691137461808463193738615711136541221945735962763275137474696335264305161203798736055878606286522524040825534775680433453922462089981919748917476813699431229069895146714844228069386464404663721699514473063862553882878106359451229661837379549589611434765695230165999239809623894958473905804518708085796761792791432503473861151210581054527812829081140353559407402378155363611115694256438393199941555044287255924303030638343371396034355226619076740581516798385695286699489952850622788463719043853377362823812824017670465174790841205254688230642959229003080153522859418100877847625628977990024463640595415094278009462071549568457609300027078794290163401326708134444907371981818647232421709910015809381104094807901)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231612120100752527612745944518194423948295926347468821369601613890852945306279,1043086265026529645096008785988841296440504511391632846062084890164109673074271522371359941297,38483090755491932926821143962951434677167590198795929669975502867116943060275664495967181535265730451068170740408,28272990846016885544437686053159051576905404869255626590635246292835410619,315254382373661698343560972844489944592483201605461231925502681105757041948455499747948225234390431316281163858748100,1897362863067482330909131243953173544526840947524488985184320604886859989641274071,3119687488328099291270843736794,231612120100752527211722586215484934369550129524499935970025434346358334989019,1043088257780239649824918244648315023867238362479362029564636271162468277313490088316267045640,4697642914488761343606096675164972768456430462339540164341474625536793227597905708454010473823694028158477073,21156302943246711973013544814745036380376034696962552920401404403450297839748672202478672062047646606393790155736159200289569,7009621681846583603112854692981913333752688548753602913210645736066562541229160357639665929491036193434051371,13738636664841450067675975955303700058340238124,1043088257841014752573734644260568795498688533050402799552774247981116467809757647073266541416,10280480696637320660266201372669096591359237251711639022337433772147613027708965641884371507913579,10280480696635620498873363478191393801711721361570162196448461858797347991090696759129169873249144,16632625756962519112487580998902649,309522645737434884141359994,7552898376008953790556839704174964215010211838375639163777,15543226270403312919027015651901742367908915423658500005697871071817119928934120465318,15543226269498687221914785329064764816843073584096138494423855096136715448550840771560,231612340970130409392316397441085239277154922858196461813035462138224932987881,231612340970130409393101047131360827409035351603759466545395205085591067599854,2060143812922463743810700846063,1219710256955605308113924253594279764861938,275668145167014355499394035,256318102064608424292262900,3853654158427130065656184801475646283325595728426223775977514302125146512600892852353044240533094798508129900983220773884,22717804158885309791666211534382079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9240964634379150949700801648536215296341751576133767684422702973488620710520391745102387163555239167330434568655900655462834749212251738984971670318249788857197244740315228784082232045707052761400612458436944708589840367708982647367904085476179679383665327069911053757020496980138920965135158085885033839903721903843149190980255851152405343836064796193456260256723849011774538999791992657127858356574527469920825948495117023767789146252839045166125067800881700566528818061234392709030344647742648297943679007217132233105065285293896188372265616070086894708078123793519947127206578939138973059808079821194021219605832580498474658228916822601570230153699707448269821905494089227138812792803766869883792619131060681086636587564560639567534711043634790292056328152316347476907080273580991932345772829852312452627086443049053438599899832489647864228944941841155362226739584693368809062832632407512656959244646008450281688342565034714254286662612951206406624908066851092217718539381721710428320281909048322335131668722539937007723661218210592425380107319882807108428200450581631393309194732981338190333104693542435356485777408784836978247797594553743199237254763561121866370455191261057287173191494588011670699568493613518646102632564057911694080173431227464344251067812544741586157992908635658657138653250629885545867653242972670705621481551914039237838897103994984975944850576450746134206869146258070272119598639946888398785425338989153757811984433473839965742573758559625429377182087960956716872811203710838687074273819363688671281255641315114754872254821766899256740938424114554039516302239961530110184961194017553756887778637415166933783826350952925436656534337306061717782146684169418770676621681307701919187116179382451877060000031496205182626359940462099995447064977817657786473805944474235564624675950028346901934944709411472438805154396963543262533724170496176828546490103991015834635776043215119400775698447250588518992700456616160749985623955500835574617676840073485595213201678147602957032822428777998956895320604472727274483777868456226582399467693211561068890892050652024329414314738016600453722279118403730440802594737885489439985024881133412037760919414690219756722487639524615051303135476491040632113822546097147792354636152070226250516779601070492187245810174024520670490478336235663946279628835447020587767379113554712629757435937098411950604986212241085640544457545493788925028395376457103929015357087729484818436574711047616517847685379191845615663196759228893590032114346244436977472182497225811338158022416500005662239759092870537552681102430492206460382416053787688024688152217973242628373310058468350267058306289742280156254474357796634730176896149561974134784876772459536405962403939932542532879465288810215701266691807658602749111200633609624857952736659635943004425212967842969642571939067221184)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2773169452988929417928004314112,231611678213728574711489165524879914100379758724108232668968145872811845395476,1897366487865364706203614777493048721296677891985211691209546324315572461074556106,573443834113007895212960867188926247499414002162577355864599601201088983181990516537584475133700016612863]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 332825056990625639536592311921593334309200459084731383488820282144463385678199111046052738349131853513345058162031923421497776890395873590487139091729366885854841214576591519628146995051404686327014766801541566034473675017227519354360272349475099155105988899288064200048252753056378238216022661095213007900961430210568062445403405090202943657024258678804413321623108484209999977182770191468882222262038742963202484796635240018027178390321271831158149591256815431919785515883924476486925448957069454626700232477961025565513861071452802152204490285857204143042904288378536684582155848156551631053289159530992232713017957801396344790434693534269473443529887725028245474043493441209197110497695614521666794617390683221422703397362368467028412627310699442384854248897316909791598908882335659935089044181787982307647445991180505892595564328785796239182238237754406196938791662507976105980969933475605825543002586357148357990970896483734976514283771362703888077929662151279905959800547982252605145209204939918365910978271995623313127195711375870048229365675869385817880376684202382015471942541252362420159957245368412895312876424891074428714880658100521086010002291102316037206935878358993726861398684966474539921369090501294837558338289952332634175712319088868289232187245016765961246018461396130594418311039669277885195059084687576211388115804751076007140285614820650852071595759139265722919465618687489258165964580997070721066821870108952843094318983549226353182242353911525603264449034031647633879050503309311769596664340720972374799082824071044783835385270815814686886983558895697455499910857646278932946019317304560807286772975536307711554532036127652826656322572780580825596768114159601607185364188588073526269557331835577144100617717307956305348212169712440752692049623485502743319335611757921475583780664916368526517419433757626397244313182068335667947389388716681318385324157195489497375928448142168093954359848012761712532651960713287545807614533306156861563199623867738405126995742834549677137361504177437713863170125798603335187342861400008254635311900978969144374153728883128120129106358091262283981024620851708040551639612470219431139235960657627749687664294952381072400520710031986789098909515807597496121056595111635169684226967367260079907701764895924094217840780485802800661757304136650489287684448751254689304440321967339299538753265653234600729426047547026262630447773100160722229672812859320555718884156571044391209682651358055970172512996223576175731944292504256640144405997324589749097973420929700930060741027473605641954463662599509211349043319446392478006455262071897193426967109526520886459574868050822008155422497323080243927513558945903656360366236799669365718787138154007314212704825134634585687108371236012948)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612120100752527612745944518194423986410875486476036520027922169159377397476,15543196574248815254807603150366264082794477794240789419727237300634116460298354501351,34683914569881133917928,8544962683097330852626503974820587899837618814989971528107843219348948209098944105140871430874889,1812555803146926324958976583434,87771980294601450796299278367069391352669094780400459508343062755069385924142430732087292577734108948,3783299521305122741461758977814,3119711666549271614484414113559,3050356800613450073412544407320,2436534410725430145571917637401,19148912316906225125729595191338780,10304583293725074879822016734471965,295010370147117773816506143,25070019022817670352574199492421408,25070177490018751505058565048182561,75109576449610175839352382375251355426,4209143639198070324807473800995,35445518505214826040650586441119152659823193794359,2535592586705838537842411218746,1897366487865310713907276436009426167103418642633787855659948635057742540375500752,25962128096456822802554302876919762,2535602256193555731454431832020,2535592586410672580881691355094,15543226268592404957338737343425502680221796792595597560461289711979171899352539899865,1897362868479098577923582698419563219738162788637536787383588255111271930265511902,2282725275166077560511123221487581534340011466468658952141655874632620522953680867,231612120100754172917343259525407698371224544547684541454927042950632888510438,2357259094200522069945751218153,1043086268183759406966207815609794529272613768534464563908985857436660892164838518559465187313,2198841455831238706829390718963,3451289536070140663967221030559638283628550677297785773699083210237940,61873220896623907504308929807320745051191879153121878298503162,573444107519336270376149057476172163795368428835027300892243601412961778628373897214886295603004155275263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 74295737343055927810348852968417344559007434569110926142613445506305292515361599059921288613226794769114663280002883753900708760037415805818881479662616415185448842670795406220546949703355171778198465587641111337642002161980262829484684714525933474396947641872389244508394810368007162370319906157321116709710950900673900916862811678411804485818121279512206066285411061441537917713926410040381025255194336967754580738320199492740640784273502982650613861516338803287260917810754042914778491137309964054460943396475061505744657661582339607949793819289706072455799720809028613078259661340909237492944627701144829599402264738958654226125805427574231558676535722428162132069381819509870403809645954236370078160905253971439639078678152070392081639399619029348468419527378362685199641194808383083818118209544775779724207510314316433614315026779544054696991375997889676116426988119967922801887135638646993233181670428635806541349949084558111035931751915888419350145187643824891043583589376081089654143991453303810615055031125867440014211801409008825880082603047173307792590402400606514543461854375532376165190492184564059022610734327998664173457500863967068136524420467507602398854902839072302027542858324117945495417357850715689077373282242162581838019570050591300830811194556296892047561198342177380606463669461457633482266774923789374924756674181864132951724689943052347377257782871276903641887828756840710130671998171541466255563303422800149530832135871591410207342496448997864289656577293663079997452258365281353880224166618559740531333079274199436950584250949780546599781611350176294111508617701221937239871257868356362655050750875461194789730021573633233268436545488179469071126559671087458564544361489870211227402774550366897948720284000766219663228943835948288916628669495865281807186904674761756488468051101931905200679096385816885222987039403788847847080727765340926339507659288473249190979365101860819727968517723881145379820703962185873872149072662496292797317916408935981320784689386707301745458352484214399228697887732527252389692630253994787467620120765404937292962815889159781146286846863766759887343826893759574429774457565466771187327802870736581287941173151152987868610070280411548943465964416555466262180899009823692562261163827901000267507988368565261399455591324224703563893276645221078809899070664167746027004927762163008204961771679539627517669398139031319016363125647984951585356659048492522426932549344869056462464071635756728586640545297375589138914626368842868402848856068341879888012002113510426474969029813505173395602292092522831018587009718032694007398876745286885860479502942499624451336681388297743692509490076964837455599306885919506750995466230935513560027873916549857218892252616528309944996278945412677818377269944012823979801501444752302298100768960917466911405968294960816778588978975576209861700431819203622)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [270822702007711306288638177,231612120100745936756259330567556905163991533524632306599114823615447087098092,1897366487865310783025097124997663248325180635099611947135299070770454759891446000,231612230582628778736060355615292155698639646244082445711820565587671756220658,231612120100742651572393184296334727497458199010974781065468633992268623030517,28162495489790420865072350795678679178575404774422745223911775613584189694,231612340956637269813502826800924597020135463379886560772907614536702639384840,231612120100745936756259330567556905163991533524632269121528917796608524855697,109666583692843312248696016562694171032,84414172786542092575845192902076443033,7258737058586972555025191351913876022186147437269775591845,6277847119135329014455446069348728841797174546501758527931,4326807392415580442644604932015916781889431996,1897368297116772515956715672447835670570134551468592597117242335053401970667596222,8544983081807918751042703541539479484520433207978603302929901255595136199073440357508964106021353,3228199018277620489974850878218699849708566840494263909398446689258643410992938219994111752342525401463849439124003924473,42691807638625991152760550307129501160733362467816716539660903635142740841987691510542505832303972960845353855487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 20661978233593305817818664717718770946943758324823527627753488951837183355047852825730075793855018415268572279949210663293484011244140029294922578862613077995138605336939985847490617889629502644941603389098349632230323414985195883418831408456151013233665918378666805715007678818577340817921633524083398117470386493852833884752669319239611522924129098376875684783529153528387850049832284012189153983937260108528123216278076209075623625295647050063977302617868091371900636144020169609395310416596742237071730241905489193526034699885654541810102437127446971104309981988155945424575379102458419306035126287717731184040001592341262918563760483861779439506493500127539995652528726760020482499682802465350387345420315125389269318941567866283969802028333314567460425089234946841558180834453160983716789803696511711096991108345063580918216742991366594997938047721066721603985551893520827961495362790260855124384879728676612020042912714053102012586142438974079126948092213734598653195445086386050483252967562751058275750685011431656633872627371881975829643522163720175476240286777707422052862236802999023753289963070638919116392983039570857295672006712103466290351756910183113705050515526236099464195105550105216277842978070042068546238439343634315473249875234872352295569395463593745944737183742203147614274931908035899791820517354479080650539070497895708976204867930018213280285949407987596215246024821539890657120739901365619397901787613182897293170319163831717511526074714457239242205619070121757799321912636201984359565109638913161975013874051261232341769418984397846562741177175869064025002282241270425891475740920029912198256151013556025627749774580854728470426351175797773495594509273809192883814515066883429710191553860021303487065461815494792959692123451181444254037322724834595612236092843681492128067181530254661902457960427144862814557984059637155169382658462069789973095427399431501672177015464900011338093629319082040958282068505404212928241700692285480272021228356795177697798623379750817159141437198933214454524460289841784554660127324804933587064842447346598357874053751080678114435994698926499142764351080533629346904229647851110013478504516896111030956447276323841679333539283485523427114967673626843583401827299754512126792651818582058367344571780378067776518077379319971783752184773628516674869577938220800450158931369709040130373939643051508043816118163263418269925933714648169105187184943624685027818350420756897584658199607071663916401707525584036941350834187019938996773859088420967964441588623090205253512462016683027207067722922896881509074261596443595471791992839211370360767973851252484121560981864516940166144599728675078268267699231899068295647995725243977720268745017489283231645995671812521851256778118681980115001198887248705839413478411679796240476898195300181246450999809280465002941307992111484402980194659379612618713)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [25962128094038823589385652212345421,15543233679287220640655491524389586080139387470900186021780210744589442472475347561081,28272963879485587982941812813422473774901310244706087539249135473218464630,2080014525801965701904715870424972638727033,1109328481019049873395005074301,231612120100752527211722523357760925185414225593310951560901608837615539104638,1897366487865283808268889081126522039842410074551740233649419364567322241352510335,28272936919538318843545611454547294076838163884444943194714848482487610242,2822606057120726298712267991939,15543196574248815254807603150366252108711250899045982683018967148122192749291840351108,43401632311561666273629363194086695787639343785731407406186628561414269829,42959920545367070191233538818900966158682472811512502666656227011091114886,44285055843950858438421011944458155045553085734169216885247431662060579719,45058051434791401582613704601033181923479299089339185164497359234050993032,43732916136207613335426231475475993036608686166682470945906154583081528201,43401632311561666273629363194086695814891032936018292391258353420339161994,43843344077756262356025187569272425416596214759950312145717030111737424779,3031252380863625889291484210223468302365556322412324140191569702497244537549958028,15543196574248815254807603150366264082794165572911663008748863254284947665980330486669,45168479376340050603212660694829614327393418414280190241024145651291859854,1897362863067482330909131243941196539233449423137104650811042880990441271909591951,55317866135920453163916187113766741052534132184708577158471921495659981272875643082484983994418921469824330771344,11748971783830031982817715392718525471611241796736760556735765928632661145537891833286812923800465,15543196574248815254807603150366264087179205757242956567000394601127940380222933904274,5338490739283155924734647396908690557605731268966423448160223934458771,6239019592997984034583568518174230537120366025161811231232143856003702343007045991102775860871177280820554645,1662390462132516548102199766514025648869926384517405659276766429419069989152646094971166403478,1043086265026529645096008785983900363051320213904940641244857418220329609076764858231275269015,1043086265026529645096008785988841296366896828001705508801562098090218514065774237219503156120,20528215261982803525615111791061913,56377825827973983316890,156867889700095795934810904444203838363,127329866662358432629560272132592716047291085258125414488138818030368261887328135624436636,1897362867705509799137336788937780653943947883636513041462173040249533804224981917,24015492194255641885658020816923550,25962752060549764244564007510256544,3367337155829698736953710193570,127329866336246294567383885007800337274562567052741588258552743368563062551631076668943268,25963237370521864521685273725119398,308303093241988962637884327,117296033371223016865958704832009554993493043915693,2337514919485463383940321651630,25963376019806264484276062427032495,19959772940112653673016272932678578,20690494282981713766736715936541620,631628548027825968567274027711865625160630,631625222361400860412625312357990850505655,5174273821584839267129660755574919706605923256,127329866336246294567383885007800337319462455782342536613478902819137275225138708493773753,5709518945554764662366866813346754176593210298,11329726007994777969913940862481827172984728510,28558900526089675608296524681817024,25962752079892577376419072032877505,25962752096824622490822376517249987,3169357424292756897252253379524,127330170300718197059288178692895652629703366697890241284598483470117814691068129978526669,2436557382677474330519436307406,127329866662320436583351324908051895465460846881514118118403065303010152864178919302933455,33059159596418252844000,2466234086612419232978899839969,15543226268592625745774244323935540943151123494071834767945267978881731651658943736808,8544983081806704219817647916547503491796900312456720279716294382288033807862540551054357980687359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 65204550890011683746864841439256417994569017968277414965347357942449263441271246229501984531472989450302038386795940854879032831811053252391300252221859998044538169050572556080250782262434785206834066807183317357260015069079499209971103676070722971843476208470251133487105390915517537252141921572844422327736422615173619227131157071219593077462987809370999226635699432874861491038468807746610110655557004491135524286332952241563303814357476159552617472731083611705591412225619555650693780902297895525474624937979029214957340233225410953757946741903209689634759282772577447970561000340782507535258904859016558010641760636180307631583979432146597888933199567529734804115544535780940892754715699514098863568078118056571294666271786557954127989419575199020888641077760303447616569180131975941520812306981797502876707965159515383096010878140766812185279046226336332260262950864282290413538763995799551947511653789080330590714773328719233477312814319474478778695911690538982550821104055476354886514306065199886542259475909141582676561520592184247423844197332269751967586380101394534133407268200160762568552845955020479991619005418552642503504786187673449619917963308323185196952984112771964535854494107175978304359161556759209992107382372036356778384180414104376705224821427090948825914982942512107613056547543228343311719762078959393831469839870688806545794380953129568285700053692944687269062007018230133846500677964514804293084833193669730854947443530100165545878629300407487606466868588114236306968905582002874555509888421088118665426501721806720236188992513976531593510122532234731906415946623741874068742003219292083815295674224880449011790741937496093460120899740975907733653180462170292445964760010546991791575986710385718460643371278615862481402218539972621947459010528655640149780735760157544810912887114715326728761530089855140244737860131574962368709465020337391980665488346439402036549207083613483028991635638834513696746180775713051922445162454353999652982315554012773991375168988347343428362589896406367047293263720547575458241075587468081651851893471864109648900270691654216446392614702904240783990297755684621486259479995402304581254998130474624207123187736925623117314274589007876912754392531720932995599409182407500208662101517556745754872445955057614699594929388504503017979588715216377908676285200032580362919809246921523234891192412306311820793447446173734437363087505564341266003399848156217641854995283807083217749671214852442508266293877774107932684914939051969799563660239412113019262603595154552636691030052032493141109450158311784358070270051917558863279359638862516507658329459075284006883117540865911147035601910534395118599146283053247333915128753720578543064270552769204521074279107147999292490327028730650953303064211214372168364680346325104337458545229299408355971511526522882876858094297577606159470347147382387631233222800464996089701528523788134850500704863225329417018316408807149375767425501077238278992257377343389165635094435507212270100633560463476002180)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28272909951355892686772911514393518672183058135407598340846288676001328243,85080896283817785163665322033730825351,2282725274724244431768585215342887441785827877655688174380664617038155495525756042,2466273990020326920764349262987,1822460534305670535827316452492,5274040582916588041519423011204446,696941492232277949033013959748589122792799,31732093114755835899232,3451289536070018064323951759450985568225138717292618981098194234944874,100622078302701645851987728951385416874118964598344959052986928757454472129596682383057269403685105004,1822468994720084232015351917934,15543196574248815254807603150366246114726813280242582719639160584368907456677966654832,309522645683327902709427569,20771693319791555742423152992595314,5351970712616731244631980904452200368236842622064247088100224207629684,64474454409112587928980013229250784631,2535609513881012426525422103928,231611677620542276722306060052512254624911675727029324958767010711547583311233,162184315222353895374032518914072784258,1897362868478801955973638627586753096388816683535322104406207903590874777522187652,950852806093569372071737765256,309522645737393088470429065,2129479336930903436314551299467,1140867476614033850484391108814313518941288002368653265393379499243184546383621330862447668635,51110048505839485211308593300883296560089706884230260400370453069257895230054628508087915580305569808580058754464,28272990846016884637188352508299811027806543998307036496013359244196621730,57423921813504107376559142536189617989892894731635510750587223642205756183604937044543614744248196476866463477171,513810151120622790387412404,27156904261108635741622,365111831775401148487544248,31879288760580645825978,11348474214594861342368648822811729512002354956733148103668809808154211738442191642705284772867517,231611678065387979150329053172129873772050858083129753629819122453532379721150,28272909951362521355245337156988556399727701513532454824908351846042480067,309522350427382523064331717,3451292827079328866165266903163217227951115906391744460564753711803850,380172021611242407534100151344475340757827639079808459,296219591114641966700998093,309522645611279106643570126,75109576449606548619117637523169553871,25962752079892577376412467714371024,302264663042668083249229265,3451282942601178239618332936378678783829511682036340903930959772954066,28272990839430849871962499793433438468973632272225613387257367626693651924,231611678213728574710974235049796677702626847314748506342795198869305797029334,290176585582277488735956440,4129890081419309802662298693081,9024387426292149115675112204876121785485342576423749037536,15543196623104787540606408507699972991825475769730990721838009346413405499317201841635,1897362863067482330909131660914694647314064010139337447242962297730241334745148900,24988928965839486696641691890003431,2535609513438434760912161189352,308312833789489383155117545,3451282950235041279999834260921900955580116746556535324559312742690283,615299647443525319996192575471843457674734,32026574465197689417199,297428959638095574791597552,2525698734403443036390077279729,1897362869030928183743951938821540311229831202672804733346155708910847225131609589,308312833789489389597863414,1897368297116705107861520378713539724786955208671498759712609488583980258618682871,231612340956642204719476616398439052475572351458591794932204897764223400979964,37635645818847963885053,261155133400569264143511038,3179136414621700494063994940927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 59578125963640474248226899792426714116833147469594529310004346829599560282379273952912447499686045210191455220992034704828537908637243191242387303179007702623875042650058893255767348742748913848808881075248503065231472721782106562798894114908071770732213835442495209021303350418970699544277395174010845947933159444227844929770257615205235558571092095272663898026869350844196010243953955986462033417980064271152927169929397888619836504402398936150514102126431797683384922670677560544359520942615968484936633824924996765583896772797813397259644252353703575573453072443016585592920401301072127902100342646676297163867739440492963654511618919281329970779763513991161221627872764960876711926647247846872799606383422431579374660069209489121330133652468469215329401749250948619179475332275421660208318835958110283081776121419750454005879422853662483615872946580602587813922938332747844419170972148951308898626751461567712581258742355922221746209049050467067948890226705497598940294430467309888260855308807500675027553928538576713515352454529093583343078275738989965511367317181375503742287716804426410745648785194031880856652820838022886543422774680310334506551521097062548273193044751105737563294920697978827635580379613611083207332436611683253116923725248712367340868647944931002433966839061615308199909559482066615097183057823493168883779788054011363470641511458815346941732970534721944176232884360252691432761458129964531431212758509737335113779335349635186022723206269612069799679225534786949289869484115281699343092914585860539932889159694644000589748720870479001640940111080756223363211691686333220614578013525392620009314852898849040423365352525566068236921511052717633743008948450998092282727088274575296353926888636516647203265750121879591160254794908542641957785287967818959598485601380023948485878052960142821544745697315983094210621620541417112053353253162009000881235883643200988402981555502011095300045945517358703126231870772940874739762008959120434685864623976047454950276473649384171899190807858505617523178831926515832088352424533094296331615478964326445785490003947170216855269625784469220810489526611092367169362185039572511899101488191472654359033239598454317294289791041632954737622774134703621592483008876769822112287317002702014157182296902526024332085673786083429383941669647858950707937549482272998149471028222729381708815786026763138260654680026697450959184365758767117865681623716591410178796712720454588291851637850606494198209100831321120627231329314048555118590471111159054671798352446171457817620914640841020587345676432839385504405017565236283055640474507218634020983577286641286624329051462663441992546326744437330789557044061070961745597897934809710803579419037067685398073809512962600330088481578748150216333499790228944353915308427700501457322563439148463201953240679629221152555958477785622058248776516595699364349356160770600803015043094349753849722090760137136025508930490395483783579166605852390085704951957123947891761280104517837635650471826534345277407825348926499340475936929253139711750)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1881890118967272017603240439549,28272909931617471812838145449538144051868195421411151325143289488040963838,15543196574249036137655589053577883726317337074670119165151963839628911973965287567114,28272990839423416876252481011047922479825948794166245039658755528846126863,3451292827078862987520843672955726124426283983332763155860869258063636,231611678213733514238464201272459396309911156544515919968950457866597709033238,1339504276001264583296413718627334721580828,3525793483219698919139366252321,15543196574249036137655589254960105654561912417313728872371104214863681346200002277154,75109576449610175839352366977792913187,307092691448610669678833446,28272909938199288365697818314886541249884530236791242072220559270627684137,127329866336246294567383885008604419408661100688874791013458148680096698125293222524825409,1897362863067482330909131734486455057389814419207976667398473341910896602384346951,28272977359450083300932583677807987912390788853948737356553058562710875989,304686055790147560249503575,568763830996277529364077114080325347462156259703959426,1043086265026529645096008785990487403795751736843262304318461709050943699601557776855774474129,50623036058978019283884414171721558791800980273748315148398517,15543218857894055296740575952125913646513018608326517454126107672931673733395504869303,6228816244217174528046558878661964353706530635921258885058,297422908529473087269973958,28272909944782712665771369099997577092623078258826888207266692394814189512,30992789678531565876379096182632393,127329866662320436583351326554962670697960045820063382069298415956110140000036130483253210,37486918606071883739100,1897362867263798032942740731124741195343010570310872301162269867246594094799957981,15543196614052787668866128528913020332922923851877870210636125482577910993475995611130,2386990207029842564628005138427,8544962704982224468852615316351874822667995285090740522201706117913130645972461263488001105637375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 574707177505491373115925442333804828467416613859326884706751336883799067053825044108452803802224893966124603355370621236622421331381218052965474180038562016935029074152890007529795389470780352804958405109414615847118993851504829323452016977849954596812322209981680605905233543619042933586045621687241188836731012229205004509635454499130227529150979874804275395843496771307560109924559021335017499532569411473124277050301140003485611988242115563230433001282781871084972662607284642763462642453935439245655798976555253740760293593686481285833365224163677448731720471604248335094482893277443113771309360526891326521336750514241712243657450417852697387334012573870144166775416450914328818964763937435816597127161466408027206252929267142774207982193095681532593539642169612484432930509791515168102918721296632112125483856341096286390403717451193025697644389159971948229056282993579299986347400905263138495795046040993841999940219681945306613986790207451447504505910495611864773351410961967836230127438816126019114733916973387864563864937873310144336051351223114862318702760897030791467812168279218931762981357301753726477461493534696190074105077585391254010870849143225657145377059361605103403932726414376840886435937532357054458945293978531604502142921689297276781993779591955178314872479382707695210129111388517010681622269545296179269411745209045174353766761563504729460019659439401369423064292355439042449082885078741883314544752206902688522831262093428221893061991356836090835683711859265433266994688072940856504840426488137428723701249990522827980551991533827042579128545440307814822599453952409663279285738368425570744953592922208907711930803864370057239071921605562183788786159785541838910505697271395730341882770653518039720114722620224326438902083700456219006900946907344773722472369637741671591855540200798467376263887490707081173987244745294968662423519885734805399265214919755298347608166944228322861121466338657452293247678650654721905265282040231283644893809609397235904895163682331673423129788239973506186338604500428112642966981129171083370475307178646237341148936862809583022126909081256427316257216403561240421853160068823395742491281648574254251132045704723512348315319475408084987957914840949620185121868426656948140574807072718729109914772583339804105975847827139066588143375776462045301969322769553092775338393304413474493569257385152035001802194578778096880717450524446755779200024835220687019006705037680740132078329205683864664983543464404250978558727145642277413282481698817783234730333104278612028946941930940898637592368909148345006307472976066637854094754884967177114944165214278060403889172425988828885934065286059435721098325612332554987314875677617466396472610559888798088508452769069551517013652323335930575971831333645223797568992538230017730259965299833562181809585777992615108429627424124312757584386810292103681090018557794185725289642290755115703897960163315326)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1897362868809789214623826994966256996852991907967136611456356255211868028683595839,270831410996936424983113943,309521760167611957566517464,307089590593983898610053337,275659882034475649077096683,67131287807917754761388489410360652041,33649887906278182924605,1897362868479098569689431194295262651514780979177550535394066621855812369043599679,231612340970130406580370991390435343888994081186817705145705150750650354544966,28272909938191856179157418462478754673282090287704442554355048141653193207,1897367392491007880440053182657746547522327461288396684015630345992418514705494524,70000334491436600710439759080216047195742692715278687426130046026919072626439500649533507517675385343]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 604336045576598888953074933384544521446830412142903578821964498890411784589905131151345644688427493579279731192525308075795800025719853535474676397465998732586580191256446815033477438368877974546853257826795304659702882530005612834623074030628481975609680015866705586185743577451199897875565970352251985439803033258001518901354775188912071099035210208390293542346922676017749938205095471647690016056772955521935087404621370970020173422146158511299040050121818218966731287324979543893622351699016982744748686773147928743166583626301087228658284382183427846220699366079112788851958986964934853642602402145522792802950938986704397330403974845177979518652903898522050238906997237493283088178223908988449223342681759087869857396268729861327346085297761214916327310270229916991519976965889004777312665826987652632640234086581634155341084345063396058128308927045147685904709421544116580340415328650347504470233514343106315437953634474363591582507377775333045007989789865696316807187986864918060033878660159602533063318580479621623633711521492766763013965724477699890543187563105172408483853601055733057271936123685255419466562731841951108685573274676106850565094761081798137290485549939074213773557503462419592123810229366782425757199195292181636181306466296332004213011772053851169215249510811562796579067085179218600951550324587023532253474819190836538236707344228341436186272486120325274796060719149842123293760646982122143971485688604584409034609992735090420821192942102482333931115755102260731961398934771359506376672247285462616631101163247780890159408849008190090080772012637616630424983376719149399703123704092373891469424834539312970811650346866056196891150186546350174295775499493612676519269488868285312893389632089968038908699249193781738878026037819313386020099757378229057586810734321453695192324220202375339509076406607176675007143667359057478615433316214112360824052037081558342102018880809193548061839234360128129448776563288627159647867863693691028487146393800160427357229878908925100271762340242182623338145821403266417455863216017908122207591039469291607521858502819147004202265731924887111707500385243544590683335749768704448899843023983022233716432293643260945105241250374101245739226577070675700481609112447498384413649515865583001930656316169872182535813168717679308599578554922796224651041968794896507078401881547858602721741064420830764445299284974780896860133126303860407509529343685482724721356269151133053874091794817205772416498284332599723177391386952313525834581698141374544497177238488264267151851393835603752569148080220895938346618272154044495783531728366379344865013541141204984245378459500165551015103993803106867389997935364250054657432823637476222595283853032135392811534338540247786014381582534000695576272586955590467426452636173970151536047585074071432899032516374629333044923225915135616625549288938714323955746199461433129)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3451282951439435568744802058408051106848183667086560026895806905627203,15543233679286889127638388011882855867153316715047040820180503271901189850684378231375,25070325999303021796384427176112722,2228552017807249618943146275417,37783526016212301492827,28272909954654937472508595780556885440300836197412087001731396313166033501,28272909946419378965763449038762847049117125542063607063451960513204761182,2387027685648892163385697055328,1897362867264202474928678818824877499781134506849320264299022907550328160491844196,2535609512109836822241314648678,309522645521220304209162855,1604554069186609381545199186536,28272909931617471003668526520051107259599515301963820602022345273533969002,3451289536069257946535682278577239828099672163937544086493591168266859,3451289536070140663967221030559654235987310742027308480227968923120236,3451289536069846424823374779898849433358097882664053682316509671502445,3451289536069993544395297905229251834672704312345681081272239297311342,35126762546024131375727,36749967916137334846064,309522350517430324744303217,309522645665370691153441394,309522645737428272843043443,33208012896797813879412,287751354254497071139172981,272037974948632716422623862,3050351964467305641938741146231,3451282953047354520907290861533489475692301661302509255923848518218360,301049538270257989645087353,259946060457416992473526906,1257880076069948437562737537659,2812717047605735539791866278524,231611678159783994389135429955584503444937136033003212073625682124270121955965,3169280050826692272139925959294,3169263123504034425896656482943,231611677620542276722306110951500811439705079362712078629935503667577012269696,10385802025136883935279261779669633,69128050518095655982700461599954776706,10385851542738455350496850518913667,10385851542738455350496855082742404,15543196574248815254807603150366252108711250860930369660467864180732795721634652926597,85080895838114635157125884663571362438,202928523209535711438256807435794146590563531632885087955045596437082680670979791203742343,71786750255154611560057517348058444424,165508440006055502898292060618570379913,231611677620542276722306060052877629947124139102100564676723332507483347563146,253908023169185266345754480522927452811,84415389889574636852173257515528237708,28272909865788852138953376471253937332142538540897134246752736224069202573,691528878591938620259518656872487829779087,3451282951440391968683864331953045044573707645289129755418188376355474,1897362867705860304773288039644935821403012841411892843375226573674365370625864344,7870416804032448330155025253708442,163509973147568745061988000015829971612,12750672029338674828384594130906430029851760086649012551608680392411009221286043480357496472941215,231611678281139962120291893834870929139987912497259574742130855733686757667492,28272909951365736040503474067026644440433370579782449741862699188372812456,221259253493999756571620012,212686865177167964631703080961911337645,494463352555149541010649774,307089591692840209402737330,3783299521305032704646066975412,15543218857899466926459331995690756279527886477638237648029934818032864855889210684095,297428074212398826846368449,1897362868478869355840306504186239763926534234606091768026767855800677278650643147,231611677620542276722306119933159346691445531928637364416277783375033284866765,231611677620542276722306116939273242619090903988388984596972017609855470580430,20771653705709117892517455813325525,309522645611318701143831260,29856974723800044444341829394281182,1897368297116610731588921467810316462336920960576170237841446453027101084998349540,15543196623103572738873102978391208190370281003624161186651191999421136936750180905704,35420775357148730798826,28272990839423416876252481377047807125283328713964111071079453390013379308,127329866336246294567383885007800607053649636951494920975406274333278270190026693128958708,28272990839433259469859269349359774520838966941731354996557468721304482550,309522350535431527503639287,309522350427358332196893433,3109852884902137712962876289786,28272950399512456182204604899378683955876844114716067814399179393785049851,25962128096456822802554303682229127,28272950399503416150292789011015984569991887898635196113205920085551526869,2248670961509864946656350574660313175962584,418693517359837063946567934041824531809136568901737770580636252748254170030515619117812278879037930858120367688594395,421299188211974795469459446134690919767570068208451478887789933532,760349159994644325452397542163790614054605060490179563,3424308193625115571678153615531524864860682058603877878514680171639804,5665004578077459142609768983931416466875364351]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 10778154046403995855972311153784905716542301160808166032058401762994948006114539106039889596006469812228336233794534986901945385153453854670975414347490568980375802303164799322361845681264801637526814742923737346673743022792365092558872178806901113339553619431903604538151448416119402392546556136947892091531041576935362711584729300474893522211798072979060881318772457205335120299428013172702187085491667943281981071619610799039375348452570472599826543031556609022730460608539683316949153248379185639734991573516539846451626736376253535975458935058456888619656156390652985834807538452914484964370565058655073594201858021284960879463279095332459007503641904592290643604679452716260848417867728793864241406911627098674949260711851156668414763441480754751803957507614605074582667003667224687594546735984865396223523073995445617111924868866073492993529945045999945060311890030132652715435263042036578142039690613436707559220526746791559290715613194735181211740702940802915577419799012624571572649488174342851604270759199987815478393790700105473984187969484777126918458000327012002684856251649436804897422402735316751250440761577357707967527464429925370204602344914973718722773238368851992596999960105892505289397687361146399604841001229193663205615625325173984443986656578472385116333422348144409220784196495482754789312549916153099552463525565948602409501670381519681863443187160995129325097894181133936748628576074370769007297790705524870385026340724760955881803398164741146092542142466379057446735753804304728511797401972229795049360417352178078391330037947844098250733802593700127668682685740251759349000847091833229815933792059551246920708800256334735252823013478277000380313834216280497335701336662003210063229761749121511112700110013800152794219150489703005249610722810158780310419127805213135557468446059747930265927116445983156676638783876878023994989978310869990393900084765150639919687973184624625823516564280859832290336510146589940532745379279936034924550206244695586286500439393207822834020428944528255037132273884836179867298041827260014845731233400766558006791618474586281083644187326528563659383921306164468845488282229626157944544866491781227379876872907378265796648574077678306201167134383733406792471267082474988905563951661430094897128758664110139738071629333183798503094968237480387798356017118624504762553092685404853803092352643339707779557169808518759821622935536498182863120532257076726643981839697633506174034504426768578779339101007267016749171078146847292344257008350706802842708017005015963510510644769116355143347631401570366378370998122103394818464454908314030820763653101706503401295244148469693599401560833115460181955313441127337277401768665682286409551179073106851371096179819431715689898435238443533951949471356922764658254398811878209824572668602605923207047729673846233822126397378475238109568823803106310514681113208363594726984416012536252056737686506283388701414152814035140256718028765515981962837318374261135401677782207270807448140098086627777965959979707497235079504620399796669256523815604718273577760292742376855519620773880666471760075810680240070829521071355954247309888187000568141882387778923031190402723268395524)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451289536069748345108759363011907187014961715343773296317063045755963,10304583298561663710102259663942728,1897368297558592131814221945217522755110437273845026781343044351208708333156349142,231611677620542276722306060052512254624890406618703848883700952689326389376382,36749859820935689582037,421299187329245390578409809504682130553289251006049270626591356377,1897367392932894965281445247644979008274501568959538831220112117927533348142364125,8544962704982346182123221280540476532181139131207069928764651521167849447407587039794324877260263,303474179122051077823411688,28272909946419379014809293387973239830851281562894959885940405049022658026,70455412472758985807693058785398699500,309521760131525973862299118,290167877674017455007479280,24340010752750362258767647353648626,127330170300702815992482431341060378989915852589776769732345278334883629021812755505526259,28272909938191856179157418461988045712138563676298284327520182265671759350,36159672096968040822264,15543196574248815254807603150366216187923919339017651927809484374087092041105990104570,2525695110135119783458046686716,24340010752750362510993420037797373,20203696709534335942443048076752383]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2617599273984655619148039633676084017877887160758601896805453820779381728673523568149250276421338370699510460299181005586233684806443460456550394617734556136542805281379398364822579968082043462822799552989591127949739150683941069771695115383777418561127405799569212109013879363697142229762098654377524235870628354266871917235327800258790255391393991003126613366903828460621838434416590575593496573980613566015199210975358320787954191340019880186732206260014564136501666556788657982983986636548452627024799615139499077500900610573866623306094638752578370277404222287070049438894647035400194915271319498842916560634068627750017340808595483420484525941921236067983752601968259178129652253350173607761017558213374486813619273410799990638544213469262711161402617719516990087216118945514431900166630216182459914341535218374883711684083346041382554448074614053822580739802533843574548740272756718159208968798620039023539963492613016827340508064825669422468532048198040645111062242267556351501506080724904490142562202939168936237936622778652779751183009436347933059621873611987295169623190478076304199376956416382447253407503278610297992816930044125764663438188743052741787747728569998923796852353627791419803855614764839703275535371663323112042539142486969239901373936270197861516849455069379892507936743346004408126855987050528994420683835507696473036884148495412850429470047055701039146349681393767374836769773938515264124765705976197646304614200297456536826481419807360367801330987162782035115039431135618376721368977522857285730480069077187520831737300694159322162720002427885136942942729867786489866811138489967337006200155860153378702140797729520583307687915180126911800639588889646182320746266645874622582737667562330146177477191934391906103514504933830740806162325192802040342772925020980214358836566586043524664214020342156109852290426998923732404959962756224736569712740668213880074232175094488198641735793398824248869296801339551729459989719750848524954571371728131324329854182030707015596149025537619662790833602195121544020740150893251854099733866311333306299498674321896679869556153789226189029839177344509991846533415019074918057259832533718698061176059113277863586782368927827119695688413863866452839192902491588011288612095287303387212599900324097886128381966962903888485740546454892128321518647813880841675167178575482221960350240040005344333764632057394698021782030354686734634499016789598651126990699565553171070034531567538262268944223931049806807597866867615585185674368200863703554546450684953591185516305057496848140548056390333078588135346303065971702136183597136329787570261093870425618072367090878410950623634083747537824654284686610687408703098709641437028876314591597153553887920413632988650165990046903491648688307035017241099357239065761413318881933451707346031063849991587802987778060264575928634361496206028323427363252812594008588229048903522235745199129)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28272909938199691007559985350960827095026490962937184136953826224469095937,2535592586410618522291388593666,28272990846016884637188352508255133312165207079215531634155199847669347843,2080014525801965721247528984259043729520133,221259253295808386007873034,3783299521305122776650426037772,33507798548936882687172607150044691,2080014525801965701908995551081076813116949,309522645683363088960828951,2535609513438380746311719695896,1306838495002627783661404677102453683697179,309522350157131355680290332,15543196621293879592320755176020386802168464414828425389042025842171120340122754528797,15543233679285011717832327642779474640223122109650658954152670885380234381178298086945,309522350517465499452093986,84415389364680805607074517873792267812,28272909865788852138953378664799956350010722086545235809740989869591115301,77104392404992857814493172601720223270,309522350535479910310229543,2535607093520453959427827054120,127329866336246294567383885007800337274562567364984690139291378877417003164361328536204841,301058836564314606005335594,17039446328262478748656704012184616183400805932,23041778053987071111786897221498414,6752633368213355584057208631867386552588554764424519813765142191373041180029515939359454034615001350450394672,24340010715273661994849125444531762,5211438136099649137058391043142976707732052999950391508905628499523333472277361652296450105060155898122679863,297423793991242609478186552,270822702007711314342688314,290165516130455052298008124,309522645683385077314598462,23319422840687685449280,309522645467177119419151937,379619974628471217819825730,213349856354515998466567698872810681929,304674101200849982505530954,39465183312875183045844360894782702778414931981899,308310325320554328553403981,304667606884077731275257422,19797969280834093634738913020622415,256315592190391944733570640,3179097727815043363390638798417,25385314061759374734930,3179143669062061910571241387605,270824769051853881242334807,309521759861241826231236186,19797890041791246993900453969016411,28272909954656745302376206284123150908213512465350643021166461880955221596,3451282951641332751077490793270410564831858613891227263110754029450847,279289906697023172663293537,15543233679287220411514050827768596643131531323414893056536923555253649080969916757603,28272909954654334527465990660597706621422955326304286992635419746573923998,3451282942601178239618333114855419102771459246430335369547882458691466,421299188138415009507896780944126682816748309334589735535089989517,631607277945756658586032111525663819478927,766335836433808616182557345210467535183934344572712852,2228539926482603772239761651605,309522645737428285191501719,27585225986601521151314490605483928,1897362868368077448429230912561448769273677625452759165117727484832637986193749915,231611677620542276722306131904684187419722676841463386961281311686248087992319]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 16642079196279400777888573494135948048280936835530881510550089960408494454205115447652832581949478645381488805960070999872070886357241941328106785693808009158525963439207900926404570870111669080512072731270948654479663218010183808058350624510528657320342118381689229990382001763783842931091567680871734816410528347092797277544930047847243283425678430772566073716728275132391380030144462948840172335988949848484835841677533996328238397533969122278416765873246681332496969812560567589140122613189722121808791637685665138311620400561157185067972798355870533173833490480034254419172296078491225243040362396042967917913180708789496433276640974614940769280439032530663691594024192835067550777769121968393216961519018590274841513694497839093465593599150906100296285921027718747957856114935104857043553043911674524409180090648094725042799851924713396387855149309434725139047307459718062859846593431372952994210021834078471289149688537473047553679266762387441650632826701337210146322239669051831119787776893826129429971113453760200801258715988311922639856318182843686212419607245022409530088513488250043325024452197566490132350312367285227098372147521869532399868222452578610657525033442895301521421112092028169708202917898042266888008857485359534129090985369768535736459119233733864038176904047002778994239198198498863390296462447327452816721857334416757360386547072396561780172093405275793816093660831226713684867757572394659571113850211762433602242163486423747934306197396540292861631934526510329773159684504930177943595405175819219800488505608880894655150383295400638526311218764689788114222077601857919948902932961393794718596298797699089326056333857787340940346367763338390759129583369062999396917313083955048863933134255752976154151270883039841288278368765892874929827643229070425856004621712053239835621969670091675649360195423027656291587764764005426970684772104479713438849610833003657222525087050184933880446604779972556493029824624677213365010700536767872231981920174961316502251447709372163881883916402535904393841040952496478367843811214800950570546522932561403863915445156207158889294070767151560983691024692239289752005167381506075735552978238070568375367114902060850797297279537589805691433387603576853424878928487493716259712360357969746664498333519455061565929527483115860739116782251632390179879600222395197173433254666609876354467833958191972213974258893343978811274286160957900701482837041955087539727412937289836665894439005037840277249195388950862416000891769060752951167682645228691856891582604837593693253674569954015540201494826928919915236041868591338148984113615155949481691281560463489162463991911015868761381967782569632947142704279276912291501559993913231185122468742963350753444771453614351968095765584575600817889454609299414417574557485320120360099040611445422857097139719181069836564180318934184890448012675934887014232598902746691352315679354766160943406433303743008293047303829826250570624613544056034181744593431317462254847420857736754537850217140940347631162408547473918145635231230385834483752071487164464051976041351804520269952190958719104743655774669385)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [231612230528667745578090012731837779466834133638901753741337731277856273512651,421299187329245390578409809504017272849497571683639900900879677765,379621450331966111025314122,34156647478486546852604745595631947,69124724113781719544478046789516409164,3451289536069846424823374779898849431978577045638174181109268027980109,4090228851907152266996255799633,15543196574248815254809254079712810217287647375607910346340076574596977177840015292754,421299187329245390578409809495377290876895618509765155009057438050,421299187329245390578409809493380852467393928800953039788234226123,24502240263407897550874485151185356,2931520601471151648967416330702,308312242935166704253450703,421299187329245390578409809502023430855820197874284190306431908307,28272990839423416876252481011538522519365222214648412947142087398046022140,2535609509747896773724321593854,1241419199657375202695426758282047977142783]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 31829369082583034797453314789720626905354633452668593546424531652241840780378037877593154885128787474172154929062809245413521766799031855314762537570864480034478773634384383153641878232725060857171015211901031207894466692045984371632923018210467355004530190196176000461025007314433416663443228748015460852324165070201265302458516505311713015320496882927914601721639033063940879321035994300365941829580349076302994940459185918721292827413589470492378052658495500388122913979728753064202138277925344515797152607573828359862858638472743482237885528367929564952063617410599349407689397413583775352311447058344690530922590567058059990897340524906232299574363361466720657435736141243155623070042752574273072927952158993930413553165807946560530402977738394430820852969673816690493054422817862976777061781874794685660681478665477639179034882882492576553157620757943072162249634526411398442535024692725904258134582206740539618039387004265092916147006178086187928052893850274894595184193325749931979686189088955926813209089879683664792632640657030513197602722891155476667751076600966115350952279314966019029290713341004484563922363912997443432778320280246614305098728192405153568740422766443325861839272261203536875254910219527634061388710480715365839073290259493078353465367079975864579568007369740289123198669395653878254048103291675636219119031790599856330328922014777476054056160271242140338613768895479543732246272766806445883776622787645271623632934481532376758220986256813851776418514767855809494701831990430339404590224027738606087710585950597733029020627675080477318059066282399410054051812962477048901441041397575865140978911759505081643148997624513783252771156756492648116199093001575404769075703199474146146057903522926758893962307277565284552624520075012019763209353868682483600653491239154684640323711739711995429310223434761987544182748048731153909126755191824761435935860573560787871899773230750437914106751696280111463433916105853038166284254933254513300616542417667846243691099215860839254673714400536412579547164769891362532456836370180288164274980234827016789682341456788552483456008823027278571644172963966851572906167699750119605139997398867934657116318246424803832499019736389664233865138793537297481830014698532716789918815848853446328088262137005528892389133750548400494583800183961754111219273633815835902476841932857604020949544454653739429757290642437161711657405910769806774656601873053429459340736543661696118172161398115134985776612010408267530371021101612355170529103136443079369593408693266526548078431310303460556432803951556563161152772879689903891822468943277745033413700181676885980440761980773292679058834761272244847793094953741110153968792533505016725717740068400279724044135848708341175986270287164316486157212110940232044809186006992998825385214995321188949635031497794667795140559331879508808036050804670)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2525698735879272693659459172951,3451289536070018064323951759450985566845617880266739479890952591424094,28272963879476749725612686344523435499738443295378310674447445677958937184,3109852876785516261938224773740,24988513007105068790437353270065778,28272909939844793241790070209444107098210643785101256744905566911904791155,304684285785520988619192948,290177175950145438522718837,30107896884559181429366,37192960029470448073335,290170534095339431124187768,217631442927400348351380089,28272909946419378965763448673253622356163821646048506241618860855251614330,28272909865788852138953385242137247172704807241378455926930960990793022075,28272909926673324277908976167393926831260193210409715605910926127509977724,28272909946428418997597441060840847400137645393353448920029492076637764221,28272909946419378965763448673253622364804696044673020088992260426130438782,28272909865788852138953385242494113536406814150527415330568545467764750975,28272909865788852138953385242494113545047688549151929177941945038643575424,28272909946428418409119153368339525790532386967634722410433669158134528641,28272909946428419144717012983966177802538959999783130547428447806263573122,3451289536069257946535682278577239826720151326911664585286349524744835,3451289536070140663967221030559654234607789905001428979020727279598212,28272909887181214902200031155674617441912839535975595657244166713020168837,3451289536069993544395297905229251833293183475319801580064997653789318,28272909865788852138953385242137247168050643274447714418088633132693502599,28272909926673324277908976167393926835914357177340457114753253985609497224,167502525477800362327216208232658156170,43401632311561666273629363195157305820953389900218111546128403865306020493,43843344077756262356025187570343035449910260874437016285658805415629175438,3031252380863625889291484210223477072802671590574478674096750608820171882678237839,45168479376340050603212660695900224336783794523501405451012304489314597521,35418919665190212909714,33649887725956128488084,204715229571892842892299866686778423957,28272909926673324277908976167393981281093064527494611254690443068523330198,282916093842033504995949207,35422018535405177453208,160191284663678515975019053803954944665,231611677620542276722306131898836798049952242822500707214881333171269571361434,15543196574248815254807607971965088459330112498068254432035191024901001450330043595419,5351970712616731244631980904582890069569123641899049839557959645575837,35420775183421598513823,1306838495002627783660961901197088123173536,5211438136099649137058391043142998422282843093803742182755455280972551205673262626154437871529469566014339748,1897362868368077448429230912585394012099707138864608337416951065826689584292870822,304684285785520993182595751,25962128096456822802554303413795496,2466273990020272877568820820920,1157163764424324343295044534941033133481892891577231868250162007036081313823503128176469294012,3109777922941762106782305303485,1897362863067482330909131832515269587142278755227100113820380833001610912882375614,45058051434791401582613704602103791929544658117574737836683977739092278207,44726767610145454520816836320714494707827004886910559282036176576349912000,44285055843950858438421011945528765078870133912691654542505775026026757058,45058051434791401582613704602103791929544982675747313223821388208583654339,43732916136207613335426231476546603042674369753090599005230183557614189508,43401632311561666273629363195157305820956716522426420450582382394871823301,1897362863067482330909131832515269587320706497545284030584159980965287558656441286,6752669206044977192860862684786000846498188730851002904424733475761190191754612036296050039285406028416564168,5338490739283155924734647397039380254232879494419075176921740103039945,202928523209535711438256807435794735164638772418749195575674924298264412020513028149230538,127329866336246294567383924506338004646868795760742845451822393362920630346680061273455564,28272909865788852138953385241557220879940488349460005425501489092176559053,15543196574248815254807607971965088457869547524704791109865456816559799570675645332430,231611677620542276722306131898836619545968063146893001079935959179138553002959,1897362863067482330909131832515269586607006420630873015477487358529900092883876816,15543196574248815254807607971965088461889569258645134667701305935770059407922708790225,824296065455731882819483475591463443801080707318293017930491099081587374579689541182984707937150803295186,231612120100752527814520527207613887740101664977643838506092876899294389386196,231612120114247311291713489590671377066044398691210544271241866750414405155799,2416734624242149630103517412313,25680894312502955260891,287758586387105632583105500,2535573241531253194584467749854,25962445012733952538744327611399135,3109777922941762106782305401824,2535607094258431808755455015906,2535607095586705468466754141156,231612120100759109631784458825861186765016639740401566078919742950362949008360,9456343615970743198017094544425111876889656306,170161711487536517217145810876651912182,1897368297558592107127233843727672893166387410326505886367316042999957316174789624,231612340956610937521907442679977414002633749703868507153262137335237378489340,421300393857013383614213676941499103317640326022707218580910521343]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 9128329069814655669183204395844191400301928274376750244956936783243446885695747614606177337107284856267195655067395440783667842122155093840214499728389878680980290705843231754047672698677457333005172979985566491516938996278476836930946842901704778384516064473398157007560904177381518657705113243651552505160055309869300899153420157388328085720717857113893811933564769456786523384364725480911380323916369895939348666524608413214328543371929438868674892459798372651630777030118542893057344620468003115365745229868386397533629717565855838760093390800054907693108712295080423666735763370958963017483231135963187101098865846986810843525486570969947631482486663517347910613258609457369476776621878373548633139648394857493185694523560155041677678844085752515354691966142352735528211022277736759854735525378745023953766143704381112709903191586914906369463227382967789528316958553544513566428754622909392975777357877339053398767207493071311218407496260431014169683065283454675905496653490865633813093494737594493394943058626265966727671973693006776167774967355390097991594773518728718837183932388430730442038038222853892384166219108628500974658092092715277438782926927973120573882089686066390367498481759041785277722722487375016922484439614724437201176869738666299776758444405505693084152818229478779795378924182662650544945658995399888911515062740555243635084119963702940400976966015771774005593823813537812483670032339103381418491385265912074565710908423322874022629210204802591334971464138167285842720778535617338679907882806390351203547777214428538824248663868582715099149843859979597697278150108559723351652916840052028229587397586303944791755033003194370524510426980187084655308099888404968823484139684405228668458387386184309628560735876541144816097117455822071695760450525103876471612167593409860123963586885278022138335272517398440517265479728411395186067954030928155077970855733470150345647731416868330243727972789602097191092396555981999203522534531278485032890008845060604760635904590407350677387484830189657827576399865896596755495324592468144727774322895071502234035435871825163347809621027689829345502896290819369756090331355206145445691312774026415701157910344246980081659906076319448013761250029677821168922397255393750722192215833338605182269037727831648761086510196023658680626298731542565406736720000705809860796440604008337372224449246866730370826446716937202629909823889977188157200233603202607441502483687190845558717109005426012722479805604019091081107499022448192938932953978666185488199124337666583558185905142570305600877873830385359182880635206463392270115114313525696962793977137760023503772017716653927253721096479942041109991321512142895181625174689813957834993773537765094751667310993183380572575285343132343872933039024786483760286312962544189639887334914094862411426860005952192663147899649642706869862542328862460413908018706990525728204375424549751695878819487400675546099916615410286653404772618875609275936547963094351669938650768418960455004301025475499302576194712251437592229931712591573589031934859715400182124065518762646814836620353272903803743375283563945378915220274519461016584505229252986986363908678586112279060101460661381133858621674615263782560886074074734244)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [10304583255039448706210272811859062,358260048987812768443811688255869772125593090856905213418327741839470391901312,3109834742898240070094595472514,75109576449606548619027552336482548871,2899434475798593656230554629411527792432004295,289508496003156277411066415906961460816417111587505166365384915247384755092770,231612341010570326179166268615105166205946867580448716102479309313078295706921,421299187819655937007791898410907413152646633109577669649414143398,289508496003156277411066415906961460816419770935922758757804221515186788285864,3050356800613450082207563693482,301049538270257990450396587,85078462147038647871397888329136258497,28272977366043551969117788719651508083041047309789487100975440237865909718,212686865038518680231668419382079176151,100622078302701645851987728954036064917124109780065066396272403597639514284831082199007448027662040536,305894982618669680356900313,309522350427393520863952346,1742414544708474623538532827010640441785820,3451291181573496496695872031009640992539538628733251153269638084607454,2535592586705766480248910167519,3451282952444581081876479830031031303106062963261868561053546932256229,421299188530832643557812557079248806768349433367976338248426241531,309522645665364093011082748,127329866736471703225602221711016501717866637648443691507553086849585747698340057213484543]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 425096627664395614507720702106488618061511493488062189987466953934435168936994330913351263081612556053594088220272583815687784108456797545926548966956229312734149283169752225143108598501417842090798853927374388572365404555752934838474930121178995213645496988755286989213640537053568067932374497205190993733439959293490480440259513671480691823109341400862474153447190325544119154902827295372177628118975710396784353715777124382188235639470623510874339618609496977501620052300674129032289106808312563491027073526789743763516432748181481993766953676374085358986325152316475704706256264409715698430676655541785040339618549225531236394042893852296906467049247133295355594831112065253467112358848324720663614069348210599757821425274668840430263547186051780925924955812428750463583635692732760398592092839547266682598964766705537710417376524747411638552781390428408921650253859568803769178073220502637790466856867665680972218213203337319646017836381201536093362762590050558521137901427916867608064044558246029531538890672774951737844149359165818399811300564733795785636488763650934287253113468225140097179900127445617918411814699254830795140206404427203837504753928374215661385037902313505857724415979998360472854322462966777911124200882122787065022716425174525323314509651292296036905158062167245672772932045243946132176062209624506630001279942976289729402501406531875685563398963960031883146919110789565651620978954930043634045461030706981809538417740291767571780203065351839583897462416054383043963229173039358764231069887675588326363613674196053715882512018930815370634280467075173056090211630234708974991813694929032806933766200628881736162206416784085986868530576440514090591623807104907826539551430100710812713922466031904914776643042394004950902241866394289286828289997893024552814502870012162896048349634128326095981014163113199974843231903058027279670308286764735521278258016687253459698394989968732453653939579298035519719247558103917121965791616056295162967689099513865522915900355875104340985165895606451436043572124498379688280317487476648204168306563942522649485386325252757311032345532895067600639844795852655320673342765179191285640273525225585900161946382737555513047387266713473483866374743628655626148207777592776790716299239901991955899252554717651900077861771085386133372324997842024942871415933877997632043126944903933226784190990090913065475152696541681469781056713062723008701282491695080265460563976433131500549781772775436977726617702691451553409849890208266306162262859453378077079130904922522660868020229134243775160615095643104459758637212601626430729097270262034306469002978281029494191117057881661562905066751054998069343183007103259352133788630226611871067800208112439047390325704017263649380352856800068893751912068991135491627958465213365710041922037476531870230490575414272009490072873055924690442186335937671457305335910188003751416041008)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2436557382677474330521583992326,696965418741909699177749746122857915629094,33059411797997385596463,1742413214993681201094686432864025606897276,3451282952443771846406670980621778743545987452774046907603148113624701,1043088755103505695152933647260865158497268711849840450357007164085790686978519970337648459393,24339891873029890508270741239021187,231611678186750523074515354574420316743857223150898412988477176909772668976772,309520579431856258723266182,127329866647522571196136980963036323528859676742835247692700320584259564506297951872532106,15543241093599986824708530806962200052669973357439016240800162677132562788575953731214,3451282950234771509901000859170113886324074985614370108688609439563407,3451282950234771509901000859170113886323936336329970146097820737650320,3451282950234771509901000859170113886892071586199445427938925212515985,3451282950234771509901000859170113886323975950411227278266617509625490,3451282950234771509901000859170113886324035371533112976519812667588243,3451282950234771509901000859170113886324114599695627240857406211538580,3451287890565313689399789023280724161116298696637497299993216135642773,28272909928323248209108999038321572956767227930344992963785567473798758038,34683500108955326234263,34683752310534458982040,34093276356190658510489,30256281531265033846426,34093528557769791258267,32322316867520503627420,304667606884077729664646814,3451282951440391968683864331953045043924442757005047791881294896348831,3451282952444728246345733254166771353179360294426180125186112955006624,309522645737445873887755937,37783489987423336545954,309522645737445874961628835,308310325320554326405627557,3451287890564381854283787721071277874114411450760535710371792141860518,301058836402119036642311847,379611415068972046080720552,309522350535453520957980329,2535602256636457764010720935594,3451282952443771852393712571768616658939359986129868684214087443201707,2971192714266678324347779595948,4090307440055771812398194146989,2337507670063300966395765472942,3486192698523052831414101720751,15543196618580996460098678045669428533478148227933394404425796490167527202864306765488,25962742157029449979542806043868849,231612341010570328590235385050596941159917080120158632289746943153526102998706,9168649467737186072363105460240051,10304612958345951031786379854626484,253908023169185268706937721962045554357,77100497796108037216498384104569224886,1715311621939973530932598653565202749610025167014851051433373289293703737661670069486291304123,308311653486127635640925886,301058836456188620181388991,36749751664174276329153,231611678348467419155410774012212290127522200639088117235740683409007110438598,39881383658228796870613430416479370951,301057655846588686485733064,231611677971066013223638272598956928313332005153559630257118927860633877528271,231611678146310603073789394882419392732588621973340549804578871614884386094801,55317572552403808944596653113714839811018699672556418174409596109498423249506190123456925749677027968029735141083,1897367392490846156961954057956478837917856139138759007502748000845959440452468444,421299187329245390578409809495377290876895618804967109983424397024,3451292827079255306379305340498005392415131402273117819458552010292980,26043228021892487421968038851886863,696973394109864600422990007352034413657874,231611678051908005816753733276623377096012076431516912315652124453244918218555,353934872534008014676581393674984055914300,28272963879483378443130956701793576351775801312734979234221213370006028094,15543196595055648055332178496174020177060525148648585580670320131239091869168694116209,231611677620542276722306131899934173119698151453344515246813490360090910179192,231611677620542276722306131901030433326408047861535553849677036968776162656121,1897362867705860311357716725036005783144645980252176917670628333682055864969510810,1897368297116772446839497805905553594899031004027257233545473745113816279804723134,1897362868478909795760307230145933225638564437591584530334210781040192323933093883,15543196602295524786104652251833365515682087716184584780683737876774242278602441670655]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 21976442481862366016190055044804276420987469029291678420305910991455338438572456844638141508171909792281265031278373471508910360166396132830151771273565129676836390764302168721391886894186704216454707128940442961112376584893961814958181308548181885493766189367028214545186195737369562934927521032098479757601593917463333244770670144016783664801820951234572004109437998702547661274033394107645962757130517094386992915379212569262213944904678443352258394131111048023444758704911631607326344762345751179299976530778281016896692538928817637845528871639479610374780599003980956438996141461967870047699715983908655559977172187217117360141263851185206886985954245503372500018933695247493969163865914123214829910816452682610695219536069104747451496808086209399448386987894796394727285140980326469704894700884687160034493101580005508566469627874455097026605560904401999341478332684104483671528078821505297924711988301779225800977897367212205631020093631324654600870051057708413630306989367035019146070604200718707525022171585916138417923710731733055324672316123416481894133907228759669039138792923387549513404560051008307446415767721466728878192734370504504589540470049746743464830623607576456277874211382160437786513301776694967382610201642534212643841086258200939989050115995483231914038310858418083923217114456036522628374507574337295467034044699718332672178710973525204914204444512415504700720645503431852704970712800490595609042229328603041802933995273642006156464702005846165234311061761401192003732463897874119667361004698402892306152148733682096622985662246684706502968480979711620380260368176372447062150443727769654586648913590144461933064751429850450491570235288418035517200371565566468639909088008714557165117816559566605372672838799560069211432718997014908647483662872788784357373069578177231809669698557631607148035773275599146590254940039067762210653210126698234404664774666691944494046264134096674319099714940743201089665782598035001161263342426495528659696882663074341500787299759347747693807133389143707215791726358558643297638950882876974582006656873072430371781035585699065323632460669833776704920969469248490065954443805719039487621709198260556256578000923456810783225119969840715460885755535557582069307351468941206515433365484806043222431547547122794052847228598099145578850725221327784212539973904577455193499596805631586908656740584197491269583221830081616937066924091693487533666117207745332039926782256309930005437104132947229023009272094330109329928566283105506054315876405211549286808093946335673942855526121504740636699053856757408019269423195357376142485488526989571503320901521427908466529719361598439413385170763524078941727613551153505430378195104965067485862185815696732277598140675088191116328164855999361798500240655325006953638208691434708926645767092455253496186492711140262259746262744011665937641962219135095377965229611716475097771145331292295399590065748647834006679418089763085421514760217280418999391021127213838936508807470736419552575011409687384004714041452807963724292709936651855104622034442202591387198824992230613608982857768590666784032865616030198016790062825512879145611223888707291118183398943195648360680)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [10304305949216208257478206214160415,10304583255039596334212659381977328,28272909865788852138953385241825004068165044904972601788290653926852575508,3451292827882920487938031312042866941883869232387535456585924817633643,5174360963117194438887455758878790776087789936,15543196574248815254807607971965097445374357032714553474864428439502124228983789633929,7870416797987819178001300456391054,3451292827078053817901914230596660131718346290979951940490423572545935,1257849847316485728441354600850,28272909865788852138953385241824987731952976708356523800501883081417736677,8544979007732808852308665223113663549792279735307436113847115344238167587203692069762878002872831]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 14382382858662358496497340407558535791864272254668608691784429476375779318219177436960002312963253088213032015874225084016377675515265229561481056226490952780616185718196612191254686549088120766055976417112393225319741463733410399696790182784366215255981321518214621799934696542279609933329919170030000831733615732485150396489406765749588066290595984808393026490067802142788306379825544523778006183405705573368780449948357532798824275489470115875656411772217435298295673661800934296299516333477951033806287996517461740159168181907045121462506098660950577737287194123469115473677956978945507490216817117508962663536367258331954203065862191633823955757480938969177074395387195770856220652546880414079957738807140978134637588333968930942973799039152827159897992701529929251686342414680885627718497109350831018060756249757471153067578854041348346814463645850101584477903419474117829797543794016158921700496924117313907865966114731215539100780601615682125065142409366249043162554273552821540656150730871495742942261445558759522391970962885928563152596326362885140792996598864361515885302069984774533088079815737703433152206068678202132041374555380180695465775915962527781242265570268497975053479657800333552549148509242896777686423790702197705364414974282961981298915070989930980860022842507342919092348549958990000919063139816932695139505685515208636763898186322424216255222132009323600987364329417790820441639988979041175477011671214004099038220463800057858097773697165130000381516403534648958451396528075789892947158248408188349977717473423744658281707386144236363694645504948485343511497139458643025274590289895072136143674310188661094425218803904186382695463376949455083090291647613314252068339022657012278185304137706238008779437741479376949191515521337410472090876600546710029324665770102162679643665094132092483211941615198083372615142395370342946273111714793110484820556743175303379618066848973040142413297548776727748507377138847353366919541213601673243550991425757752873471445818525132970205853232093883602438907885813179511519865564221471943001226759136596393878512575019392127783601875339979695746186604223975421068625391802511467594040997022605040718191932811242672810128266261288776937292964692335732006792982750432269760934658679602007081700332161738510385898551317912404294188747101655928921668589351252414277807957016174570694956377498547488880172871666180224929645606513688836798279258208279230037442342865267515792528316405813919321866834216546496600748731770802569922908793724360267354431990626943133602628808867044947311828785731641478330609154996994054660456589679099521308645583700678227222566246830026505432862770667995949911943797801122633703479326119722736002535937129629449907246485294815827519691765079072766928041428581989671540100981451502928543335510745041289313550082335281469776470329772266970809040)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [25962603507745050016952017342153251,3451282942601178239618333159402464322261249612642148640762616553062965,421300393930426491443104759027296094110379668758561030224263168566,308312833212951669333344823,309521759861331986184192568,33832178438796863478068328027963961,19489294688002412224991761384655939301844053573602499397540553997267243218950524027463,3783299521305122719464814527049,309521760131561158234915403,1524632500164478726214872552871754740679245,3451282950234771509901000859170113888271275439247759016767338299966032,309520579377813059704210002,421299188677877386597106545252240039852376552807978735765554119253,421299188677877386597106545252240039852376552807978735765554119255,28272977366043551061868455174747649692044257746511478174892907891807666776,28272963879486593422706060958857772316607338897298017936152789504544916076,35450820520058936790504524441814188854555759209973937343464552014776418927,15543196618580333771169121874452349950676024398480360790755066999851293333007253815926,309521760077504773130830455,23041778044314926414897535674630776,3451282951038338623717732826842786574576180509908402609983953860215417,28272909928323851154154597313634005480772650703236261445141519504627384954,28272963879487196122573324783100763311561544596655572147244549320544797310,28272909901992362954220846547728439512729070428763316595336955355171046015,1043088257841014756192679630031180104191386728216798089785023012358731833235979501130115629698,43204940484966876809023267388385051269,3169280050826692269940902642311,309522350283216752083878536,28272909946428418727878225868444408329068568614899032603131406572323783306,3451282952444777241305710663804901173472679235348874969486720135774949,28272963879485789757524502232886227465692748840757181331457290468626187074,231612340956637261577087134509955272885601852928341336216735570117384257586044,309522645683363088961094526,231611678173288654710444446760379286587306459295404451872394561951894761915263,28272909928325458165782588969889098804723940377359955186749128912013280128,3451282942601178239618333159386130769135743097393523630414573758858114,25962128094038380723412692691305347,231611678186768628847807562826946393909444936892975529842365720124071756088196,28272909934907074758648035627769991736070391430409667640631327886341489541,231612120100754172514701499127115225627346348472689672913874931209006364771222,231612120100754169099958155076760890100676902247719142554193569420571589755801,372734060196490990611938327471396548090202672429646527769727716903720078558163,212574448334330271924503112847677046055173362298241443637270354497749855591791787726193304311927512470067504163006654136416224241,1897368297558592133451289317670620069573612661970153763802758379877930320974857215]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 99180887398236242113666039799170731789141927879810344165675604058468501500089495104333062623063939037340066796916087921729634993400908654536471621778632506602884947515616035943829786763289290549552677160859554422216832040625469974889248974454670271089127091851023701008969724735200483317749561424149086775970136336813808216083246160284286343020562418857364291776844980996774027025248750716174844462793653782671762151195897215981984562709959002196054560102017201428152130552905883605524888395976839885385719986656569752220804921755870648005563553182979144639170731025276786708117151316761402145718710978720786458094684261159959661598032682227665046150810306254903608703153201114178226102478113147609291606178731467032207703797490137309825071636640673470139268553631575790753255963548579198075450255418932062931736208477148298632735791597401957598277149344150681930835049670313706765755118355713867274941659121491038967321436311616861831581358116009128320612568881762914504675611752290850196146260174640717218696409334973514097051167300251733019838763096886347373126939650029678041578220614446669980820979774263480990418043301999527219551772137070409835454498038283932679654637508875875413315852912014618526156374667029639575175026018352305048511696280941930578106402237340804035474492753934471022755751598874683089037948777605680937030511854643676168073425550307747252757836160548973837046862248031917527990866408313169365883736359001385571582987923683931676533325412088211760354220653898865107901813176858666112707835056452488493734444437801945054450740864094969690331994030754244684083930215471397136806908788395889237745015806573161180810608125130000804414289835010602450105698597898456647230855204461067579897718140559730647758710493732311671479997302111690495599398253989069678225673179219506843626035154371900682599998275198622082714971736364093288489939775056920477045516035127954650043771937794390363345167270203899349230846000684299338754134414480690498005257006964198640234943855314821422652830487942660907222711363315261554001918839104548760908351818641254508831949453683302844812180320893891481253953551441531484878280903613650306227196656529575466911704503207349098459234045257577476466414940259672674019678263738016230001728431624458962859518505007202387169360466470939302407938240010977072674715782390819378756847668135190137167658147911683004289405690901479746767302638445290436385830262144127859192603987596922168307506771666662819386566595353296724300292138143863669043744943208483428963988116013034151914385882497942873766963696509458402385276419926446091708617114960988421451397813829680778102136925993687118615777617678587460711897593819648628032157553491463110087656640611247404223139319014155902110321810856961960501766199617712332856270436716902788513064074169426619343065030656098776490861843542617918944382998903244833450880431591469755819533187613415072690218733784802847014444308762991618584702052491346092054314790619335287624820526655386354768)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3451289536069576705608182383459778362901798591221857283023763713999891,3109815400085126236027799717070,3451289536068939175489829876040458437298404202463870059502930655724832,3451289536069454105964913112351109695139626566487167783893989025826081,3451289536069748407966483372196034450315239991836089674725977016419627,421299187329245390578409809493383124364664586273682661258589652268,3451282950234845108597982014133274383183483640326891831564751137064238,308312981543599166561535279,297428516934256602317964593,3451282946618621435967831231782153528546293044293691198324698629457203,2773112635984218767575747282229,309522645467177112707253558,308310325320554326405727543,3451282950837741117332104971376004146921779013038920376400107549934905,1897362869031346128745509854893596310057464610757784716687715964208113062368953660,3451282950234845045740258004949154430637370347757847801896453375182141,231611678348552994231629719734279204040505154652895623209926674019560792704319,138255939232536870584416698647663920449,3451282950837373252551417795612189015662718118813689936258990521369923,35421946477810069816649,1897362869031346125454300682231121660767874925669304837148320921644035320501421386,10170054532737188130000475092076526348414895435,275668145761621463546250572,1372178029283939574447854930033755758609744,28272909946428418997675264561616299965972597526606449325243689354616816978,309522645683349901532939603,17525953113524102995263365086463316,28272909956300441097997681899989208218081089230355496636000424236109710683,231611678267648463626097807225250576010403903565827331576025590571666234066274,28272909954654334453840353819672609057608877962184172388428900584934786405,3451282946819488691500205060842738695150074145504526926506326422898024,297423793991242603572086121,2535609510633466722034417911148,3451282950235041279999834260921900957527545029514185527193790030202221,1897368297227308282478876374870403167955054799674223471354310680364183788435981683,1897362865497058814533846800496280339744405230454306250965356148259620147273057652,1897362867926904948640093180965735841316090741127758569301862484483971422293509495,231611678254181660556675190005138400143874883881835880758155659475071529829752,8194737280030591702492266353411449,28272990839430045593770751368808690593995585206330674081868075050478781827,28272909944773874408442242631098538817460860267334743466650339334689834454,421299187329245390578409809508669570914044267261922591659785111000,231612341010570329393042357133085717289867064335367940594503691243518530864602,15543196617671290457532259635899586669833120049058319121871058555487617954019736995306,15543196617671290457532259635899586669833120049051672089109581056915175994417300293103,703364340148037949047946616623520546937541039607768007267356291182504601255380410137665277303587966207487]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1234046247610096023829172203062764325544990562799619898201346494315172827830159064360475595371774021204790543729254217391077198265009183484640664964765215917727724780349041071959389842376643703437138409993476810342002847218313010009656956717284723713180951565854454211135342312177109505843412502802211331883947453699366931539053571528383347171642867816649972980978339243212009002527186903714858294858678554006483615241698305413303433440014636511727593231827766627361303444620297276238500395999947841200027839119567179543303700318760403486659816092252874108569766629600357153488752779081298254726895190701228737090827581527168948868905100901871842835760774778656382584452348091890602630814200986599431057685490803080629438682971961055842496984750795101667809695718196791149541955069388027199446011895450920456620997964684111279019959435207205790873666212106615580455110709068705130928467809917714958784641881834855373075681399040764020869698884022845527474202122109663553596246652880697078906135592818670065559561661963701413613046073741327015126104914324593774681936093657054747980781028657525843615370827707930374690502082400885911039003679838369243100562880354986229824363666954869120396116257999577306815177509510448524908983995642035247510064485044166973005074484728932509751346061235744359091962248512090175773834947518806445468628276849419168455329351403406080966724667855758064537329516247615860099071757525199290794880260273512017454949478172413809599419687583767635115137518366489964523181113223567099790049679443973249196123891546863683174546666674847742172990967824788577462621142610700117428573341794878047534956376029512821312418386816465209514810049360785022489063842774584943133984646738947244548769755374226061560549432859934027640939752713361103569515860819850976569411142009782442131456577837522883641239603305414871907175531890099896021241335157084819581257214571752772187606598589574031022517304215645540175580930203326180816243103649003129040128529723978554704056136960161981198505689838476878924428252294119585337452052631846914357222193412228254722845584854115209585015460468275823247753822784927866563450369452349549874651431960269548310966963943422386113988804800476401798786620154012763162296765708128698745714089600268091294842536196605648541610992102048614780526180386697800272608093438318288624717224937949308994772297422238214295839867346727034410471837757940084355651192315251460056206723902243540089348326127426788356731638342498917562235586322858896579146950203036034008154877185358250135680669957116953007880041036368171137217348621660768723154649253320602604474725112751284928107269277747692482476221289193146964633402695494285434341702781150858779036565477040862121359455130962664118688229073773717125708560890908238273315107687641353529861485483451966698328839648222699478141254720610385323241718334362139329638915542109796325286491224869211994197460561911601776056791286311361078919559580101857786505341001443122961889795780893619301071518971769369270957042193)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [127329866336246294567383924506338053752583560168871369321130226468844796963588689204528644,28272990846016884637188352508255193210502010714069184153383742882379122181,1897362869031346115580067325535221356281994102206754721498746817739479733228193300,309521760131495187268290079,231611677620542276722306131899934173119660268049816453071402323379927894640275,421299188506213939315710106955446881316018997293722006004559693599,28272909931617471003668526520095784989197746364963828100748280587671750432,127330109592318028882305818218194863101767792942264368818810153357430055704920147786385187,127330231038771091405444628496721989952911690345669254026229006577155526328898145951336232,15543196623101805392993357468010260720561126531378546451215397769356959951718611601198,1897362867263905879312231130079577840487323746281222210661511916760229227950688047,3451282942601178239618333159473243055148633039275153231265803736631089,231612230528615082401239725490429780204164226143824239713995389089490108598066,296221952586148968490288948,231612230569148796965251064894199238831740000654150342863978826135996518549345,3451282952444581016025600467593222177080659175752209828127287670654830,3451289536070140762742809278788044304927948919822467563005454194755443,494465713738426164500842362,1897365583239681013068782094398071863080140060463236345939634130862894817506936728,231612009672812623866490069789950916166395169725589386828351369825773838845901,28272909946426007683281719030523676066002181262415929783936624579744548814,231612009672812622259355866101729806850563208964951544730645177435341502466041,51428197183692208149955867845500204558103588400714865628334079]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1243123090352332112512298545133804527809906156580924675141496844073951147407146225928247610722646605247613128847479681900192094862979535902824484722967598843198282898339777646495951829070656939467498411364611414676440825917544178328226015751070115583212474801403493120668325164669547631772070796617898336750894669938405009553979539657164489020968624474505448386568746199670953142607446527037361301352094034241803739833568723245178238105626050942497137626491023893181961222365572485428996390641650473335048583039524483626763394392561504674697063187572087256832066349732574389548498081353966678755468219173410492009556135023021211585170131077473995787155642923578059825027769942348456144744678380674030388796103534658622753370261928505056182770900236974574736584808624921140452819746134720309564800005586116232346615708089309135306006226183334612171207932447730585430530959486620957756277296091930811098329245961764005324264267877163461975348146938468888421363855856648251489109744641471160744461858005467109865999202667644534276615688814808733447806469598511751071648278106251087646909856238269074560799505433368155202137154159364613235354427932988106375434543161809534965254359314600631521666868424786895028454955107733446838888449598617602743749576818144423825555028125068039424574256613794606730130567973476617416081382126816172013435442793168875769679756987677853312765555470746601544154922015125741541868020485044011913880254207294118574636619641938375886098642124586513767374752211855889038382366421142285114516593035221969092027980147517473072352226857117985869844871342193138126333828315077227788870439324392356152262684487859662648289541304716398456770654729476461419523277560118090477222044909994497285705405274871582174067772196608149814604179772789224599355006188420254641253728602045762700383227936749448160096915379913808205236468423128183109646735785612492181342456918084002041020264369626131071404431333321222437801910532003869098262945614657871600762247903673137398949446059020014342188072741074801980965296558926887537818085424183737919492747583238322066692501840001366224522058614606895651796228824893908853034761061043436675284040382132380829372902542419862565899361956508384808270010782384205049619179606694796605681156268405576808453040744018405503638419827934233744950052373547370348302950466535054298780503301162631808858696024077252986357233938425042677722387267889152355433343438762412663028008791584923880360360695902673865255879610967270136865751172603712175483524224360897534869868297441163275256485663129118018187286343528821416477999274866169375468067810862395330534019511848812644909050800203334486386450709397395075498878573895344790519633352183210398929366593963512197639424852071346053622111529093775510205727862117029151467056518234731575821722119272094403002851572096441417953007101977044766688993225202052678018185742217865925105012532635651097898684723122988119545388805608100696143530061370083354089439359463944)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [25962128094038380723412692422674567,25680714168521618999433,421299187329245390578409809493383124364664586273682661258589653134,13738413391748022956725651667052317012615022736,10170087268304035798912692498633393576445659282,275659882142562040134191252,2535602259293131190784249088150,15543233679285453564432811973836885734011438961643771512954086290331724069608688109724,25477222261018951406507235310749854,3451287890564381854283787721071277874114411494282455512308801136937240,28272950399503416150292789011015995465674012776119931382889649367323429172,3451287890565264583688678770707933141319343557176756605169645313247541,28272950399510848336833188863423803816360251677913644938018614948622420285,1897362868810288019716720523413877090991795734070176402001583822256669787786496321,308312834077754950122195267,1897368297448164111272113470261600544214855478251185120436469653058017405117974883,231612340997090345614271663850293035182477475372142201242975235980053483145608,1897368297116839909243575374491856012055501979919135587607267489086391115014130063,231611678348529956565102823684589524244463958063105952794868315294303582603664,1897362868810382405861342343880973080575191137246000332900738935506699332415834513,1897362867264296798538904814356600512206085530925989949255638755061205230299302291,1897362863950959789774681011352395542730884260162169511131320652314193942987852182,231611678119357242643178491793793300375987166087049406879978315695596501911962,1897368297116624228017300616342274217394270639480523091248823038814872387913173405,127330231009125597382384920748898867155594507313863739899527187045773700001004961622051234,231611677620542276722330660815727818371830107132523213582152560889482856810923,127329866336246294567397409421007169645551130551884751751690319353107599488993204556974513,2287990063768978781201242540466,28272909893765844503892478205875807318937816503240556255905981326043302323,286549955661304589926713780,28272909893765643832808348415222792670446791835405099503123863077877893557,37192905966452840253878,28272909943136807305708360509031802528984184894520260006667336110182418871,281713662087026933195393464,231611678240700038704822590092516071004578390182529572761504513197508966402489,28272909939844792923019024357041570316818950289258956191895795014602508730,28272909865788852138953385242494080869297885899185972334894114058592504251,3451282950837741051481225608938195017894231966470704678877133246745020,3451282950836833802147680705079812663520550278908001158799847743998397,28272990839432857735348204601790889031644865941023239331775016792088299966,28272990839432858691637395454403190877478660504165948292383324806625282495,28272909933263177335494598480894437468109585481596490741735168979506219456,3451289536068939175489829876040458435026655484611111575514452222462401,28272963879485789757446678732110774899857796707561001325262746094930938306,421299188138415009507896780949443594799944793225224616680495172035,28272909865788852138953385242494113536406814150584235729588198372048554436,1897366487865256854905243858459230489206063766075697124678275924272387607449487813,1897362869031184367419198924711492770629584502096478079528980168813184755660933574,231611678240693456084114150287847666562510604550369147927351418531524775954887,1897368297227308297293439636113912241314453324464386666309827435629728982409071048,37487819466748268169673,25680894418060366629322,28272990839430849062792880863991079406303182928561693938818759399631145419,28272909954654334527400139781235268812295875108457116251525524090640058828,28272990846016884637188352508255193214489694414207335548051564736526862797,1897362867374225977782800649917040198762504692774797923500673380937362990477265358,28272909865789253922513287860091148919009537418130478075411280720041003471,3451289536068939175489829876040467077604895414895869680684886809037264,1263255766827695813455123735332400299166161,28272963881133704721834273259679057025553658956447520495387000147532499410,28272909929971765579091788104111755234105109486647573374910907449938463187,28272909939842583383208168245412700118941981190680488162779343674453969364,28272963879485789487727463539714335828788719929106585008364660590616955349,1043088257841014756191354440811055668740848264613905120819214504236587333406496647154762697174,28272909943136807379268146470594467730184842197735100820366813974995323351,127330231038771091184453939082864125207889403843351494760473140134304466390417281064552920,3451282950837373252551417795612189014607715892266636181487809182222809,28272963879487195435916546886934326376951756274359057246485090759659669978,1897362865828234792810303438809411895360349525194339598946791081517548158390815195,28272990839423416876252481011538538874193622404230320588991221939951290844,28272990846016884637188352508255193203855870447928008564821108254284106209,231611678348552993628905254718300331380657145602785606425722090743775267572196,231612340956556631050260324446524111887143276146637149874125978922776049666559]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3521936410954150307557197967327758513048208384867989642289783033930775459806355176492635820160374851743360992576664350408307772476915509952951921243059895630253256858103657089091300585521619523767683449576059220132587005575397980850598425472758378919204377585643187522364752352860079922513927657292413405913348855137893009897417637638181756973309750688093583934841087824406698124537309127603825838200457645668303083925532656862587432675183175723112222448355542616894887373295150854214877520799389246444746120692404699132606902730260940746753433724523014130433167609853143469288935541940351428927572703340180928118871664523815148532639699812875097082964405740755923380915179878672924026749043559863741309429297234988876513333841547786560201816670336557778819631810842504027614542180671820791553799404155606362896811658879277220918096364156157982317191444712598189290196188632093194713876345754574003405302110205145948097607909098071678423350947482283515935120319136959839139987995203204294013436703768965021359135892630768645673263751072536444997318956495390650031988176310179251306230539034696925893863269369407546478013258435202779467424097483387103416392377294888336132988581597204473362159976166507630275838005334592341101075745239105729233631291940033995194284394620760973043777076239191656375281046465150193088498082955044196753017630849487724875944292059227456061668045132744752628124222173545530488384531319047327388330901402047669042945458381592873806188508518548882989422545173770568066688021723108129802873323253816052826149211194086331667978329888732139543341934440915467820905631459755482578057415542161521791122072966314775822679743459364128857051631386157149864527608885796553308180608107884128151311883289577796857291676495340088612570975065444242345113628867323499657619387261590325274927422187149909090418272662769072473377181245283675656915081483043115616939122407805556274666242662407209572324921927008553880206468093934530032725886616667322417050191677433159413588975358558210935047695153833551558171298839857908523346143812849987898925125181047778382691257319434530594682128926532776610975836632306203175269636828870988946493068500938454459784492658435335772036003451941641867550933319204041739322103828855198539778922590133817642120820521691979052779813225358633931498365003776333897318924394920384609653893266538303753548681298410969293906780939299144986126709949117826348169894483325489405054182847931823748329311834897982096002724147143809660268111498716095451484379561268166885846393206346438518777590940664898949189152899430090157563996130973707311756182778523892585387940453035226332798052065641590777034090497543947666750983923313655407318708607300526697642324508789072954985158601402597654686202118891348648320753863342433440119305631850713007398484290877290769548272854868676760473969592004732650455624648195776375516476528251026084742453123248859285363523695780610986998673764222533348468783877904772733568191589137686807117601077468460717854135960184632015224137905993341258491457345020819490440857041395292619543581200628898583380652274196729079673134781)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [127330231009123792990399725442378947987178263944269564448279863248703042827924669465545256,421299187819655937007791898410907413152686527661624952412179450420,28272990846016885176638756245345725586854152594692493618117602698463201869,421300393930426491443104759030618352803457812374003589984912591444,28272963879484182770362562434126789470298350676148585246469311392220367449,28272909928318828835230182209548917791890649248279225660172950308410804827,36750094003724708792930,1897362867153370094685502608722122262827543864114959702549666390474142901429258851,8544962683097330852626506625482104291878355771742936297825794085888108997490040438750275111635556,1043089252669612784410800851923235652174500588357934477456412586614937546019335236161891125863,28272909951363324824267466652170972434624409779431343212977016098750646890,2079954714274128687559286910703878406130290,28272990846016885912236616591812415580654653845995641711180005614933690998,127330231023949703762158293246476491967056897734767175659243111421591408242355623907215994,696965421338087839006106409514704732932731,549939509884731430982042440486895825734308,1897362869030752944090615459662875341230242247486954557013885852950984216091216641,421300193063170959069320316285356566472111643850093013793002933109,15543241090886109733195767837686360951954176242581452911598009299995109340325423795067,127330231016539009056997263041926369216722643538218427104276669699232354177653549176900487,212690597546616853208713669423515323272,231612120100713030883423358328585662542877183532640044553299880472288567413642,231611678065387979150329053173956706217224754283635969057214382867896383490977,1897368297337736237195980933660719822248981059136957684517286461811573296066382755,28272909954654334527465990660597706621424902655503684467223047064943250341,855668350582354499815039592162564911118002122131449270169586362865982048118004235291283171638899890080684,19489294688002412224991761384655939301843562761203494535377207882752061291926188379067,28272990839423416876252481011538522519369035367078648567186878108183481278,10304583298561663656052465455254472,170161874024131263357994013754322799564,28272990839423416876252481011538522519367737292868851006334120362278570963,15543196621293879592305944630668218285920147538348798018136882787613393811062177844181,127330231038771997024979790639711648649034728048600780161943754223328325250475467245276118,1043086265026529645096009109555921336341164524902279203883889362715516025927489636063251450841,8544974933663284786264792840908946305390351084981403926762501689461896147792488881618880499207167]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 11459450310640134461632264829970899477662854909624521908912340087143665059314325615971205351014247987228497233603117946591677709913968142910115920094148979711716659305710258738477298203589850738089555353457599811519945444220036056085862341043489425946472329502216763186818896145284832907141789171526926349439544786220467872154807708012614865070050989448076043960777016668104412120055360010284818847225155605983596906571786572849936854478355435254971243355968727650492855633011780102421028731462068644380623489686638265136349986127121844546133769834209460561971172523303909158757266534913332235829810919548122091988755174736294505390155456144573657939896590712389423300502406070506738145908540608130538966284623791186774212866709966462667668027141117266921789583889335665860968038580795672865891685383746435554014272016158393133319186970700584953447087119375679766254735388690006382306757062191961439887005166129390445158253383702824629560783525132656935830980749783585461232280778511222781723275160342551090757132615073139195206294784085199725934992836406663192174931854098636622380411517771879679625111496154241475682870573056797747623213736607210360386743943979140346258227650294073460406709012977578748993154182722725046960798936647013771262902099163442114261972563264971708077749276005109139107970163152395327112527192294661661124121343095112436802950778787904506692603762331989937666002436660451409569229255843408765695254555566020974645178360346376803276972629319927812792435046358096021534509780806255238352420347081131018508556545108222740546560849680686809304602405109361393868223594727731423187034270404326146866903284498232413858430276095910870025817103067137188278922245172715886255035128687956515975245821143854853790577564450558900521771368191258567279950937515404671334368837872834688596964275367018832888759604339022869216060723637742220513166682035021365636741052326352167165390024912496165052584133944312435641925021637734358862430410009531470057969702459205642330882792336618596844434736006132733591700889140797702439425219064296223651859454881178329081331722657512992986296226939832503959095113362748795681833744312809445080009553434688496154826086496549196003454947013599949010505220193459820481959717745444019155182510482915368689921634494819428947071169779200151377276263592667117760073151511946963399904013311495474461935854982051403279828379085522644438525073446774416279219631769900422948373725348513934661658443908285712328130611720219159442311128806741635841964799605166288633268487887371573257777583162415174906012165551771673848747975867202283662943589700376020647600882025090946728647118755873710323660108432345623060292887198501661129931195682065058229146454182110361585736695871839489345880416977050254754691175266941813568271401206854005165993820161521502215016820964767627532819367948618080468235784902214399196302225539926358013431398557188318923470344430156419741093501915408006643975136466828761816503945742)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [421299187329245390578409809493380852615946733515198672780156390513,421299187329245390578409809493381258382981050320003658115498036532,15543241089978833037444387641648711756661865566981530411881180627580788059099834010949,127329866484463787514833648738250331463355861474316560737835247682955434425764574678404446,28272909865788852138953385242092596655722419618084615728249893949128232329,51428123453277025217091033887168490528800649437240143847017866,28272990839430849871962499793433438468975579601425010861844994945062981045,9979589328778716158645707792502207,35450820520058936790504524441814243299734466560129300851997283079701712366,421299188138415009507896780949443594799887972826204963776211373562,1043086265026529645096009109555920934067182101042838903538535132061787692269721714502796463611,11882470973575088862967404249677689558411954402635519540961466843704366918527360790364245933510143]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1676480569655237175345459342883735540266464720992010130877438163424241944889710799972212538024000571916610822447749039928783898170383072246931422823167207980757573338777613471956337739638368159310118318593740244479366703584216695597024291726528521177302643135836357765349805392799593695060208758650477202131506588577936572649937047579575646080145921327927670245563350132603894943273979165124605111087256190183625161064519584937362504055818067142659024625038862088611133874603576320659261959524221730007132418365076978926537222560633892823814984039279994363881393503582380115228983831078137972865545893371374916426451137345444257147619170154347482013975039498266367297785357632098796468769264056417925215854859390725554513479618518408600020034098467368359007982952226928799736919383978991241792045008986566707822401131189916038202309433969147001869180702818045728079407555901817499812766155380078587809294736450661207398923727461608890402455493495466522425194830546119699289118369696000675732340200735038804129345771558665541750075707980829693202233481028501348604587122881599686339854126001311474492329925893712104907328148164829223087450292358330963267000436250614673485899113954663618838345880722005954316825663234093100877112274308870692252103923507301310379727470884407914866584006409217809395825463528898797822266665058158911666586897332546387415951681967295052892329757383319579171882448779072695264448971612124156890759456464544519125511592439607354105569388126101352585496053290880923171732365623738197334687503027157037018786479409973465146605994155465237362337600689226537693797161656778514720242271703035542701172716530695469644801362985159181135889213806422696692997465455457590211495266743609167920709849336146434765507785960915076966287730872859377045798798878844344369038916958105522396544542895283407127480393915956299607648145641462320621212835665704701471409192042299362008642684646251959576070985523877663485713782964193671166860857667851401214353439251947332747419547827428147017284236650702164528845953097796075292870334778026457140224334424738527034293299709611579866663699346904521231285528908829092752646183672384377388918242734405316194313573280687252461383632410765705281395032166174651552654922565598905330997326299902969163722126624153551055132224654824638592335006515462124790077033277785303425979186396121195397575568898091071180331564295638828499730691589953972386620960078459734614883095963522306418756011514503681966197544986293059335476393883215074312403571060193282111107976453656252053029860122300589983153093084960861186282400817705254331336734788501377271612942150547009215789668263059178180230995274967024842342124325744975858177000494841906950102487330109056313827028044045816574807911660966095705313443333118815648187501246552906369695068593446720147299051276)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [279811661831567946107078723662437830353,153193528398830239164286764067566292714406416304615111217341083088626425525067958406270679,51428123453277025217091041197922467303524661223901621201587956,11419370061872261482379414326597053604181888761,1897368297558592052820762490860556638412701318339950995033542387638917670454087421,3451289536068939175489829876040470400674884878394477759817166684606377,3451289536068939175489829876040470401729887103732605694973718849048490,231612120100673533752219126534336519005973975071224209491368950460278924824494,28272963879476749725612686344523533522328656795100484234468114361310171114,231611677620542276722306131898836619578659096962044673882207985842624570249198,3451282953046373613003792333950001900264287340179036355417929054867441,3451282942601178239618333159369775944630192174941819410542747586580467,127329866721634934736905277092959255446689725671566650151647773457351176995469828039823353,19428586285120358191525528200067758224500563708691837655384943361323482083501420761087]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 40565787849755204431205409217105453079343866261582969507754613081202131782845969228395286848078780234104777322326306248031819111003212375394188188973679509933138713737070323791748330615638273217047273537333382775560603889295075014254046784655774084567734191339891431771780679340877901890486566833125655179835219022227544075805181645705969396298912409376912393464479886187202241195002386414179168177756964687653211501823149311107104183621458450151415436936723495247395379560596828077120913865048574239310224767184937902548056329090090665049141317517284501584797371141292199524770639501029735203184924343812205858133222196092673002741468517617074023293259043337758328908959719964825586398508518362625963686545951449134611416601150631201985605326864467260140360869921372595353383858689831941421216198025067422931312862243322821843118127549354546402496099078308949505397692951490420260177227988534598920126380322305879935012034569149987774935406502755200876655109864616140077685396868216369429072387957645706427778696078745769140050496331633835350610746016030613073252284047101102805802157714491230107405582029594747065531524491166818328811232990464513111206588728645513189665900290419157947539665561236650374584590239733399772699712514437450244496653331579489567426069290643685994028349917453472826321045615826167202461700119696922666651381252957650514219700547266092286773017421432515915056844666798925005137735978864206978607845240617163003491201144425899628374594199675405539543053239953305881835881634058780373745335332628917143597233697092958851880205384876950014036084735945433517291853898168163436816687601987564174110580859486633428416898376770106966647836458369879753593720323027862422470204140115843145994537516645866844882830366657175591488989275991967958779453253414396032584921524938461060741446080812214954133643068665834542088201278057169656719943083150668015375970092425264911288366870927331556725642134944329659991857133165946342483187592492177328145559336910418253926990094288856785113944636747101293045688274489806506288767190468324364289856424916997035851373011392857455327332770979443492917994404514596069277544369496286278056023225909205802565365239373888659193005201822840650752313658328267194105986780935130475768673263596743469346986116750693905045041104954442535523089192689474701593242231177102826402066195933188011466762192351641314004930077546294561099664068263489577788898622765339889015783937720332626302495168024008661320888109783919042378159665994882636321523266962102048801649877147583085342594473739865561964530498901926491205298676274265019923334352608733195123752058546796206824003677333714215955431413841126188004308809642961236168306203551592074640816529540866915707391044697832755733914141031741707598580375347738947771671257105342851263145072805427463928639611937147140076)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [51428221703602957360294906437999880835804194389318564219638055,51428123453277025217091041197922497085413112928056673160843658,421299187329245390578409809502023431143093614497347442541436260804,3451282942601178239618333159369795219734433109852236772115859825938935,70000534793192609450411327064774122609374822296002411085331598293782376257083881626813699791696876031]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 845856654560267222189737174203612584590652078470540629924569385193303999954040090096215173253508716044051690429362872382255948331861021105886945078825237009629251083856381918836552280357037622181790054717389415833953109939920752255378180063970241694686441435162081046035621792666775884921778953866085573343680022676403708426737011048806414900814097765453584615966680401674322948816872881714110206560210366957949809062423085892495138777099596106588135990151328899347481429029254384270696073155934661011666979420048869252050896589561763054934117072083107477142874229022846047536827814793503785723435987951552058247001829689558606175485729229096512766112883723525589123561151051335909631207912253223018794764627461936016565962927547781088669179918248508533110240756886745214142996376067806418264489805348526147097492988760534187613886602379919385329980865247875810719077878704368059313981647058593779874634511090415960229207753540582840036434688489548187114242070927215776936034850151716127675438911760227902395775176485068835339376273779526405174663647341512601429760920659908912651242243547036660184615876923445673863525521750565109319421374566434490516301515529326338158012547875884882818685505343628151486155864967418306001464919961020051907370663531123275883820646037584392036628815141958381556144842977518713274930861215757842604904220406161939810681644930547801297564832013893489667456227551579415046102232791162585351937996694862408234597190114690527540513336050523865497122165460580076312520263375556110365593888509965038189683448592890406279786129968641080927434284792108526390683511899871765043409948260007964385223484981397287918606077371261959535413145830579306042055216658454328487064771620375278794906495445715430158245871670174514406918860814695863479912328272589041028406643234458620856697545168969360395297244209857598669462227517624964499064672280980157362711734564230139440312260195952139808355140384162124368416667704785725362786068265138450142507645588566339116337200466750923267545179709446869083187171206039186716082235811614405901611077762929525867750149312479744540398716524446646227332461156377996674338825236721738837579857157844465245675310134471029914987725862875723888174863178381763030565435904723706654355117028888050214985361584577717907819162702789857398234800136643521001058784176295339036758155221596659986179173790433349713527262900709275099612178743432626391567316904636750681800584695020919327910651218494827581578363311921302764306213357865725340096992114344984977813599014982587736042610406953485950982517889585933027693386313589332275992670686224811177012234527472470815433101604200679198615724618108537298659185781170607288569080317339593846341165574632850180542424181317849677066333359124861537244776180127592201899981824557059824274367692410668)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [6277847101230105617320683739980769934512287747058302898781]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 94 s33 20992 (Replay.Compact.unpack 94 20992 259028651309759254733446652857006689504866424575588700045390415548793673864767385899269598366804192479687842101342397526555821585792654066913843597953358866619223677512031535099415893610762943544998141631577955023023196032865384118472132833483434838127516985285437585185362065649846332702285735911482876754996098839555173745417638057600708048127484751548423734774957380796667901079432929012193950719786082515391447069813278511210097260042493391512896933397626559147264241999165944982001036002812308900085)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207098926097491184183963791096301288039577546614023923957760 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21085
  rw [show get s34 21085 = 116696714934482728207098926097491184183963791096301288039577546614023923957760 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have bit12 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714934482728207098926097491184183963791096301288039577546614023923957760 : Nat).testBit i → i=29 ∨ i=53 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=124 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207098926097491184183963791096301288039577546614023923957760 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207098926097491184183963791096301288039577546614023923957760 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207098926097491184183963791096301288039577546614023923957760 : Nat).testBit i.val → i.val=29 ∨ i.val=53 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=124 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
