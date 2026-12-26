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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947)))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 117108257235091))) (.fork (.fork (leaf 117108257235077) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)))) (.fork (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 88520954912905)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 1269787) (leaf 17044376608787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 120407194820755) (leaf 8043618171440365453450)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129237069845)) (.fork (leaf 51129237069837) (leaf 18143888187405))) (.fork (.fork (leaf 51129505521685) (leaf 51129505521677)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 34636696870935) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 122608365592719)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280))) (.fork (.fork (leaf 23641983311875) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552483) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (.fork (leaf 125905692565637) (leaf 6641602578041397330052)) (.fork (leaf 8412526037914533249156) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 97318121824393)) (.fork (leaf 128104984289447) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 128104984289445)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204361715875)))) (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 26941055131685) (leaf 59926672416811)) (.fork (leaf 59926403964965) (.fork (leaf 33538393350181) (leaf 59926672416805)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 130304007577765) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026049810471) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))))) (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 131403519221927) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622125))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 132503030800529)))) (.fork (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 133602945163427) (leaf 133602945163411)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 105015777091763) (leaf 105015777091735)))) (.fork (.fork (.fork (leaf 101717107859607) (leaf 100617327796375)) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 136901614182553) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 35738222026805))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 33539064504365))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 33539064438813) (leaf 68723570860077))) (.fork (.fork (leaf 68723570860061) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 1564735))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (.fork (leaf 70922862583857) (leaf 96716463925156082222497824)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163)))) (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921869)) (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 59929625469003)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 63227757764691)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 1744981)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 119311441748167) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 48934106603545) (leaf 53332287332377)) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 1794139) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))))) (.fork (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371950412022486253726) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)) (.fork (leaf 123710025113761) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 57731139264581))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 1892455) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 57731273498665))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68727060930661)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 131407411994799) (leaf 140203773485231))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856716849) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192074449)) (.fork (leaf 132507192074417) (leaf 132507057856721))) (.fork (.fork (leaf 132507057856689) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (.fork (leaf 70926889492573) (leaf 114852675792889672658419772)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 140204578824415))) (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3326221))) (.fork (.fork (leaf 3326223) (leaf 3490067)) (.fork (leaf 3408153) (leaf 3424537))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3178789)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3277151)) (.fork (leaf 3408225) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3178861) (leaf 3408241)) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3473791) (leaf 3539327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 10603847710))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 139649252048936) (.fork (leaf 95669054717996) (leaf 11543371820)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 139649520484396)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))))) (.fork (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596)))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 139653278580836) (leaf 139654083887216)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 26 1 [27, 24, 30] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [30, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,81369497767950,151742536912911,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,433245435105301,433247582588950,433251877556247,59379265671194,340888606314523,340889143185436,393666775060509,94567933251614,367281180872735,376077273894944,376077810765857,499224186818594,19596021795,23354118180,27649085477,55572729895,57720213544,62015180841,53959954474,57720410155,62015377452,62015639597,57718050862,62013018159,195732667797553,230917039886386,230921334984755,459649822396468,477242008440885,442056560644150,477244156055607,512428528144440,512430675628089,477242006474810,512426378563643,28725579836,398961164933269543421546558,55572860991,58794086464,63089053761,55033827394,58794152003,63089119300,63089512517,63086891078,34536232497912903700552,178141553659977,204529834561610,169343313154123,239718501879884,459650896138317,486040249208910,521224621297743,459650894303312,486039175204945,450852653797458,521227842523219,486039173369940,521223545458773,21745864791,25503961177,29798928475,21206896733,56109797471,59867893857,64162861155,55570829413,477245766996070,490440443531367,477245765029992,490439904563305,204533591281770,208931637792875,490441517404268,486042931925101,552014705430638,490440978436207,481642737930352,552013629591665,34536448719079703908466,512434434576499,525629111111796,512434432610421,525628572143734,244120844341367,239722258862200,525630184984697,521231599505530,525629646016635,552017925083260,31947657341,33021399166,31410196607,31408623744,33021464705,31947067522,31946543235,31945494660,33020809349,33020285062,33019236487,26577834120,26576785545,22281818250,66311590027,67385331852,65774129293,65773605006,65772556431,67385397392,66311000209,66310475922,67384742036,67384217749,67383169174,60941766807,60940718232,302267762492004626020765849,274909317206170,274909316681883,274909315633308,257312835670173,257312834621598,257308539654303,556419732115616,547622564827297,547622564303010,538822176313507,279307900653732,279307900129445,560817778692262,547623101763751,547623101239464,547623100190889,560817241297066,560817240772779,560817239724204,543220758712493,543216463745198,279309511921839,274910928015536,274910927491249,274910926442674,279308972953779,270504289996980,560818852565173,560818315169974,560818314645687,379611858025047785011482809,25962752060549764298613802255945915,25962752060549764190503218990452925,35421892403824187412672,25962752021863400147132925538177217,3367337155829698736959615799491,33588581533914097254983533853282503,311907879299243541086212297,23909610725211147210954,2416152780,4026765518,6174249167,10469216464,36780085458,38390698196,40538181846,44833149144,3490025690,4026896604,7248122078,11543089376,37853958370,38390829284,41612054758,45907022056,129756600832233,116561923903722,116561923379435,402469311058156,402469310533869,391704363136410020340699374,391706724319651455163306223,31289353326164871090416,33650536567599693697265,394124871286943072905269490,33945864629959086248179,191337842970868,200133935993077,472847183614198,481643276636407,468448598135032,481643813507321,226526510551290,235322603573499,222127925072124,508035851194621,516831944216830,503637265715455,516832481087744,508035312226561,25962752060549764190503219527389443,25962752079892577304348280902127877,25962752060549764262585005237047559,110874169608,86178107657,3050428136091370625695794991370,37635807919851809476876,3179184782133857213496648732945,111947714834,86177911060,110337102101,111947911446,110876397847,139587144321126226558567657786004550357399794487577,20203726429766389912307142815322399,114094936352,25475964284228668315065503156441379,461828554846805744978694437,473913975381508598435877158,494455678061052546466844968,2297839181240535331792960917801,158197117715687752731464747466059223340,295012731600610359648588078,2060145022143449308805405741359,2139382855178826834701491671344,2436553755900015486631912182065,113021456690,82956423475,116241895732,3050424500902124420003460845879,116243075384,301056917940763964056211770,24989077512599129068293972283920699,291385511383846930658562365,36750364204313750999359,20771653705709708026163038458679616,461828554846805749273661762,295010370147117758516138308,278084965896596592349352262,3268312835528038054057002471752,3050355591687630447788254073163,3060342529211794655077981491532,85080896343200216257398988732896514384,102284235090,2436495720376259463441191375187,297423793991242605182685524,28042366043830084112726,229723062631056051436032343,301057360662582140735721819,30550979072081988686174,26123706470962144219488,102284431713,3773395991840173693419877044578,696981374102783336584288512231770890441059,30551231273664879989094,2466273990020326973536880857448,110337495401,3119763651097492908273139454314,696979375635865440794415236090395668844907,478750269027835068952154476,484784271504135513069195630,102285480304,301050571450086497807700338,2525627403204806843238224007541,113022505334,2535609513438380717716632736119,37783417958417406103929,308303240906006947791933818,2466236504464184582819367489916,170161387127468202615645079795671437696,105505984897,20771653705709708188292620749050244,470277161668759962972721541,67797605706495997883648211980384342409,309522645683378482124132746,301055294375075096216506765,84567036303,3119739471842978618173023195536,664302963572076130396118206641637491347857,3773371812585659403319760785812,309522645683402684265075093,1881890119114936044387171766678,27009186215327559356823,2535602258555153365631918969243,309521760077484981921517981,170161387157184808187556202357419348387,111948763556,301056475002715806500065702,309522645611327497235796393,309522645665370692764242346,309522645665357482517565867,2535609513290716715134036709808,3050424501049752422387882791345,37783526058004213338547,111950074292,102284038581,3773381483992414502928971338166,2535602259293131203978389131704,25475964356764217491936660864537018,82956292539,114095002044,2228539926482603772240298643901,2535609513438380746302056534462,308303240906033340366393792,10385831768338971542009828030419394,2357267556681259363553881133507,1881880445346907620353327534532,2535609513438380739706865816005,2218609807291405805607284117959,2079960525695456527984223687112,2377066125382031045289468236236,696982703330274003277621201394617241899473,2535609513290608606741472973266,2466266734841771506305476989396,34536232493505190302166,297430878405763610013012439,3050428136091370625695795515864,2466237713242430244858865783257,2535592586705838537843216519642,2357267557714277038278685790685,2535609513438380695724521132511,3169281252668854067275066937824,37783526084398935413218,2466273982050450724810612576740,308303240906033336071000549,114094805478,2535609513438380711117683921383,309522645683349892941976040,309521760131528172617109994,696981374102783336584288512231770889916908,26043228021892487421968038046601715,696981371668389068341547113952125842887157,301056916553430933890142711,3763492480381408740881655828984,302266581756288516842918393,35421784130496019599867,37487819466751489380861,37487819638276377055743]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 314213392405579010743951642629732872893523974216163267545580772314434068993783787073683842408939318572359808577960912769535167662796349696866528636212263738380197906114871481546072752061422716927499903302527515069525679468190064247489874537648869009853714631767748224161194635791783421068092241951309974869529596521334879688562291952076352222913778770260486576572989632724551839220592437249662773596914852048735712734879335785154395711272840031594016077471899892552710829581374607711288236899873676610657806525052576225221629054008407566816711436786657223408983533144220224147642114623692524043760110830844162060957459299120971402828154456987631064081004334527668076770173911340815716682527890909364918843200080811411387615439157247896752962727343762719404907416636015337116466365553839719831673902213609616988254160282200308992139437081159543446212339805471897221712971100752461505217801558542240433524841182761396098616872901905661034354103832315316722091651785924533353018544061039938965158210671610868656636344073586815496916364262800240458824873136020907918834696668496205115074425947455066849884899551037337587771903217808623059862247693616561597626789410983037532380242669736090128013314767420835481884519863684985715475085562103764848391806344345102462801302851341092468915002868435924166732051830668166090904226804678051130889763912394982730851120996755795774944484747513329907376631479340905971985362118241070543473337297595262610292524746255586278170484211407184940162823652959098219325397450505955992622255935653126340673960385106254425266952826852482414488619893372876334296985592719723780085632570037394468433062723063799243146043040998398243372794433434937242798535999255798998786969279227481964017060004049306387380739569704516004055042401727823375023341444368055687142620534678181571851616065883468051578948085081575284015496326312117690361594225175724020958796338808591366038000634403393672846046260836297356255680335263001668527613940400399939434046853633848638803218526795564464380606616059693112566721833133298798088824334783835948915902709911797245538977946064159531905217148183850931374199252768174050621576378822548234918513644102148626167437353765218085193595830707535871369453272300109112517736216438580921674288568996085052505474936579770721239224507179423200933425693970625487689771621391882489078420683628185902854801607535734805819920196333295255072420279402674448638496772946790128746591262779461298923843979135985124832705151841809724053062147195020909353214748297030943307800335822316598611179723766232250800230016518202218819120563627946906812023572100905536132540395306431862938317215322123546330859395049119849948753901756601143197619843094587304902194343040617008967670957534855892123058440117373849387722848486536303899239048754643794655503703166136354838454865514660028564988315699939116700104680362600475346267976453571331221366618610569058758890304545067819523293966391670711608595668924137258365710076623304318463118791941205962787998429707777206563052040985708579705578216286151192689796813079195837703699710210678833824998838996910220539414272332079964578428965927607651631521357235244171233530858874407663549842054525662294255653153236438153559011862725288458354599582603040237106662779640551352275189452576236813539775620473328688954443797078051615823550202476956134427746166892790908066573377206632969322309661715250916933891372859493041929968280816337906211443012496546328377171311767483539993424533983253807728311130396729584413824832498835365634569232453154080351077186260270609065986507934736968070009792118822344792822430945723697749944104011467186465884798459444230407581540940836309830722926482851292694472333143569962675846690972932827149138290603825981169095560102812337863249607425617570324560096035933017699100122298315373235651541722261437549381156890025650200958797291015737615784206307407740343725418319776903965684872534775280217825860734470878437137317373209029494361808309059922211895541154289770158265207242568925697651049559423493874929667882571470990146468046020722656244406160642900121622322330249270627221126233338487875681813487873888095339097898433533333723107253164384780776138120031128263339550654249752581801937001453844754793682036880374094769529554366492682747906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [307100217846256132972483073,3050406367162458202950262493699,309522645611314291016176132,25475914766626949163754738743677449,37783526084399740719629,2505862680440595587326104211982,16877015031739133515244394089550352,212693274428525581686989955555348353563,309521759915355386745229852,2050233034920795848607724900894,301058836456188620449813024,691536853797654052926133066183423342973476,291381673758449879160754728,250274653576205597506572843,24989077542822864908519858592584236,3773395991840173693417729036845,70456386216624323759461067773664432689,766334008262746995513106654646703157139000262270784067,309521760131547963826410052,111946928709,372358007887384040822149703,43204940494870398008804077117526118985,2535602259293131199580342620746,115170382430,20771653682736427095553918586753634,37783526084388465644133,37783526090996810486374,2436495720376259463445487063655,461828554846790351815905897,37783526090985535410806,37783489961027002372727,3050356800613450062417428124280,3050356800613450082208637424249,37635916008439206875774,30830530399284500837729454481379967,30830520495764186554687255288386176,479948568225676996370371202,301058541254246842370396805,25962752021863400093056740364948102,309515561052550556100366986,70452816175774495827795735522111001229,297423793991242607867564687,24989077512599129068293976579412624,114741616916614465504853168477511819004349599355553,400169500385016218778800804,70457359891139638563532955323616924327,250275687007998150288773800,110873776809,86177714858,20771653676691797871520745332445871,696975387951878086046353748768250269405872,631607277945756658586032111525664624612018,2535567194687464794943932895927,2535607095438771179502602064568,115168023225,1127100279975727031215082469417508452438724,4612246824929923785,309522350517465511801361098,24339961175909507221069350174233304,2535602258555153304059267814105,116242682586,3773381483992360453135567295195,25475914766627096899847914417197788,1938453072505124126963317885607733932200670,30830530399284500837764636974944992,308312981777792938081489633,22716853402797709424417319644861155,22717170333583424789525594194350820,3783299521304960605267365434086,114097165031,115168154344,3119720129029576518541408604906,2436488466673677722497690833643,27585315141253940271372237661836013,30830530399284500837703066202313455,3119681441632695635102310732528,116242879217,25475914766626949163759140548285170,30830530399284500837764638585557747,3109858930269051490465220039414,459410555597551108461859576,22717170333583424735482398665904889,3763492480676610742045980365562,3060299007143878265344639767292,102283121409,102283252482,3773352469772257303688145933059,115169989380,3773381488715303467134850044678,84567298824,379621450313938518376616713,5709671416650001142840271284790201343992959756,2842457828299892150154004599566,85080734083956028483959120700346536720,3060318349957280364977865233169,77103986340849304360926141043612717843,3367345621852282965716307153684,137585239887717003523662757001350648611,20771693325832790189002439640716069,25962128096456822802567500238164774,25962752021863695313052498836362030,305893211118361985212912539,3109852876785534289533020738460,231612120100698217124097015593065295588266572860763817844944906799546419287015,763330256309004261441509993413944397742719946302854140,766338758767924793804046841658988791517566870884357118,2535573241531127093788190479359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 26762089501448964617396573844268679666625641668998008918668967094075339459919129694768008135797548446076859452239170367148914410367659668050544898225684904345820491285694003452024550344809373355077482341633055664847002514120398988258697057676269194624955078429307823230460497276282107915699126954772619409320134900668542856744163260681616543969792747083188503201999293777650772048030917740509515197116312648242469214730448355342676127364045273192356833951805681817163941113503287769894182311727536356694065669209702902558110949439887594722039027654284603517407007035339601370834950456574410956070986501810021498222397233192704542602128807603956113253056102695182110927497749518899624857776281762643167229737941936248604847002345635525756379901901867686115350460377616099376951772057628547204238977635898108845568704517663131358916166234302986904907000576088456141508768541948678144971307951804235942533705630123913368078478977706700824081628486014388086294347032425240837909424728845626456672050565190247425363254188336955357048978479326910396608071221004653894079118102524717183299669297074321565794574857209890146025601891357548205174318711864722146224822183158360314065228953339070290919828124621419579662728183678349590853993580010889705999283679882411442965865683339811830429479123435413101437275361355754292631360109874062020390257355050726203949460506951027757742935574839325258584436136245205831940818375761262117808997065035379664116393469768090848020785376191107332168334346626339875723899626620601236882593707799961106159720564250330271939194204728546008806758348837003022476169299881608664221076425929312957863346426746105387031095643624945435520199247743333263329871262894590327115412777796796040243819452157171680031203688851496382067913169382894053864370715660348517291094306482953900251789724479510973604706791710813774246386070575798726444102863612068662496269350923169516393834993256903075144124478366475809166847752489647355286282072081825486803162971934032334641076134108221316005185241517872340518456848357258015991471127069151627682790667297842352822886027194110217652376973763896109268662928988370227241123228238447139958340495561282721330558550246805926712605354483140493902555426821280540631352680062955554400673256839008999380778935074672450499384602211633592040036861710472450074676791431267923537112217461076182987587831850617841981357651025787323992804700274136391120080172272068374133608667743777091597192079266991161048251259154077314692299681654097081466632444609762521776893092541316148090187796698280649145180731751972209708969654825084034990017622876262751477639848215720779133796529171604474397984494181904642584383362436535407740910566513115523715040353782490939316656697574279640433069292555858754607345629661727140800325523324231587224322187883741018716242451850740776113751453706392722912633484829376226741972775380154407011136097811477002612302047316972013541053501119007268172538476586313979002479274903827119602448390271623876297677027539119237373854098740165734189287651993035371764685655859682315034507770507896020958019840579410871631685526597515754098584169741836178463823084716544892173977956273846703345670872209700631035771275596059211882191466097842837105468929299032966270)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24989077542822864962569651996103712,301050571432061101766022321,25962752060549764298616001279071416,102821303565,696979375635865440794415236090395400508697,93547345720580385957950670694153234703191710274874,3783299521305122770042350048571,2080014525801965732134944946546010033034556,3763492480381408725488492254526,3169340499331282296842927215936,1393946131070648503378417201441924876604737,3763492480381300654490599134530,3763492480381300654491941311811,2050237874164552062214156883268,111947453765,113021064518,86177518919,5575850607916872124940966468420632747665528137,5575850602598093892719091464805437723013584204,3763492480381408776077034001741,3109852885197285618142229108046,4209121870120538982411681273167,3050424501787622185336264856912,93547479525051577141689519908462870593360746157397,28272909890470415426731310746936811573399251651661354120202396075413116265,766338758143373240538104814028379150956651503644743039,2727366897395619526716662856316452152859415230992824805496116969454874320687371668,3729382960772814232,421299187697044319289784664412622467708549607596873273006105728472,231612120100698217124097015593065295653603447956670024702116262110273567888857,51428123498172528237387285031043621061047062932658470542808559,22343301108857551794661766063727529257371546102011351969778630589431842729845095831039]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22802437250831364906893183280819495613280159857627124994519513051589082557102880529243351534642706075072630748677803055521910057697730435289228635328184756911784846644757383770225139934862572367719043072673081487255877913976868494708217681969654719272069278066428654347244656101445939975096038421092686531513019679722378625370775359302363375408798022848228976347429025191208769488783797184243557549141636396945053583423381119319655899253936733846462480344659659871965642016739481015014493624748561084199828870013400952910887316582621505804862113510270275173820032044622471207880630271572032024404224865207251338628588531788160019915449270804071723134319808650093926107118807370378347484794433957377769662527272941251741504359258064371769102612085368633090978697200778791764356698824893932204074455385079768290094061939405785816080484467928797449256732100413957603741484066281806068605365121470272455441958607619356792813470364963573922431947959925204092627165657827827245369206512500582287039945572153494613862276782599133397297262151159677712453256492541344569388614852526383236566613050172435699740748871832692972614375746871730074539922010877148128892401711770874549105683626159838725330778596314655485324293272540281635063999837317655379120071957120130788067956001256129809442253179256590759859268033151730603711516944966432401142362939059966778317746422304740747082632189106212928923723284963440398221468912144535031378158634844636816711192726263175174343469711507804350968103911178518894847657861683855544636995867832687630226037118924171324629950821971663820606179078430337609402933510366173642420548446997691890043646636492322194128253137362038201814942016171561830856702825813652469352995191946271606490286940464061592936014093066580521444651433340621248184131777125275858628591630328803628537864715197645163421496283068351876020233572091677735522427580827047346392358325541986369685006830073515512965583242996211920060033457055184469282367116774475630788019714433972403846096609875591728683627039199132094972611601133058402239859884311776577460108157931371316672850515304015234735497685429271590891473748801851277874839725256513777255434176724638411882093002645928203705554059604449365797146384596533861123949352416238201361068055177871812219495750263052121126276529793369842166906712324025120493103780326703018162885316452157592505765008267268438911332916176015560223733392276413960725104321731683512717481340647414342541488301426989556894416601135170189158722793873725998574448148839202880849174092409121927312117947452638480938930813840735910955771492220794318204962097586001650130482224657028568738599912787955013238359485718952550466712802128270760571356336950833840260835064018554739723058555844825824161925436901997205618194826636557774144127238336781471830702688146971562211990572418434378776427029448439263177436097254025662416320717608039779702377244621092106366486184014299925185)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309522350517430315079472687,113020540470,110873253473,421299187697056293738520800633269234454210653338410194757573580415,766340952269222519946262317301671540301982486139672309,421299187697056293738520789737588489127274713374120506380155524921,241814238730091270764697402,2080014525801965717620751525415156205393724,2535602258997712979467032631101,461828554846790343225612094,93547479525051577141689519908462870593360746157908,309521760077465184000841605,421299187697056293738520789735593511011577868893772103484051462040,696967412583903376551116235834102146799514,28272909946422392072682136302403684885854329531122504903295009369480927165,766338758143373240538104813970349826117383967233447872,1043086268001611940000349761086992217188161678184560374264064467994078391397695633491547953136,1897362868478707596160303600347471396505220606050961074283877760907784650239154175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 438351459464914266524565431999341797477234459879690896117272773464413915251010069622340446261436792462002682829963261990081923454883577376666795417061018744509717455465637232458085794805983354126608928334054322663705863006328843332339342414173957698911030757989495866866077714876890563274614185563415942620456585410775986182360130706010060921072544644462125049447264156363558251934463476862996690417098713169087742426168264264953060356875831689828111220784025000240397949448670230421086989531930524948106734973791868742373222146681737485000582602302123093801885729908041824908290100936682467772026937607057009537742002103880777641493070490111311043639272859064200682694948380211072042856605083402554081746199661838703553556275229681905576220880071944167667086492430680138734916347746964153409020334200914298478089995467106133486842372726845974537572300694479832998578009408129031742911338986261313811909278143879341900826394248247967681438689645619375032309311467080785681523097279926942500275278114765424236247034524793984668838733589907591998794542198030433227725010026834687570256035767596568320247104163335575986900099264845711124969300395235624116141038042163063439530498318981286484462235237480380737504723315570688667617463641600447684417177210659336445995639254455269406818482338309545868815803051662331448317501627229657970586678969150248573114029693936039680542433181831937297921175678478070442749585041950861060385190704374520279119322534655838981794234348902183523352974628095205565578542272453960017293147922536010006275154172719114795861741863007780592712166061580008114703155061763852441423999521673800098677525442164854091647869789127946163920796670680551470664106993365026863613408565981026273685004335579076830059928648350739093421468670780252591867366115221846818125545006889501044704680323360880317858444814367674383530124629028729728593357969832325581846772817961044187785157791048561211839572341590858935116091396533514172374431035590905910752105079557485669838290799723153664545543075223925729619598872514772103007209902776654406641569373449755014388106200527909960932494312995669461273305077383416721972732506058481706323411521000664265413436069164051451487778083531116679991763625539338642698052479347545613389180994260833239218802878493066156731263008374743732351461161282977708535743595586825180104560401080506627381710185589595180410576675016993131350265157841308455516091966572282759546677082717442471296246545700819938587094511177260563601213489547327467575457966278916019138861336424823738492759768702977899855614186563253910166157747515201241600109056447009194554997913956519571373831778522700823063285586595888516881147558500008696384909285624280904620861767587797468947665490065040625324314476324410778296236942317259777919121181464402255714844604486624033352806314794021492409595413324353123782711004105400)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24016680558663735917599006178973718,372366714822651027402135650,388084079850297972158830805,6277847106710915174164187755082345000327738108063291185367,1897362869031305698698738247431857360470770282138257634627396770477575672936962266,34831632655246777522396,3050424501049698372594478258399,696981373615926283982748220930853237168353,111949289698,3773395991840173693419876522211,696981374102783355927101626065837685217508,680645824944624516937202231289189549873389,696981372074324490308988527741520248084723,70456386216624325530816945786311743737,9317956058027188911068416241286539404453251273538647955709,32470161148251430590719,379620269776376397172644098,33649959941898096777476,3783299521304906568672933288197,114096773382,2436495720376259463439580764423,23909826915584906828041,33649779844097590302987,35420667275173707651341,23909718829193849739535,696981373615926245292694270235690526578960,34684040540910610684178,33059484033738884520212,288967363785980987213879574,23041728536384761322409794609125655,32321614270791040506137,696981373615698460698393135481845781010715,3763492480381300700669818607900,297431911243254763545631005,25962752079892577412450068075026718,2436488466673677744489534003487,34240472037204135483681,3773395996563116707419159271714,3763492480676610709047746140451,32026394321216353147173,37486702611429177891111,470287197922664710911760681,459410703171527897864083755,25962752021863695313052498836494636,680637185043761743939122031412482794527021,25962752094399687247816819125557551,3451282950234845045740258004949138479657843847846507352937207503427888,28272977359456310921535758519602118714069702408127038217931611500325017906,28272977359456511911402906784070684884704931811626699973301985523509664051,28272977359459726179858187596385347071647731056716108902930268741289548084,28272909944777289544147058910782824167574634224554973838462033848374827317,28272977359459525189991025447472809404816220102624314499211610586648320310,421299188677877386597106545252238092523178364259210723076359493943,3451292827079402449897932882714582406967572681713586854724475122784568,3451282950234771509901000859170113886323946241059210248754649105340729,3451282950837741117332104971376004144974449814850371608387418355308858,28272909951363928014548271522695544843622146200792328746570968298492434747,28272909918449216627007762236303317246657026144831199988324756034797082940,28272909928323851129634668659779783731088118742331403166792734303817996605,231611678281139959911144413810573265493546044467538658845852755461830479878462,28272909944782110603455175715734781214577586703985474120211148274154772799,28272909951363928235203682702966659733079486771855821189314308175607798080,28272909946427615160776381757889750405777434418268686026569337600098605379,3451282950234845108597982014133274381236154442138343063552061942438213,3763492480381408751883483224391,30108185147923100735816,32174472685761461819721,34535655966782998518090,33945143970446965807435,34535655962384952006988,29517817271173190392141,29517529023204852635982,29517817253581004347727,25385530408289024743760,30107896891158669957457,36750039967126250625362,36750112020318482078035,28272909956299839011161559861827572783018744442996603498714581778134112598,324003336069786156507732311,372364058473490014717516120,379621450313938522672109913,297422908529495076428683610,308303240906033340366494043,279289906697023172663089500,1267801729533547841065361480029,3763492480381408787059264887134,3763491271455481050856539724127,3109856503562975099229216086368,680645825512462633388560897749691210176865,696981374102595161235098419262847787506018,493256788495342665231178083,493257378863210619048630628,4248709354123799555275068381542,113023031655,475123491568991181428037993,109798922603,109798988140,3451282951038338623717732826842786572629059285646453785857447718459757,3451282951038338623717732826842786572628980057483939521519854174509422,3451282951038338623717732826842786572628841408199539558929065472596335,3451282951038338623717732826842786573196976658069014840770169947462000,3451282951038338623717732826842786572628762107500590619948384346544497,3451282951038338623717732826842786572628920636362053823266659016546674,3451282951038338623717732826842786572628940443402682389351057402534259,3451282951038338623717732826842786573846013765385868294336481988614516,3451282951038338623717732826842786572628762107500590619948384346413429,3451282951038338623717732826842786572628861215240168125013463858583926,3451282951038338623717732826842786572628762124426437592318529892161911,28272909934906070005495667317496107604306562793439079893329714559123888504,28272909934906070005495667317496107614940386759718406876560171045661612409,28272909934908079021365911535129540261175499935461308680997206055751424378,28272909934906070201691015874159782406158758875759131486742187768286189947,28272977359458520461316683077698452020181697484949038128950851788193307004,28272909934907275552343782039991769280129329354155211876221856142634948990,28272909944782311568826342030766011828088858837324122636879397880566028671,28272909934906070005495667317496107613611158763933491003656363984844396928,28272909934906070005495667317496107602977010279100505593699124342554368385,30255578934535570725250,34682797512225863113091,4863953572553267590,421299187329245390578409776827605452657150090495403382897390819721,421299187329245390578409689713989319345457552718419723836386613644,37783417951811477477774,295012731564541987458783631,28272909928320435871360143222207832091459665322809116182047534041954949520,522736861222880464553241431856947595975058,28272909865788852138953383049572531731609779531140752904985867522411501974,24795342688717003561371,3451282950234771509901000859170113887216590141066797974336710407788959,285340734711818994744170912,28272909898699746803448473449956574893331074478832678125534011657924024738,3819512132756707748,25962752096817538851023880478267813,2416735833167861145145346496934,2525695107773648276458404780455,2416739461273719756116578146728,34240472021809630517674,308312981777792936201656747,34240327906621554661805,3763492480381300689674971224494,15543196612244861463754831709758111653090973221575369615781779910347717675008263723439,270825064199759061132024241,183777976401605026627983794,1897362867705914247706096599533642580315767586653253285487074606876076072743377332,295011698492852656843921846,32174472685761461918135,2416735833167915194939288754616,27156778182317086841274,28272909865788852138953382318821713066158320429298336546844357693908359616,2416739461273719729718365952449,2436488466673677744489534298562,3451282950235041279999834260921900955580215831325636759181100835576260,290175256011325970941254086,696981374102783355927101626065837685742023,3763492480381300689674970962376,277154422952952319775224271699651992011,2535592586705838537851002165708,91546622413,3060342538067312729345789696462,77103986340849304360926145442464537039,15543196618580996487127741528608799590404019849724235653615189155029591260896506583506,3060335275214119078536250464723,3763604910482632954184346769876,3060338901991559888233251117525,83084944444126711705341313534976760278,30845766654107052022231,304684285551311819914484184,28883389355890008650011861386041818,102285613531,83086161804701564202666733377900812768,24015403004543045831202720606362081,2387020430027524740010880539106,10385831774383453012080587065694692,24339961177118137820708011818654182,593522904539841064509327857251793105983975,460609592719251970575702504,10385851615280202687426567234558443,3763492480381300674281539541486,24989077562165678022353925388540399,10385831797359241744817104956594673,4159633292952730481638818847218,279289906678997778231400948,680636517184281176642360187802761217317366,392916535835196397548018167,163513705180270131314024230653755333112,297423793973217209137469945,3060313513663706087305293994490,3060299007143878265346250643964,61149356139072222536005628373580257789,36306615475246240864767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3626595521338670849013444391360633464658745033561733393232663964873300500856825895756353080510279203297047624412623683467249114132258746765727360042865486900560553890090921098504752576414480871514447840280830831392118129687180260740434785207553454370116757030350356355984686161645075621876911057080456610128089018543492268264671715450241405540398626838658273132729930390958553756457584421761427949539673563835311264582908405364885184723994749755966676666586585145114382277030373394212349842761766532935601958899969228770268580202871406532568242129909057240898914263887476648662030701634592464588776166006433319865279971697704409435441084705843370814490603625962394877415821444179554264076834542174945850388451165506700825886303049926104457719301364706162227320020003121847746789092651729829128344561714530891817689863444187462839253882520833373049807182081826537471405209115576166259195658321851094810868074588745359863673846530909640122935755975511573886984285946836522875373082630426627634347966733867175035540935195797899690993112960561362940173099634634357081982548143691500219963561897249753464751655941634192703972509492712987813187525039043828758915289334451288947460069699913466413955519399629854811250524531839473944894765562535405238823825555563847500140879633211448238133850261288408333111582735323219102983643898058265214452837475648089774965844286975083767494729906938391109915983832002245084888656634461480545689461519988824095688321364254530882013391346371845736366874105112249410769020702293308471222677677043878316431392576053121658975860316239587476766618782415532358841495216521672740004672488369223649068899687787245039538310658141035755983484152128045472883820204924663670285923074498588287173490247793316633246613923919497449335105022810215926900697126538328493519147984724973423550392528434505507832810264934225744611864830686356089221877890620959607082173338304261151669879769666403326552596881551800697981192910721283463040710136159564331424775535407800884993409032438181157513849954165899162796794608558696182510108991040349093605644338812382462304511387524092577054897296508344943644618180322571535861245265968041389262910178934840121233269059683097542811593989892767458715737916532964476594115060121125614440274029050263893949423166529984654796372948314171452656561331518643915657737986754472500503050373897858124619103335672801592226748975363250651696251817520233537231961446118169575250397727001765832842397125313626546409049641977292951186164899703802639074098888262993475509517115594252560666217241580816503827213978145722531986867174027816760707630889117476068768890180360500905596951707985998805923873993793917386430241085114100367004667552608291991890734740779101890897854780581762068138111828598821694398618537044256156367123768326168954044518772040573981458686712202816451602362369942199894266102086510751406473128403228521631542702721345732144560124079687979160913364412911769771102693628231296153266217385711951707596220874361998871002854935680189071982223872387718173143594818217522389601382129583227881808893763289374984409752234436956431272381901593021466468924868284701943821503701446405473893806369251927172598016050542469727112383450636912458616631637002641241158187161142502025449519824698463675292838605492405112009276312239676628084168342674560183329298076021192251092232248727527355556589364655899548840903278641259900572466287425519575831658836714752660584682606946605172936036618566491489204861626019243703388782520025807666240861872081222201401628939867198918506282118888872442757958500119762641529108799549634860896342269889)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [82955770368,339717010757789053105084929,33649959783549092665859,33649960036439988279814,9898816217095866442381053704083978,3060328028448395935792596392460,3109852882245806566348700850701,3109858921414632362678089488911,3050424501049698372588841572881,3763492480381246525530747345426,4040787420632753455921579235861,117291216067217618419757989511375169434893341104683,309522645611320897482627629,291384773153545293903960623,2069121502376488532258625379062502541662770,4107742508908419635,231611678132842153294409751860536019176997712097146398758840771372922386160181,295011108088942715088804406,2297837972314715717163786213944,1897362868479125547741067653175738028054194712381484225833022793593966613272369721,2535609509748491449034037271098,37045314008291889781309,303476687915280499095575102,19960198792695831695346796050291263,2297896001934901052658784934464,295012731672674566862412353,3179170265873301733925773777474,2535592584787124932802786138691,696981374102783328122250460749541778823756,1393966071032226643761998914712220319423059,309522645467177112707242580,309522645467177110828194389,631633201055779883844005971854961755232855,36455018197933184129627,421299188677877386597106545252238092523178364259210723076359494237,34831632655242214120031,25962752096817538851017280992877154,277154422952952319775224271699652516473,27009258248725089688187,1897362869031197844094693849661020003447681947414377326723137935367605724382141055,35126023839124121131650,290163449374439493765732996,230931840426270136929819270,28189921929233952086664,297428959638095568348846731,2357267556533577324573147830924,25962752021863400093072131648690829,46773628212527706754082531005969578700744889145999,2535592586705766480249178593945,914746799889189085788320324952080806714010,127330048883912433172144588434682622324091970492012899474256960158410150027620646401251996,309522645467170511610944159,309522645467163914541177504,25962752060549764262578406019340961,25962752060549764262578405214034594,516713542176878468666013457419403722997683510306693115406431951535,2535609511666376301565629471411,2812770241374834219821772184244,309522645683378491520424629,3109856503562993133419739552438,3109856503562993133419740076727,10225193418219527299371861103900852836386578946086748232395,2228552017806835285577062619852,3549179592655149774,275661210506397087335586512,35568511494295473494737,680641837260320210849177688211651086850772,4120019202840044132796371835605,3060342529211758617482721499862,379625582438669625524034263,25962752021863400093072132722432728,35420775183421598571226,28272909939844793560549142709548989632094527457078702095742674718589623003,290167581445112009000786652,290167582453918325531744989,25385314167316786223839,168822178809387606603971444087015480033,15543196618580996433191390336788901889998589235302574479141435076480806079450336631522,680641835962245996215470781043838336506597,15543196614057205352757717423559347183315648309217112715593064207933980721580499442406,3763492480381156550297638574823,15543196618580996487124452729818617724706971553041445262176709603696465436822396115693,696981374102783355926363648201103472466670,3060342538067312797528396536559,259947093583189105867266801,24015403004543931401038843736169202,309518217906306064357268212,24339961226686310250395827815455478,3060338901991577922423774583544,3050424501049752422387882269433,696981373615817302942164531988236096936699,35421856282648058960638,4159745723053954642152066521855,19311171596153290128352630305921794,309522645467199112336874243,2270449032992933821782380903406934020233996,15543196610436714348837252646495387365492995664485485565476871883425338930249451084559,291386101481408735602809617,301058541308287839143500563,2535602256193645803445099731733,3451282953649735587186036241258792111343941243470517535892935839488791,691536856231969060364920366684918390987545,307090477604956506113710875,301050571432054504695733021,34093618750726335109922,25385746407323602492196,28272909951365735231333855137584285361811941996835215177018731042131843879,461828407020607583086943016,3763492480676610735434146159401,3050424501049698372593137064747,24988522910625383073479552463051564,28272909951362521355245337157033201446267485033147367764950998715298913073,696975390548056228293004827296912768932661,4050661917871631396599383661367,3050424501049698372587767831352,18243686561005654557808087485114705637470837565,1065681701128784267321395332142932783121537472054205252,388084079850297963568536389,3773395991840137655824617052998,696981372966780223431342817348940668377929,24989077562165678022353925388409674,309521760167550372834745164,3423140386208717646,270824768565526694137338703,28272909928325458165758642265472212628114669642553713121385820916403837776,3451282952444777241305710663804901171525350037160326201474030941150034,309521759573011450078993235,261155133526676654541413205,28272909933260364286667811703008320753756811417718666813610642727699913558,31288920883831541242712,23203690676168195185877944975694682,34241282748907394603868,5709671416650001251754816520731342320740637534,2535609513438380730910772796255,32617663014660034665312,28272990842725875816797057622493569869781364294663630767418923869117782881,3763492480676610709049088318306,3763492480381408725489834433379,2227012519653604516969650643044061765901156,231612340956637271019049701854045271965013209862768184804822586868692570512233,309520579431796873013664619,2822654423304230979103673424748,28272909956299035027208955283498108993939536548095575361851738305344740207,2357317124706043034587751717744,85080895838114635599865756829499792242,33059303711606328695668,301058836456188616423283573,577178715886279451109385750502753301633911,83086161844304760256977487909752544124,3109856504005751019983640271741,37634781048553328581502,309521760167618555438472063,3050435381382074904257051630464,36749337333015270103937,696981374102783336583550101968689448754050,2466267935355065087440246283140,32617194543530491059078,25962752060549764298615998326021000,28272909865788852138953378664800005352000949036046418570890639363630078858,3763492480381156539303864474507,2535609513438380704522493205388,2416735833167915194939288624013,2535609513438380717724418382734,309521760131583148199025553,1747775317402065267490605270938613531843480,231611678348552993628684641211295005817416157050936868385997318966106829790105,4120019202840080170391631829914,3050406367162404153156858977179,1897362869031346128745509854893596310057464594806805190187804623759153816497200028,1897362869031346128745509854893596310012786881159553653688917391301792377405873053,671437375683057604647930438034640251926948766224063353494144981923,24015403015424706445376282373135268,1897362868037346363580861188333232362186458232613585497315148420017910487018544042,1897362868810328481030691416546111208178649205237825813753997066072997919315631020,3050387024349290319090063023021,2535609512847994848568916417454,3050387024349290319090063154096,462827223952971180708198306239507592027058,43204940494870398008804077116720978868,309521760131563356989201334,36306507388855183973304,301058097577487400984386490,309521760131563365848554427,2436557382677474330519436204988,2436557382677474330521583983549,2535592584787124941598610725824,1897362867705860311357716725036005783144733095197457184642559131254820619160558530,28272909951355892637727067165227700151610469706858869446235125649511455690,25070326037989090799962322222488523,10225109599637741990550980380364518357369782053277582629850,238184952586128548187151323,25962128096456822802563102191655901,231611678173263967722710749852917832577035525826228117698273589313004272262112,25962742176372263129407868882033634,28272909951362521355245337156988523723980008045969377564536058495265315817,388084079850313365321620459,3377203194720630711663431949292,3451282953047182782622721820921450649899715159032859710497993303956465,1897362866711995331115656807523052041133390481928591769386843285600559927397358578,2228552017807249618943145876467,2466271569364566459110237281269,31288416254140858670070,212694653870081251430629978591428778999,25680714304861597834233,4090308651047897043032960769018,3451282950837373252551417795612181703853838126148513695961148841434108,231611677903659564537532388288487082830463160584650073975771012143407216630783]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6771601940579263535916944980595856115265448676661895774175058661772380530986863083485810924487850743328531162670830096586082541855900037454030559147622204964060730437457573238428476677605196618507230008369617029866900249889242218192177384990417567997050964117609458874778400509569983056907215772451749109694530974105004106725776123444044130937560022066699720018888272273623566805323838344668126880400031244107826388207702223242152639968123570303829962900428748930842741943093463136193853461855809583735075531998156814335285124993525429611344610743220119468966811636675576270046509145609980696478851345467935134953897371067783165571418864655840002540535187996307470816974513376897624372856802252919652855630184665414776306379016092836731290619997088942418730478687767615722154422501306405355885516646808337616990486644031889411527767392777108041868976633666617910374722054797331676530170447382490432626738316446211185495558384287990423057526937888978138345344339903889332114043674131449729170084250092286207424363728992590116657594755640252186597562563245452341436594881807955159890452614345205560213652765647351770265376731177638810849170824755412148339166421335900322656829196953704916316899689666138916825049583426541337982723493940877665272424521395669615612163264323777758516010439110580675209737890376263442771476674342157623193411542578945700099644191002699976939177641873915053649733601636612552432180121965114726807473206481467099553402661897598402778568851636831126716798273077002361331799257306931161772787156266488053900965783728638971898798080067017308366381023134058117407383059810014165630442938207702692788656044355883780299092232000051884597725788667718399158841864258064667866620632008114985473479870325211930991825159602711276422261865483306808601844413271965793211412834151997892622714952253374051599969199152023929605796961951869131125729250250708431147448911648041513230198377735980653679069946142705562718184367752687716699325959014132988518709079753236930767898731003716894524578613955230943202274044509183053266565336401014411651578035080530406672595580179287877883873053656062267132878395894605818124989482959061877376139762309874184026368547705159237560604325218199175108524764256726575606488376681607559434576342504027792859997434718367837633725987895591007228222179471727838427619362110101734608033478363529943448658113980277650802018582840001945316171137566730647390455309475963866524785513781801632122290600098723158820926130565485538339847646366931663017795594479843567205429085760757325966580115984389727412256198850490600228025550301930891173067870510738208269200798155345054714317375775363250129874924599516122395411439218183768917822784349399203129562403860306264466046752369205817932291001532147845520123355096457565163292899278980761503477459565698451794605815700629319951629356790870225810011752478383424006099804499512416569375534346149361929956256918005570073769560003628367863362819548172093599359672238308676371086604805078909130707783464387202784317608571963620719925984057584122173868740490485084102938596414065665031264598573775201108327622620192750946562313791782545712994663722621321830135458343776798954714314070970372065288852914917013924287811024478110942060923868817905392868404023559600433687795008331518847317753095918169438325105514998998462925251903455693457097477247721657813872440181388052466505671719698473916997636340218128425021704447081639085697737461080973663674412504819054627108519016781678700897281019037026409456311477464659646071834261063944987687478924690458688962509136962592777510513951073790152511224242307029784867843801733135073218181121935152782791494574326040880982742587216896331310)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28272909900349067936710496617202280631040545446112057848693708366101257216,3451282946819488691500205016165009095864296136755124309013786813963269,231611678213728570291796527635550545919054071699892962795208326610061401955338,2377054043947056028433671003148,2228552016921805903403476589582,85080490189924980418096507144166087695,204721719942978109096801023504969800723,24014927624686742370886763183381534,33797732162838648167459,357850307612056555664677925,34805427028982903952681496392342566,231612230528695721967828650331056667250049907166443550030656611624394381237288,459410703171492704633396266,25962752021863400147132925269548075,127329866736474420084544705827218069514795732572405059308512346318128358790204302461672493,297422908529501671079779374,25962128094038823589387852846210095,34978125583382422363185,231611678281144896424620217999468896627223183485580475020010005690250884455474,307100807313237028031863859,1897362869031346102414223061665781655026873758344740146776183361554143676086524980,307088411101201899805121589,149555675508627120747522684244203805754,256314707251099346485910590,270830671523630291931274303,24988770503469386293974805406063681,127329866736474418869837348792078842926278699964144034894673562075146582688997459899620421,13630789516704225927292148277976135,3763492480380742148762907876424,2060175245436675758910058470473,243021246520722781740604491,28189921856644709293132,1822468997523502718130885729359,83086161844304760256959469112122809424,411053226980487224038825043,37192869922289237236822,3050424500459348492647939054685,85080734083975374691255843334925360222,27585225980556892053241351174397026,2386996253282290156061313080420,37192960029470452227174,30698553024673011178600,3050406367162404153155515980905,37635663597914204380273,33945143977044304174194,270820636566982151616601203,270824178341844303851297908,270821817158602869028166773,353933542981434245308103848004227451985014,307088411155421026857786494,28272909933262976174065773140221771727172493841260191878492544956258753663,680645826161727554313344410589044968660096,3451282950837765646240224885358805407970492191851495192696809117883522,29518339688731844582531,37783417916627104865412,298631686324555234859129991,28272909865788852138953378664799956348017042431445390162687651538306768008,231611678348548058923185821211670713025919490198458244857142691338002805726345,459410703171512495842434186,276876482798848542256012427,459410555597586292834475148,372357417537512892522470541,309522645521233511772429454,459410555597559907776633999,459410703171527889005485202,3451282950636481477090390156953156531225463905712824742280675053182099,259946208121428378947198102,279289021235282238562311319,291384329711228145885453466,3451282952444286776881754216937863885109271833550303110286316992896159,301055737187024657055358112,411053227052551430178741411,1267801730861713414372449492132,3525804362961725590651708677285,28272909933259761684901214581654987073452040433429004468508612018408692902,231611677728388646212729615643237373048091737425340976051897707314602874674345,4129922732009214690340228734122,231611678213728577121920751842019181635056630788286542608136355987585210686635,1267792054142494204109090364590,84416119848346442007512538612875173039,10142234890053606314054211425574064,10142205132339686487468421257010353,15543196618580996500597841834840198238526188746765326938338550312536155447752915852466,33832327020622881016240913838644403,170161873905238239389367442871516470452,1897362868479125541162063217373589741833730648181667605243856344185983023730039989,20608176124192823071773857920720054,1897362867484950482035797442199143965514281697324888374681111775410414661544090807,231611678159808683586727696791657512796538374345932523500841936976573948140728,25070296340730316931745904729922745,10142205168611741242949953351457978,19960169089388443691848181800869051,83086161774936595842370646887915396284,85080734143368688774363780433075674301,85080734083947566003203784101304638654,84416120006802767036113277992681086143,277154422972770233947747054236986678464,83083646350101410149633312073175145665,85080734083962073113039159651401112770,83085512698250258351621328679371316419,70456386216586847059251190246918003908,1747775317402065271117677877687680408788165,83085512351595613066579389929799949510,696981374102783355927101626057038639701191,1393956763190456577578779753760967287250120,14317775398827192630992840816747663542198672585,5575817938813371564616359048522071755047771338,1137445807864647083870656279453923267145172274601893067,1248192555934793988723529972610682611881254232887860428,1248182324174529051580930222212465619796093981994130637,63075383566513484944581720876392056029989186905497731722255566,60664682252001687756168255950697324383790985523155014730849496,696981374102595161235098419262841076456670,9317956058758073430759218042018397655946250032988809207013,33751197309665641535852484858780902,85077488393296385530404268844738583784,2436534410725430145565474987241,1677068371670753600593998911891938563759344,2228535090779325331316591238386,2228535088418015971499210841332,2416735833167915199338140572917,2535602256193681858647042825462,231611678065387979552112613076574927776920750954825216688662403713337176005900,85075865770822369042751486915555171697,15543196609533303359031046419873520895918683174610028486765339282565976071584023846316,1393966069733677060153206421525444180876725,82219369806885551952430649490174469519515274649016,15543196616770308936363308633846707458961677415439402528367874535032075072078594448852,15543196604101905026997506263640488418376014169705143395438907885689349007790788320739,15543196604101905026997506263640488418375835747408672310252944437828282857113585982968,16876995224699390627095704301510137,1043086267333723182850662304373081168323958128284698649025083641276419502170438108391205150202,69999967356439103651114612019996635144077396964792929198657412359267435169309926882661438017428528639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 55236952345196062930488022453932997895297344711220034465547725499486315555722703436194657031419236614264873576629329110607357381943410762065455536329073890816484896577268657158720855942738820733954814691780680304511182243449337207220887916361908027830793494629574817481486986169886537523876592737602134893170153921862604448128654424300985909322028384128585506083791967549391931619434660985691145024607847606568236304341756776663631443171447151961618655765611738431373567084061735807914247308519396699819952865253439933272131448695182088766868715536410913154631243120634121958889115177015117886236377426192107667306645731095951349246550310520704742237715954735231801474649545640804244681333707506107745975624398504847115545468578207174835365734234187767413172416606297922654360861673242927870195667506307993100274636588025310425573053046934730693340888732718772729393151360621921666342107386050664021140073593243693386090004294013719467925370078730267786781031804147958027632463785913383625069351879814954619442282605339198940906784294871170908888746807169313536951619587957034881508617831997958475061857943019870737313575174016858893409982722317096576311608602670066689008487225250773256174543203510418195249804650544088643959343757295178571755200144290505510703829486753028057923881559072925626853214656590184908542805527469807635322997308100618981568431973953555115824514810587401748499090578530311338810373610238233350856128748304371762555074050265033287708669789805494990648581367114595313554942040165161214800877775201920459993565436549009692500914955631428170129525673749952870667656071751958352916249027639892298836053404313369874262005414055423021168277989982760741005885089351787694600661131525502060883450638345716307993912357969127500711947392518627689196923861452079436776210157318109491942351133335310694514394737782351231856435043893640188831227201597396217114896611140458262555984197837669201737534970961623978933451575225787072993489215258309488320753557955969609416942438572608626090355603804613771897604339401724311194545152038051405199185244322499462330945581711207211257709437481350498287563253220939538211107292440684540490356538447069071861840271303364815384798902095620211586480032217346411236552763759701177923635797150742163195066734722054646541041202910035664012061561678493447320728736448421046807251392040040862925560993250225486166459565185728371524064150236357459216960164153625381265487126365296212944638443892407514843405976993366772586401578567226385010391239074709317410820160795541076582942922838463832785681824132411411414597344631008046976945929622148821146514682235000174285156191559138677624562982000072522238110884152530818263538619761085027326477154488239763817710686697332709982560369376139748140864672498979223636300752366884800095488468638711399574206208779296203954333133470811323262279356828211307568826515165164695081864872845309674790420103830011351812299788047468566951365982176909692047994560719161321748392355935692040740608091836464805182813752840204857814330475244318664180643896202795698579614230975008139046503255497713364838326563712193568225500399875516970637703347662175223249488342527342545269993847295644743758175995596066652488274541215343979756423234577198082840028522728429927344774956490997085562881874120873684522563473845674220050964288943097680197617254812977208363661477293313775802420711497954023917641007784)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [280497946928776286152335063,84415146312492507355898273542662561499,691534862065506381993547226121776928300765,1743228743095197694121862143711,37488107697127641095905,3109858921414614328486222700258,461847149182795861154799332,1897362865496950968164356401541451002821989672953803106627476516599179144319639270,28272909926680355269412661713740349911487070530614820509396504192865967847,28272909920091306048624151998551009981939234114535418071151201272535457512,204719610612044185464650930611455336169,35420847467519326854891,2535592584787124932802786139884,307100807313395377035976429,2228535090779487476296339365615,15543196618580775253736273672886353386539323715501053681449716334139661824462181801715,1897362868478950276821939381380963648805058148610874105125150799300906122396737269,272038565226472660842094326,280504588657422124186738423,28272909920091306048624151998551009981939234114535418071151201272535457528,309521759915322405422931705,430393531643407235837730555,1263261083739698764995389952987931854806781,25962752021863695295038106232692478,34536502762275232358143,379621450422038109479051011,35420883443539787685639,2436488466673623688094765653768,274453169950472785764130570,1822460533715320677875035840267,231611678213736803037524114326701138721677966422701244286347770443716757462797,1851340786573205404646491160354512563904271,1065605694123323202886403400936096342299163153603370771,3451291181574648945315955477085363344220188053469155976464046278745878,3451282950837446812337379358277381575283313915918797303349339654889239,2525695107773648283055474548504,2525695110135119790055116447513,309522645611314299606605594,1842265156787323341012868407067,2535609513438380704520614158108,3773388737547332177506926927645,696981374102704069735262414358925120708382,3763488852275622205095306239775,30911541116865416832086569659440928,3763488851832612035582506213154,309522645611292308568743715,3763492480381246611295070232356,231611678213731868733637160851224844901657530117232484025693745815859221143344,160191284663678515975019082395018633010,631635859755516942799583328910709858901811,231611678281141607424619489626891807107516558926758100088364457615105025023797,383169560621908991149091840032848311675872798493056823,25962752096817538851017276697386808,3050424501787622185336264335162,2218597719509165467968665034555,32322569069099636367164,25680894486230087540545,22433835080338885353283,2258205755103839591112614518597,35420775183421597589319,37486918810581583503178,275666375576688145007288142,275668146464145609403309904,23319422911065019686738,35420883496316345818964,307100806844889060970700629,20203696714369596246749858442813272,308312981777786339131891545,291385954105731089848115036,309522645665377289028509533,2535609513290770771524779253598,2971186667866800910915966476129,46773628005604124896119467856474943560161574461283,28272909954657346947742864343247551971351496472653675071140109961260867430,15543196614052787668866128528814925651434659020979970864111579596066583649909631524713,309521760077484977357627248,28272909925034448438106040482509016803062399966245603714398780681687572385,2535609513438380717723344641954,2535592584787088904016773521353,28272909951363928235272526737682345784871335308497895402033232140651372491,231612340956633977197303020557926886209416488847073843633255004709564898516940,5709682301697571530745411503067556399972753358,696982702843971547809843369277776825294801,28272909925027819769633614839913962741962115924231853203807779162698981330,231611678105882201604964683632713865650674552857524051898038295620603282890725,7578411578357063996823163017061581609122364000566568779289675248443795041182163916981898066773986642750251007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3680142665283572189262019847177604994423438512928902686265677950906525055136314011585243865677827918953903817627043824445154076173945843077086194928299364816023051466849265835786780578623230194852066328355073436598556430194526054105049167471133520613799862512055061125287547287253780832538712565306359091777609450534372739156879817492038181754367384500711687847993368563040851429726861213052874360069775185997320324598812779283921710286614760575619011764615255344438918572571650780698508864013904771424537184268189104322631035362473547013316793673374483905220824946181847983436347816580413922390706042304682678592714015051994717921196487293088159064667520783374338968418911258891155064758383299841578926070300088207902366109751738707410647271761188423815652619677561607595729264220647993383795798003656154047752002038914594902296239374072556703178163556333000238786093152036430290673329533679167569917283319830088805283754380912639085399272863946282188122571045682473063566245395999171827696682534212152125320119413680512839180714302967799074700256069060309733487216114751454688168521270419655393483372831363772896155046355853105648110476998703806336252028464126016551153191040195966459219503431971964745193220909613455209076397477995330577383328109845314963995008608393967618680611629831781164944261777203891027947485285984335009039060496022616645176840614944210626908292568418061809871578786528828742939915158410374000247780634769678838676382063221375322480048413147383123817936938775855308926532311716365901400201174878311348815866080789485689228894724956694976225650589410994362979391782500122480863471731242974068185236678096247020528049040893899098852652266362806980131275816692367561828892303019410987832370812325486184026987387082372969944193994894973755391900369869163504048735924498450102051868335163107074472805220664303703054970989920013372959657198002944548413570155613051614582999516220652971798305962688182933203563273546566458259842288184994273392932682575114115365684492258984786492411271614642772125729444250326371812762993295332514180876530770112855413391408326120669231450639455194531378217100419444311287818029442016537700502726370597256083340853476097708630073211308295595313845905390778228174863938250382218421613121759361039939712259338149518250369307359329274648266131005239667103625019906066566449187873571624413163698821626629149920476868672089898480027114977028688011649282514284737297657733546303878034359269533989728485161010522560267773015445622182710921384912233357926052593323669255759243078627397946831735786574391723355350110393547304698298572586014305421276437808297979716822137716769382793587244097279738394184257296799715002304388628047967643224818039029042627349656615016665994224207738498979252869756484157428927762011192788793513541129957555874034773658355409602595835085362927065373264692060296113133602791283085087792081311316379398463024019423749515382018070554420183655690747690557325538878075896266439684098941725177993337594344216499900669202972635635845381043788371619230338277575992499172603996791006013517693734934329855236333088959277308647760500848767872063921038250806907141817690491760)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [109672425284300692101137159970668290068,85080734143406172115689785660422922328,28272909933255342507193800335523154500016157543733583280260257455602049114,2466199027616472814692344635524,231611678348533247774790416634322005532406914362829081358806296084115742433490,3451282952243787320279188245815670804386347910706597875338939594613030,1355845140529606680952472286009100484780344,304684285785520993186750810,279289021235262444668559708,2535609513438434796092506743138,421299188211974795469459446143333498136231609942400822362862690659,3050356800613450073411470664037,3050424501049698372592063324519,5709622378101785280895357130144215877060174187,213351478877943934578174558548930470258,231612340970130409392316403428126785811639990008768380792976601770459449434493,85080734143383198392956350007671038334,279811905220486822755186775288039219584,2069121502376488464554942485811740694978986,3451282952242904590874297196140909226970329817344785123488740350992890,2466253429278373500602956259837,1897362865828234796101714361534649137047244066791587046147080465086353782692815359]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17982024992981116299453482407451096768133476486965346957137097367677154887144238621634362664291357929993771547579041438317165387269764562784176711471660815763165510833334938724585423186744432425997186325426469215994005412147652809794372161864287089447693733863864740836183469471530284875075489730356745150103186795799376927769754800351432942944962947542695384735577738476285073076016081056513579174179466002793105108937271083770699644667243435710516114654334586703747778662024361875941783799737900176963934515865760041579551063384618518789597866933327103360683963693229215923478777232535994884154381626594529606804676648064001075484887789855207143994625149702769568507737985792079040045370675016171018069489442179232696219965603767081963714214554759828026037669215046718781073571697479193057301399853385399052967643026200785156084020971215791288020677943232549351969610080677541237917012092408722274437004836160610647112746016716042705393920760109579540090343958961133788122973067859322939247519314124674612356813350516280969028283288575596976881116827754067676556727965322594155226913933303388025137849514694075912280034160742295477145632113023698876757916109623517290661477070529603609440599813549467034297065254026650013404940536077143736759352917956578505954866079411632139354404126640874248703868061678235909497752303398923001524496005331207076388657421098087790905275023718638336339447214654328988981963463440247504575844115986740399391555247524959394832101810004395143548140330429658718568063582318208456634062527259437786505452048237189679558455270525094898620806394111466148318658599733316512151021126497371694232739389738703278050265928430399379072300034641854995061062605777404572596989259690059548463499324788342657941433398973047169804527139392553128699422076262820840161366181515857020842929662296836346397307480274356157829965658712950729302963392747146326055712086422616305547019915743439390116893157478349821498113133024332331139848014492421872151586800618638027725437213824013611213613459629620277462217725565663250458871769328379688516942674365075576346904363709922103692159745424585225462708129819100794534790285945497635050979876294532885867899451294242040466028683983420300375133068046944901517789926645556876491906897724633128697635507242726337579241987281893641956031501582194905189006344638462942904893196069042864522235036177655036597093832623436751089198028166129553828999912251034096952125446797662287769313580898586054572773963360744811432259307262925710973988794491027876840041548787458213651074667264451360007113664704285781660581313868446395939442440086312250285827104450518579760371416286816851001778245080791686240841045487899608076936662717489861698331078770564232376178969705657213636419549186060251269444353082046103690281738094428318073534231924894166829958612906144621611213971149588260795429204616634393091986406966035324986818626771731910982623610102067366957)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1897362867153814983175669142434770518634925188877262106794217940517195022794138119,30830500685095895032000235791360520,309521760077504764539871754,2535609512110035015828619403841,309521760167611957567562320,309522645521213707139392086,85080895838114635599865763428180501103,6277847101230105617320681792562367526700297711488789226233,2535602259293131190792571593466,233954512971094263882655052930997035772,231611678348552993628905254718300331380657143655456408237173322731086072947457,2525699946428766116524559082243,17039707665120274088873382851348301961787220745,231611678348548057316198725122751316025733224016326421236292356995628405793546,309521759915375181712630540,3050406367162404153156858848013,855683115125493138998285067226197809598839353922789473591011854988253057843709079643582723930718392754967,301050571432061099081245464,24795018356958080574234,231611677620542276722306116934522916239301367592859593997420349704613531656987,301049538324314381729178396,696965421338087841423958048743962008527646,3050406367162458202950262367008,231612230528669384855149396257186773851707428588445424167089601796333609329443,1393966071762413243682193445886827522007845,15543196574248815254807603150390784002312787024111375321251688113017966062881822876454,85080895838117053451504992681966084906,4659313303521505520550519718565833496407145732264487068471,10972968550603923992478006673278454491239424833,3050387024349236269293706847043,1897362863067482330909131243953173909902250280250218536105528783957614903624409941,7009621681846583603112854692981913333752688550399107470531851778221531723786510862622401795124616056782660447,2773169452988929417928004313955,231611678213728574711489165524879914100379758724108233877893965487441020101477,1812555803146926324958976582502,3783299521305122741461758976872,3050356800613450073412544406377,2436534410725430145571917636458,19148912316906225125729595191337837,295010370147117773816505199,25070177490018751505058565048181616,2535592586705838537842411217777,25962128096456822802554302876918643,2535602256193555731454431830901,307088411101245885639861110,1897362868479098577923582698419563219738162788637536787384797180930886559440216955,191031531319292801675961212,270822702007711306288636797,15543196592341770936869341886404823692922405536353927175244699667452675937928887804801,231612340956637269813502826800924597020135463379886561981833434151331814089602,7258737058586972555025191351913876022186147437269775590281,25962128094038823589385652212343690,15543233679287220640655491524389586080139387470900850635778103202525894376005487731638,3109849250008075445639591142327,1897362867705995127546098051447039539769881802313455619077810555291854937154036665,186099059659935641976637372004083213242,28272936919538318843545611454547294076838163884446152120534463111662314429,15543196574248815254807603150390772037365105120779716235453372095060092575246777983934,42959920545367070191233538818900971603200343546527918080649945919382496191,45058051434791401582613704601033187367997169824354600578491078142342374336,43732916136207613335426231475475998481126556901697886359899873491372909505,45168479376340050603212660694829619747984698417622441778301953670998270914,43843344077756262356025187569272430861114085494965727559710749020028806083,35450820520058936790504524440743584284365530615669077095205106786641322948,25317301364679599437750147104537933926092918834468547934475421953810499390384610943941,85858135910416315362473338918341432199963716859538886898313324572561358692993954871199375277116498886,28272909865788852138953376471164690795203908576324772451387020996824474567,45058051434791401582613704601033187372651009391576345283642358493086655432,3031252380863625889291484210223468302410157812809385386474641139042541260561916873,15543196574248815254807603150390784011448019794645396561183268201222847491935268119498,45168479376340050603212660694829619771911289149295605655017864559583241163,3031252380863625889291484210223468302410157836735894968702347419489535921041384397,15543196574248815254807603150390784015833059978976690119434799548065840206177871537102,15543196574248815254807603150390792995299119740044219238286526202284311287345252082639,97341202215527127965428975610708944373004169519784190804768796728758995479107467788291675362160681936,1897362863067482330909131243953173909054713070354798162741489400366895007218738129,290166991725762402598560723,2466267943766762339862671664084,56377825827973983314901,156867889700095795934810904444203836374,127329866662358432629560272132592716047291085258125414488138818031577187706942764799140823,1897362867705509799137336788937780653943947883636513051365693354532576003417973720,25962752060549764244564007510254554,127329866336246294567383885008001204530094940837184333520095388693878337925853925773353948,3050387024349344368883466544093,308303093241988962637882334,1897362863067482330909131808034265839554640588853428517702820268229946142897218530,19959772940112653673016272932676581,5174273821584839267129660755574919706605921255,25962752079892577376419072032875496,25962752096824622490822376517247978,127330170300718197059288178692895652629703366697890241284598483471326740510682759153230835,231611678281130086883825045415455373054793631122734698043302487222691161875444,2436557382677474330519436305397,127329866662320436583351324908051895465460846881514118118403065304219078683793548477637622,297429254335577019732665336,2282725274724244431768585215342887441785827877655769304019079223719851284530897915,2466273990020326920764349260796,1822460534305670535827316450301,664292329748109851069134687919590429303806,5274040582916588041519423011202047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 611768164021864073274737058352778077196443490661335714923071700737636556646970280552572859795378898533634348199281698824390061385790442133946769614329749370609375300800441443548603753759651100315326767646154552639806472493447159831982915967259518376823736600984153655277058909228143576423749747340630486539512862949932701185799618473995526181507021317312572870576422108485028093100073746055046564358266901113734135668091321606843796736290729622707264607834537078573869722146416506646003075558823459473316696154531379020378047404265551798597358579836549586559960792762852535207254108997482169625179291885288454631311905329690381505495375077770393360461628484274721845573604162553987898410762586292177344185342589776629684200268798867557000824393597242492475331532316548218936048202929179987038513888640978036519724031995614243693656293996039992109451461490763860370698253406049070499567278933874320757389742374388074146673906397197155081337580078116167536863378892406982957306921151535873036608937674029850365274749866178071609117718848446122476929952482248345409382308551231470606029219393690176927475273279454854118132504585114726547629661451630575258036986174905346825693173527372753334722381346875781830827865215667242133974667337597882406467688037571069004130725703514881758215136662449605194768792144485476390315722552548625993622771376912905491383758480889843697302016508309131088612913228512204902650218244519955684220685475043535256991731268315927623112267532045569022932255218678875904075185386734421048783467113160755669434373968127442991430661451753907998973735674260763406024948767464624110794058847392333768774416627755621140691980247142460938194870811661926019829654661845245953013271640532362265087183920563832211453718472823530633053036964020291575341614431394474579019018680606764195200427999587920495821876882978746894867703789593415806968890308896076129409545716084208939522933938735865480762286168762327940012712735340100370626579511915237479480186241638897287467223905991454200309538861826108600391396566977485533583099139225348598095995355803163819559992789156287085780637125897074322681180127857493197077095597737209210782337295050779219047250960349334347086084701306521501410858918524648251883254940369323624952537465379022718572202125159914024224614984060340946171365491183205049736460448651642691661762950745946274274828918892607168473353427843239970238484477720031268413271553099857124729703167343202790566902227354534100947697850062580130756977732814281184766104495990446051875040407502068220583313753977235863490259810642436880180444292763148373125257056403901201581594377420877462377445623490387201580601018697063382392642903510462818373813831496426579557012650387955273495547742260113908271822420832692662542994303539992335743621271622228184411412453155085981829306652024171927214998549687757685171420724768181042563808582299493424121556053526035845087334500019073419347835253818753253469751045841921850898378482567488238783617191568109332453662768329870039481503534590740637372805310460871233244961599296597623383340303944098002253604003060200700090535525021737031776921486192911525176691808658475053201121565230407969897399447259962172030974985774549530017834011184303730345829)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [31732093114755835896832,2386991416988733892787251749890,411052931922660649335399427,1822468994720084232015351915525,15543196574248815254807603150390766043380667501976316272073565531306807282632904287239,309522645683327902709425160,127329866617856274537104753847486659756046012540465985384691949484127568197234619031921674,5351970712616731244631980904452201032850840514522183540003754347799564,162184315222353895374032518914072781837,1897362868478801955973638627586753096388816683535322104407416829410489406696891408,18255842529252478087832706872779794,3549170796561998867,2129479336930903436314551297045,3179170265873301733925773255703,127329866580802805760280724976768697248849141390406384165262429137657907786490861304325153,57423921813504107376559142536189617989892894731637156255144544848247911152787494395048597480113830056729812083762,27156904261108635739188,365111831775401148487541814,494461876635448870141305911,31879288760580645823545,231611678065387979150329053172129873772050858164259392044425804149321384862778,22433835009961551111229,231611678321573301107934039930205657986906230949743377329518876608188707152958,3451292827079328866165266903163217227951115907600670280179382886507587,296219591114641966700995653,309522645611279106643567688,5575817906910601542046142820508365289637422160,207399332779455278594049205080374754722567077498479642924887162947890790530221623587578975,75109576449606548619117637523169551456,308310915688428876219196513,25962752079892577376412467714368610,231611678267587579153958851632132486924680142583909579459309034325825045668966,3451282942601178239618332936378678783829521585556655186973158965945447,28272909928325458165821499989481396764016247953148004957096435770842850412,696981374102753636903678039636835883295855,10385831759876343176705040727319666,28272990839430849871962499793433438468973632272226822313076982255868355700,1065608983126449843043044246157962888101693704470963327,15543196623104787540606408507699972991825475769730990721838010555339225113946376545410,1897362863067482330909131660914694647314064010139337447244171223549855963919852675,3451282942601178239618332088765219047654754846230268486418471024010381,285334240449004164515144846,275660767766421565703627921,24988928965839486696641691890001048,85080734054256347578266549797810119837,2535609513438434760912161186974,19489294688002412224991761384067368222315981143350161416738221546317915815652834354346,5787265939829797016110728361264187385620271171781815575726,45058051434791401582613704601033187379297474077221469046265978735175836847,696981374102753636903678039636835883820208,696981374102595161235836397127579852612785,3179184781838457049551477843123,1393956101173141972194667794860850057323701,85080733895756500629881883407323931837,297428959638095574791595198,1897362869030928183743951938821540311229831202672804733347364634730461854306313410,308312833789489389597861059,1897368297116705107861520378713539724786955208671498759713818414403594887793386692,231612340956642204719476616398439052475572351458591796141130717378852575683791,37635645818847963882706,504140220032987095787775190,3451282942601178239618332891760852172509459606969079050612895990424794,1154353441573780585943640383635888039306466,15543196574248815254809254079614709549488542298205318372062688021350817684976227493109,15543196574249036137655589254960105656754298677781274433415481887173561380482111677687,231611678267646818121540486018842644153140830213995823851240833340294747301128,1897368297116759026105131812220041144493246977519609681814846015135371199289140562,309522645052753585059636570,25962752060549764262578406019605885,1897368297116759039269168270789689481732978659906930781615071284229134472912479654,15543196617671290457532259635727947172180481990524462530928171889218954141463682491827,1897362863067482330909131243953173909054713069025489007603970462585644325938603444,127329866691963211428104270936083891623196364702148637505308314114203803914108330513212853,1897368297116759039269168270789689481733005885819598142093318709112017757164971504,231612340956635616072529813303912181181671127548366082989530565235410224457209,290175255524937218701305338,8544987156874821427430932560723829343893111073762051130850926403757546422260716198039265167189503]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4280730434380113333360046108865711717649108383612453977866804913008039870706794021368953049314564850751266380652641409594108604277269211554268446470051315452787507813200956912394087429167370548634120087750117483614332880490556791568962096926514271566483879276764689116342040698301425458556079836462408260081050456307639895203844081756219289706878205214336250321202924782456622647908905246044817873113580862730269532437864256081125512783958049708250627631696653758018249105870915401225568757519456346122781347883263804675043804069644385021355974294080589490254559662725472321808692547223166996890101075876382487253012414367495075230813034455185764809998680579571188362382973742292735025951686074938853675314278037479846539260483075655423303626706820712095956412988927246761378402234724920610383575765186489339105495394364421740036809848788393159662124797150934645575527970284422304072701888176580872578553525943465264531644718774185706397331731547953940794839241573137056168842861363896560306109839765588597234805651565222370662369932680255584393493165296837480340957631008718372932888243600375731469923802660004319209518852559186906694208585225352260959308752193095726654075650322609190763818087808279914834938846332993314708053621070977926596553174606191705582297906607544507262282525824349673519068418233582627539849295695052914335209366135249250074227148343756179957647515926446534998990051296108507465411417029777009422063232766625156451602916578910102185819410092428622032260892682003600640928889000064328231450100386894287879373633031217925781238534534815624496080675913367286472408941246035766909834130561117144928890939581489037961763407965024328072504245216887124727099360374343297083300094997243801161422025034858383563777827415490417494633806751899040632093054155536741127402906506242129735078435655839701966216857026188197649100583181082265776630640609818004821141548365848426980413679779453113254633518940245531982104275010938939781892200296107934068053725700194297288189422708388921518363806180865492343076491651430936368526780505525786890877467515351024759850099920225004632141328215846870960806198762206215138460138302847772151359756678084492349129307226501513296208570371039488527452664862126519545085773363596955141606656345892053156812468851944258544331134297227448213146485334414917058109482578839644069615150303181832089255153003563651096838552315752129863242617254359706847793067758546291456847675316544141391866268593963743702689110488443355207584191663817087600801169605099618980148016865184794190608366211822389198463959449377980738435143297327132610839328286699124934289539590751656449525924922821215721582085536685053432978036505446081840609118136638425839154044271075713703894838450613002595794117956578992642005209734239541951616082201856320419509919676296777107509587443153005186660996751714918132988847718688761785464402409948645842472659417190602388963859290141289463380732432036802914865153327727298628355913942739344175279415127315594669020981871895199286339562139036014533608151493705881831666655933294341138868930026848239399475594544107289840081394664417370912351754)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10705305153068445809854951394899218382052959764,231611678267587579153958851631767512928762985302719655366524085613351826007606,1043089252426667965432183894783229191087205064721526214000846930292325707821830514140467078739,270820635972375050818725460,33059303885337755952726,28272990839433059681492571097458742286755911042112402614850780639899068117,3763492480381408787072150283990,28272909931617471812838145449538144051868195421412360250962904117215667927,28272990839431652531815010359084227111570299052544794559581967528791811803,2297839181240535331790813046495,15543196574249036137655589053577883726317337074670119165151965048554731588594462271212,28272990839423416876252481011047922479825948794167453965478370158020830961,3451292827078862987520843672955726124426283984541688975475498432767734,28272990839423416876252481377047861577108419461669858264249506368098051833,231611678213733514238464201272459396309911156544515921177876277481226883737339,3773344007291898349834795394812,15543196623104787392297079541654414275488109908299969358892362811088520601214951270141,10385831793732464303987615941830401,15543196574249036137655589254960105654561912417313728872371105423789500960829176981250,30830530399284500387288126004832006,1897362867926904948639289711943606346178319749447114766737719557895743478520784647,307092691448610669678831370,10304702135968403554446448228345613,127329866336246294567383917928137356799549998412649125943573876349375359170824951508674320,28272909938199288365697818314886541249884530236792450998040173899802388243,127329866336246294567383885008604419411654256042128480189939295217499645749548572372838187,1897362863067482330909131734486455057389814419207976667399682267730511231559051057,696981371100481597020858298937996871640882,696981371100481597020858298937996066203443,231611677620542276722306060052877763904037178368434598317069629208970630735751,28272909944782712665771369099997538971693143447286897452148854151892084734,297422908529473087269971967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 18842192144213341832828537327060161618363790087745186076345923854061593271724657620825923688646391462912551809206690345261100160227258421843015752007165706622931315556561807902489444782995063645942562016929608908416002514769072224724158010670625608811799551467357575090709404444045559903171525196291437611142806190095047289178390422627407189866968467258768436020370907848660250367866345522168097663034531249793473078506359271763622608919951192052705076621372679180092140998197039342378954220624242878787095443190790667510034766340980155973261271121624055799525187038183848304321600404109214688576080449620181890501880269993943782998491376793488131210726923515420239359790614245466850504536476987596161643869264443409983992141919824221073976483921827383313636898943292808963832490713804148326256942624274796311357334201145076201029816081243713352355031023151917623886698819465135304420891396652390166358401497597624148676546705429732822798002640158754005285636413363996853966017119251628771977169689323264847802473826900768885932689561975320843984303458778749809726685578693163262404461525978556687242296636149581576242232868384100218175572656507954363711366147601909776683257703686515862387069677467269626342328955350192681130402137067905568230162372233949690791169194614643479487000144948363988704608387539191862199745784584292687673510564638446281992070622467490774333810070708880214643393142927987211582234412015573034815127642977246038503907783210630953046075601701700335112670021711894751063986032032294386653185581767219287163183151494337852495681378951274167996151353801570819838036776067529075536609124953136720990398425117935491002253250747054500221091599733272084099955603884989704778670521498424836457456161207646705301993254273077549416347609296548329310204289896103218770658709552339255474614043152317077996113536238361198292162263304200887987477895231953121293725745513348147932566042200917470885246145589412126992519793516040341788866816292909399851886725599233845520615078236289809413125374636053410137374337147085240873906962399998453503497462181321389063450533828792658537820280786985252759061882212872610234947961117113892903272798277729281600220002219153681675222256880400071974852259191300593473686798945765549583334944166089491491746841906744927829040466128911192334698836686845018125405146153140864716318583006148196016873578546439821318071790273487965983879736893732120051851011496621490519485889188279029728164092986903057874344394830116647834809336664368617557979754378437813875966315552908363593526669235146123632081025598321090614128512047046762152176359969131298654102371684536051852953152690956956771611256591701241213499324842128681328369226762718410846651467957063389071987211805387224467249234606814193639040409078046184567419390823862856299654230849685589016232182408982843596305454529001987320784762817475889138349675187848753366963354311627453283227261496791367276198138489)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1897362863067482330909131243953173909054713070354798162741489400294811024901744715,28272909944782712665771369099997577092623078258828097133086307023988893785,231611678321579875492300335256514181716814164827268982048686185176655136204890,231612230528680911020104440631708318626698736121119835064207334705405834995803,85080733776914257448889284761886828637,127329866662320436583351326554962670697960045820063382069298415957319065819650759657957478,15543196608627352526562638443981491761330228785140802170898629052020223708989945194600,231611678335068082977379779454415734067381162709071985072341580726250383517804,37486918606071883737198,28272909865788852138953376471253942753396323013069487281773382364169447676,231611678213667685819657572044625958283526883637162068030825437243287033260287,2069085621009909248112654846033200644270336,5493098630981050552394510065196872846688252247995759733001,210377887775312065143253265,270831410996936424983111961,307089590593983898610051355,33059159596418252712226,307091953200501355758266659,15543241089980600477634575525113295095625984102716640133778661695163630487813015644454,307100808070002297348991271,275659882034475649077094704,67131287807917754761388489410360650039,28272909946426008198212194113759986703305400842336637521156693550923950396,81851853264639686073253584155346373317814205032766,10304702129925102676027193198684494,33650104151658132121939,1897362868479098569689431194295262651514780979177550535395275547675426998218303868,1677063053379051436210694219028775306045852,15543233679286336556564915672332259717302906611877200557463678671187147785187275745741,6228744399351099730069626813832471977049892608425245714898,15543233679286336987930644766779861088511211648677128301016925304580587021394898758135,127330170300691958054647792401103829426848964800158072592556808708280460201586613704993278,25962752096817538851023880478271999]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 73642533214198521028075734123082158446608948102878817652671207594704725330539566143704096366569902339608568873844372411142102425923139497396122988431059806564389543023895944931012098477812360403472676653584614578596613245159090804101569088669020862268661192157662244974451822037930571442082051214765909428643739430109730022064889696742387939673948781801233379102576299959384538424471825633112030187303315206308754300766148189220023017451666134802097610428845307257712556183601560711183586742858229191639130066945054309731302788459119028625485047929937437423897441581424338499062800919069802423363236280978352479952078771360743506464344153632321476495694868239685740034050423101191157959025191426764337785775364163636348573191419940048303062395232439228500582779598437791952644248546098907867841116210879814929694662570913492187361929691339293820336556743135389746316167620850565196102425641637019618042319339844773169744348863961581083248455928858443962350911580746676568726188409496645741215465075465618395872693156175700662638840942216867065844872141523358695108387581558322382268040575682132926716026786857511087292090861480360864340539673266558368974875882300442454255792018115907506027859851434188470883567571774884870542238617498401547121427851822417875798885602478586732985771557548005013115176590722621942458972732574831269361527111519610120879451637115379435189268121488913421381797650479289919302789945033592334677455819302572589947490244829983025462717374546285269828787860502794257718155152314867298101461233869531076715085970521033146421810311830385519200986470745587536787939067298210527969984644464074560605798370200595085092315948893784215676428801069010523801668963208670969778715829761987701948741442656658999998304892473665280990089452196893610089188293432432434911130046145447884743755992197244065002315362335830798489200062715968974133905298698882061402256510924150922904840527473616222258003304952919165235915280078914458877269503982626203412538171078164327961378571341049190834839775130679233996351571462091931809748221960752390255969400785194256969264295265960905890008996924156803085583500640516681402220930289321787725707527073599326032997025839313952468299037793398102198762789688747651616694712799079686980385488504031546086819005570311613690900639612958215485547279108675557577384673142214275278260247627167923337706331751944321796855602735886887405833915898482388617182169492212686997910133465967407457697703893590502648298202659515193825286314025981713846542302262634844637341114442167339362068957772049376303668273130158398767326643123876443777509818052225253015397948084952726437601851442023658577056321437853396346037674435064340756981342473377840623744154936769505452651439392502572182380981690168209787176609161042471831153964219047135964077563598368055641830407393179485314131152432979929298069146725954199650818666281510884380684442173662001717891160669670764831675190424783794461634425942433857471577100677187216829202120136013914870170)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3451292827079255405154893588726409417925236479796384334168240958647031,3451282951439435568744802058408051106848183668295485846510436080331576,1393958760278249887178221021078019966643002,3763492480381156550302202997572,1897362863067482330909131243953173909054713069025489007603970314957622152454679365,270824916932271175287974726,162183666145628870042725544627421129546,2228552017807249618943146273612,37783526016212301491022,28272909954654937472508595780556885440300836197413295927551010942340737872,11419370053894945980398905074814431424039136089,28272909946419378965763449038762847049117125542064815989271575142379465562,2535592584787088897419703757661,1897362868479098569693850372002676897334446688607639021233253349763528193668459359,1897362868479098577921373477379752960511851145568849763252851163311522209174825824,2535609512109836822241314646882,309522645521220304209161059,1604554069186609381545199184740,377257188628309956755491302975087373347474915302821216781676848980113353812837,18700085450535709789930729984420313665031180198958769980621358969370893311059775662950,28272909931617471003668526520051107259599515301965029527841959902708673384,31731696813386354174825,36749967916137334844266,309522645665370691153439595,33208012896797813877612,272037974948632716422622061,3050351964467305641938741144430,272037974534283957713120111,308310325320560923475389296,3451282953047354520907290861533489475692301662511435075538477692922737,301049538270257989645085554,259946060457416992473525107,1897362868479125549387375679525060606938103505264161493356976704291972172582136692,231611678159783994389135429955584503444937136033003213282551501738899296660341,231611677620542276722306128910432574002894369075580990622777861077149074336630,3169280050826692272139925957495,1897362867264081118965165825681334443521756443498633077491384867279907432386440056,231611677620542276722306110951500811439705079362712079838861323282206186974073,1267801728500530172937626364794,10385802025136883935279261779667835,69128050518095655982700461599954774908,10385831804610435641393031767042941,10385831759876785952599403114965886,10304702149267915897954249730960255,370025925398391832188901881130794470509042498173989790190845938599932622744448,10385831787685474004658636735687553,10142413171556249846133802480872322,10385851542738455350496850518911875,10385851542738455350496855082740612,10142165521884764038231549381880709,15543196574248815254807603150390772037365105082664103212902269127670695547589590559622,10385831759877228674463770556148615,10385831774387289934847916773256072,1897362868479098541715853719834759934880288539489874697158330362096147765429971849,28272909865788852138953376471298544243793384259352558718012401326097640331,71786750255154611560057517348058442636,165508440006055502898292060618570378125,84415389889574636852173257515528235918,83086648671663730686843616574586760080,1897362863067509294147410773183738973196711448779851172229473889210890097081101201,83086648671663730686843616574586235794,231611677620542276722306060052877674445155404096034790452744913993576074128275,3451282951440391968683864331953045044573707646498055575032817551059861,37635591797640520969110,28272909900345251409815524207589474012905435899569800194919141505963568024,1897362867705860304773288039644935821403012841411892843376435499493979999800568730,231611678281139962120291893834870929139987912497259575951056675348315932371869,28272909951365736040503474067026644440433370579783658667682313817547516833,231611678321588109643804459557082271256032167416710825406044467635962686385060,15543196574249036137655589254960105656754343306497584161933097016096606805146542713771,11329606212650723580988756246686745880085572524,212686865177167964631703080961911335853,1897368297116772520888006403430792857395464127696097917803879789258599062683003824,37488107697127642147767,307089591692840209402735544,1383048449667219958561228016514303207844794,1043086265026529645096008785985548077540819031948801361813085549912530221460007186892360723387,1897367392491075280306721059257233215015416297378665617833259573936331857805093869,189495696305807996114333669070418907546341980390476312263646269408868592264855916477590527]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 128818936737704524365264126656115946562340141228563732320176972982663265878044283084893340125573977147427739421197972525822141823721490607518247564032415676760571809042199814156291896267417703428129894159178252822838055163602553699873377915777481732833893741470689617359251741050981334283887947231108453476237153290455928001196043431025356994934762009883141071379055154635095253896508528946204499221222640409796941028342301613157801736854207282311893832966212529585043639671869546675061822037597117014841788357522691274308406132453007926755708806707996626359158714105229828773403782225492594311453926683865783467803361452709091267048015785670492492226570540778967265097690580427878320168376558370091635744333698437558075163401255062449225894018280260217891419020197522234886018020824290314387371683627805456138214124935199707161502928384101353357369546232001340167417766889313043144383874634510425688481867907931946796040385298101301875070648368790709198793544521555469340471910466810050158983825867706691364537706559840701935298208302610575528010023269586423186709732412920173367308323799513459358283889441845771192629122893771487337171346828074864199011149870824289012465802875376624262770047392854949325065848078508314056024759689116521337492839533755341046025605146932900716159691068027969653000749212528700751622452711791591423225940699475482039924625219321038681731106014871993975903818009956809137491670357111302235302904297270617038429948249342848997645554071933411263154866882700349254485169871889549386139799150550511282117017648540647145987155161103922954785024848653747851230707798628478583006989457066279091718947094891528419922844944645319348079504167565183853434264216068452729717277607583671809814795151162334031993052559822557510383745445570895973536665008041625102835784042935725233930037512210779232096548790067077532152080423612536911199800807537370911473306334111524835750230085199297538346186371900493347813846123210748132240158733966806453702446820046967518891626325772646426271649739827301607286850756714063707702763599213492640282091726297853279153913403771140548599776128873330157802169203979306672042816156211690054235135380720693445314816024733151574055081843153958838086278551522285204138180922777750043034808943289270965727245220222386122661799987275284632286652976112736478400224364002218534874925128290058867197852614048214826081643572124782719254753491827458006280614745588375654618560054792498319276535512598884846920718006664149676643178912238212751446548875057297255284654616158874373359156100969525807164063916866999853720490322985929677136339472917911354006334749224072703911629439209708899510094164224402634772617568741873812028856035096121425098895756919603351907012974311371701258944223432805746998187115114482210864084144390956417451706676581947530452488755038872003586128723752365387414279269323416418690113817011495094467232842156024476439455145215964073172662985501911921098771346293581073021329595478894234885926914156457613651972863438644524629936451909516129583291954185718145753798156944672341535006342863785668110111615937121970940529447787532425234313458401935721867386956296010497794262327647773744554740222002768)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [297428074212398826846366788,36749967916137330682955,28272909946426007683281719030523654296573926381792944601229424738488462417,231611677620542276722306119933159346691445531928637365625203602989662459571383,35420775357148730797455,28272990839423416876252481377047807125283328713965319996899068019188084113,1267801731894731082500184092056,28272909946428418727878225868444408324416270857505330711152695526336408986,10304702149267915843911054202645926,421299187329245390578409809504682130553290459931868885255766060539,43204940455252689088643248104800038396,85080734004733911041550745019358293503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 73676634892158449574011926442539154336371674968878244403217249052761724386909705567986531304715351315380489737659398825061162334911712717255039839146560165117088005074724820082318521263356415451339165421507615874898787692034028908055380614972090379068527337829278483167839247954781114652346894908173094988179741728834681654164537910754154830763201838145826688162462938923794446825878620219844205427134049764715494991364812366377959095516073861654544746754659866760318046700933958046471877506463129871280805036894845521870541898946373853594436906863990055511380660137067197521492193674916727360501848125257620335702293229525664890107563099480151571537120485203516924960060311176327522282923911361019190609813732275131913687654059063222113439917750439589372017707401451617381689764622169716432701728647213781871123915887482235043642603611825319414498326676499249682680984833269462420393669859939055571106204869599104032775916849753551002482243529449854751790852238354758798474993552910335686763230796525711888831026099596218691616266088503488516016056324784944581705036001962643546831613410152250010495038170370982354926384186926998163436566228068386571018475928954024179969556631008213573241112144010891961036538189308712262185921171509592495767836534655320881457486719443655947306722564634944737296409510793981008967578317756779511882869505070436839906154809351159951760983924971474956615052995211488240143150880292399908166610807081497494410393082257179400445759914396383222648840541085524169749049927044064057297878660629883398387506502542330941654313995409900296698768010818965557552097154256775788590876490867254066594166324738414330223400220204582876942090719994646893594564802104888909553497681229934391875902365418962296329065456621298262374611680057334273068771509746614283439566146265803666849168699115370358478021775289215980269909958471972142469410483323732626125993661688876268293642965610249924466586752913750288592440292197248673333923119359480070445130884442044742220948528487466342588902765785476661792934630533403675159723667587989535448237483333209504618718816607561322120775047651192432571340491905433099533418512868321366087306299946908446436320780095744105647688379070778497973987343405526386619239386574851831917588274043554654265944687883037560251157297602133131325485429409932334009446105730085004330295717940917718202500997859843669942012831337822716289255359176598957474425860147151063352165667318441223633623516952054918423014521723169899512037496025374467538583834069435054673620765578345121517962432895245882078646277131754705174998526587986971007704251358590562702171097995214699755057381248861333420891320719894698772434532675375394763894407797953799322652218227049495177358021733910613015193856799705161644780563614870426220313164488976840440508129544102267662651200008452023230529028519819945451666787342084970460656840804701111207341949766243558998938845978613)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [127329866336246294567383885008001474309182010735937666236948919658593545564249542233370112,2466248598592465264361053761025,10385831787687245000189298854505986,25962128096456822802554303682227718,421299188211974795469459446134691000897208482815133174676795076103,36749859820935689580042,168830454725803101340374023214653419020,151545622566535788097112253236117777933,3451282951640940390314854180171022358473949741331694417005029301857806,28272909946419379014809293387973239830851281562896168811760019678197362192,308310325320560923475488273,199397830573228532811082386717214158357,24339961226686310358480019850047000,309521760131525973862297115,2297893584083135722607916264989,290167877674017455007477279,28272909938191856179157418461988045712138644805936698934201878054676901413,36159672096968040820263,2525695110135119783458046684713,1238062155109366094078000541226,24340010752750362510993420037795371,28272909938199691007559985350960827095026490962938393062773440853643800111,2416739461273719729719708134961,2080014525801965721247528984259043729518130,18824027328157957710540156440849972,3783299521305122776650426035767,309522645683363088960826937,1306838495002627783661404677102453683695164,309522350517465499452091967,28272909865788852138953378664799956350010722096448756124024032068784107072,252572792570564106801779753887656193601,2069085620035521687802869211678606472687170,200059199197423565285722829818145582664,301058836564314606005333577,307091952930283179092487754,19798008898543603658979932391255628,10385831787681637027841510403780173,280497946928776286155484751,309522645683385077314596441,23319422840687685447259,309522645467177119419149916,379619974628471217819823709,388082455365773622042766942,323298781699073499511557004450059901160775124024995431,85080734143383199721626390246577942121,308310325320554328553401963,3525789855851890149130914541165,1742394604990721202857968245374876093263472,3179097727815043363390638796401,25385314061759374732914,19797890041791246993900453969014389,28272909954656745302376206284123150908213512465351851946986076510129925750,231611678281128441379047005939047346935397609980530647661353669891617398369912,127329866336246294567383885008000910267005121009675349854157961127297279813797804553416313,680607938782371800951978289745087764770522,34805427028982903952688093462114209,207960183584092935236104106,28272909865788852138953376471298544243793384259352558718030420123727376300,3451292827078862987520843672950274295557876155178976516779133046271990,13918333617189634925229214146906916055724406272000162627587559705072753870427444493712390278131710,5709682305685905030634480238137936389254655999]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3687997721900546525092571946841113138490785992056424612549343827169985327720779506417798934350736290089266517805579304029015865757987805382562330277504397496849084416009205221046355716935622006274413194661604838866498472679389071746151423693258385505727089245339349800492955470730246063021656640499887233339950256594705835442781274497869609294274438531716542918594265666936837853951589470760357422646167104085019533940849528865772068627841234317627299831598375585957618689550700869818029819347770863255351855251273019370705631193360592169931656351019821096780939450939250346329161933001867883871247508891468173330315868193797690301761965279252692953067499563959501685076334757845720590915585689093930401554014036850004855583843207824250422347547381832502715037185332507284518999400034610685150498486130400520968987299595077456045684113372663193329699322738437053704925319429010721588221280456367676023246852372934403839036529857038187596181639712216796087497697761047126191354226530022426207698138572318184983948103085964954328532209679437129301432694525317686587177588884736835765347338154288930362354685781730232127920909265748889213051098478723936836330662594207000118171668521504428723793997234394067341291870802921433941742501060154060617172649694465882652684952140405920900522116632535935411059485105997101112442753401685171259353646052133670357690476494017514454063495415595064134745876226332659282652672186178241051332491198228959355237378033163789189406373993348984329801178992662756862104512319478409009583504729007067147592200455563106657817475943945676626956410869884541192815257021445067724919769369852773376337184652097309265126384175790747171223684817736440316459478972587409912513275431422067784988549016861505661744090691719439920305581920110163783737353319332139925151140877233090448771685802401777110652004135811485771617108728875365259406685904320190049079525873121983273292637486235197982481459452473717757502626737580949079423776745779932984761145266573272120031799985437262939226495895784706156440121448993983053302217388257458898735895402116510030516108902906192596017849672723593278339517580186952838963651076792385189016346317845859946508799729366055944921171566393105436661076433980353550788932200327116113160146786632688475709234600414038402510453867768786127856597033095097145902732046630963017807583301600527519870623342817812270990981068312929744895312154667965074668372695339330911952423806214585495958725942889377255015072106313510606883215706618680550348040559935497435120403424531553768275771002241264755873392452662978127885091110722550591699476498423463128912063121595714788224110625971857178232612405839551782899528961318085638968299465783648817711112081834016826580779722699758447547227190689716264836889350914780188772842992241117788574710916349717885208769470048477185023044225347199916006473389474663491298747449875519122477682357350365926515410215302332963346909800107365311172096099935703853108769290578074240148464129435466378476441943764529170617495439063431872749717666682442593177042711075837302161975609784779079764694217401407154479539678880163266325580709580557169176359978485832386129646)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [30992789678531565876365894257455142,691536856232048340511687632346929394364567,3451282942601178239618333114855419102771469149950649652590081651683610,631607277945756658586032111525663819477298,3060294170850177880286506004787,421299188138415009507896780944126682826651829648872777734282981718,24771844671099974804638117280661337402487353376020834364419592257577889825240581583192,33832327020622881016240913838125401,2337507670653596796545680421212,3451282942601178239618332802574207590617541775977178508688267754254777,35340392578510287769905568347660928171977328479757985810266833460495561151,3451282942601178239618332802574207590454688280675110469156206543811051,421299187329245390578409765937238292512761247322336949048359956973,3451282942601178239618332802557853428940740552795494728124906335023602,3451282942601251805391701688661960417613808334832011710439806701842932,4697656368543311587209538227502369703233528970082297779763564740564987424421821415455668799242112683345883646,231612340956556631050260324443601153213971869318597230721679762653789054480895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 49766236393850879681493970824918859647367125590063617796118986782290397050260349000329605251927364565411774682020014977804957143286376993862056070993399561124639407495484733607991200169142105031269740377657478311152241827625267044016032199726003824636942686602009709246075923138794026317766002448469421291340814148882051299603822777279270726789438945082591981308670377578909306759987029071268704236881034169279011584785514687726247253222361513000654916231601278360378400792784042409204472991527790672122057583593491862435780036082490265514065489036802528997567694371184318536836422655425136250340767843076556279686879239477063102856093704782639738930698503434031974634460172585177033179952936243637710882384608642444468019882514673319252413837216450573971405039354537407088781289209097297314669452977808307645307721224311784001582911361764763824884133309066810789356339806086851914403813035337297363192696147052577833668985350424174477419034348374752206423927645444989829925860729418526426785988712096727797575771195690468955057289073982555066113469357256328728633656040408114212838049567739972980959771482405030502161529598853027593141000134571477317187836672046374580411237101043048333912338588900140844029526506811307803774168303017352897887610589887807394356283827874332355298298927996423047279211345035616309343935659226781506756414070290254655097500408562970219411564496334240756833777693907686172745598630700909512952520315362009481171318401519317698906562303881929616553854746035924718803047357326633864214697609220905328032212213280976165445522563418041489251422005966612840990881020732754581520652066856721359753846614099720892804427402209252373982528745086995994506380727351373002359638960944421208500600550282605256022236934289056786876277717333424795479879744047800161061906520796878424969998113909909419133987187523067303692438951323015701073457959859455267506861052995087193466789104875013239430186485480621352149625786620637463441998350279334106652011685961534491776141621034108402304809655106877774021928929108854736737668452930161559603396909554406468861380252083754893702398296013846167610109499830139722379227527721730669429876854744603778220086600528884069180303694915717061724582360371634053792226915819953733502806259814517083767789431391099515265863261837632949480811993550109770535768299866460998294434876438740441733238662863458378125257519613557607413586350446742524748950687256642962826836505468035570130324935144458389014663588906962661083321711118093989038221960287960390821174779934754711010988427740663594777208362512309647134046778905757429170179922063065679784331253805260661193013013309676574989938218200822812406915930608807164796309783724898497591266686952167378609264639218325813229094630953087377467317599184495381184349651935389587887454085994126578973007656271570690301007580627688)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080734143383199721572292067951686188,3451282942601178239618332088765208413830788566903285255926804409168430,51428123453277025217091035881010494067381483891715579273196084,696982703574049205384822085774369082192443,34156647478486546852604745595630140,33502710378242754949693,30830530401702795198710924717503040,1897362863067482330909332773390467474302757013378875296103122919060605097982472773,212686865177167964631703080961911337546,212686865038518680231740483573186867787,696981373615817306568794362842936828211792,421299187329245390578409809495377290886799138824048197208250430033,10385831774383895787981550281208414,459410260233473144847774352,25962722369331634563323470496051858,308312242935166704253448896,51428123453277025217091041197922477207044975506943816367322102,2525698735879272693659459171319,2832502324618123503888059151354,2990958649646598173267846411261,10385376173763369764460298434425855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 32763023613308448785698935416418002430854944711658986963064319257752823508671147831581544052570510301196119585729462025789631678497122625142987498063796020349707992826598304124259622839961786900162184564720341276123630342224363649455916343739141814277031410248836718492225453064223272321117687919774148485623282415552364695793126287339039252396312621643245724675750100062811831944805760740339367770554276693151731486922454840087175262662693851603832056943989696252950118729882230094644495634379090686314370415636518287165288654503086657079506338186525884126287658464974090835883367723884184552891726639536838409321951334162592506388197359366316518449551923407672523661548529790801866378609756119021112947568559522013629574685425605227099519902048457410331717064840250673739284826801203748019525784272816720048264062879719512534143823479367425022585761542936024280226234068676572539066794987561326173731994138579809192459878416409026063425931538247148074304662076740435708835162002076216774036144627605015441582552990091455011127918374927522481757970043823661408427214849286991328482410546407803688477233426220471255184168161318519593459041670148362401626598808836694721480522440155315043277109749150639042227808421685621560032081594061787951146633974396762461943703384151663960998691328097726011516800895391680204008447278414262391848284213249023528776492601042541681052967726912450965915227971408110366200864972817651144062720079658346272488910004813915951485567954998974433016798769336666126067142912508856332018563745865781264484559443110887929698346156478738575729031644101184937484874191441275435120157001665979359735177742094432896781007469257232394951069409750853238584246387168323067194516567819404227726716779434093702671996955322987575727780763156711091941252353048342802458568608948114749215613154388089175232989769723677733984968577049549263772011386354675753461407998683893233188317880649779179993521170562614769488570069901966995116740900488935578189663522763071966351804743986497087605086871148624026203825884743259627713330701752842407555413445687608485113958313764251827543326101410261070075716289735310517304523023919237023788750961809389640882118821000996157312474548476247758449857027034645660865487583983693567829919317067323808692316519653620610873997145656263708415278333551389731040399659537342752103981190899476763515503111501410971169918947338999684873500799543664317752642344044768211080024090085508928358282295617745546840274732813267232446580534820196189304028771100523800217838082839365985626437528625902903649484394911652736193480452288175156280919157588762868568223279559342605351476229440379603579857815331000346022732838002904067650002046393709703127752239362137661356736541610096975834817728544393859423831696578474388975588158308913726842817558483254859951160840785775984000934332604798957669755390589)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [24989077562166415892116873770611712,3109852876785516261938224772098,304684285785520988619191301,30107896884559181427718,37192960029470448071687,290170534095339431124186120,217631442927400348351378441,3451282952443771846406670980605432561375119057370030061415639735514122,3451282942601178239618333025636104756091456836951421442885167820485643,3451282942601178239618332668802408161308957780484501767614140597056524,3451282950033364780018185567227155207440999307626477465765082924233741,3451282950033364780018185567248939262315902084945515186775634469630990,3451282952444875365917656379497173752952196513773028942585222119994383,3451282952443771846406670980605441202249517681883877434815210614338576,3451282942601178239618333025668780504190265553957752778598188447609873,3451282952443771846406670980605445189933505036631496146236391455372306,3451282952444875294081927901408633517404679616102285960456825767638035,3451282952444875383876588499019308811839075738190714688117321208083476,3451282945212550647241214740552260959475956651600695023574010295137301,3451282942601178239618332088874128018724120474636991183497765411795990,3451282942601178239618332668802403507144990849742992925286282497537047,42959920545367070191233538819971576192661132923891664743049905845123036186,45168479376340050603212660695900224337445487794986188440701913596738810907,43843344077756262356025187570343035450574874872329474222110708945769346076,28272909939844793560549142709548989620793574345313479884228543753254515741,170161873905238239389367436272563827742,35421856179289668891679,3031252380863625889291484210223477072802677035092349409112166022813890790969619488,45168479376340050603212660695900224337448408521393863387464208019454768162,33649887725956128486436,370025925398391832188901881130795541113608035293351982510412228519936821867557,1897362863067482330909131734447539287426502507555154839702490058488996863063012392,204719610572367231800685391883806356522,160191284663678515975019053803954943020,28272990839432055173575408651556976425642315074439203548090653144540689453,231611678281143255339755516721996354941767090325657589412920793818313262019630,5351970712616731244631980904582890069650253280313656521253748650718255,168830454290045789511518027702634722352,28272909946428418727878225868444408313117102508637830982433501947106341937,34977837320018503054386,35420775183421598512179,252572792570507286845427869371210314804,1306838495002627783660961901197088123171893,21251820216580740265015,304684285785520993182594104,25962128096456822802554303413793855,28272977359450083300932583678030979010883981229590743056666485475679057052,231611678132822402217427468955241020937714409363268865817894347245780747596957,2466273990020272877568820819102,25962752094399687247816815367074975,42959920545367070191233538819971576192664134987927398260366473905197462688,45058051434791401582613704602103791930209596673639771160273291738723824801,43732916136207613335426231476546603043338983750983056941682087087754359970,46051902908729242768004309446271683597357939574834624456476200687125836964,421299187329245390578409809493380933755488668436163410769159828646,45058051434791401582613704602103791930210164769292484339897568854872601767,1897362863067482330909131832515269952696115830271013581505368160036042472639575208,1897362863067482330909131832515269952696115822959772797143654318075337704552707241,1897362863067482330909131832515269952696181173791762262970660905866332238160770218,1897362863067482330909131832515269952829985644982945962197330592134985873397560491,23071090458043600199499519275361802287062875614661737305588744701518021904439636538544,97341202215527127965428975613359632864156234901099765865161080183820428532762798265528011043960403121,28272909865788852138953385241557226325119078513093512657625636955373876403,3451282942601178239618333159369778604140512510178140197045831316845749,3451282942601178239618333159369777939526514617720203745179688598680759,2282725274723597386466153562623154876267821753671546174735671405567100738840868025,15543196574248815254807607971965091455044922512334311148847843338717683663272556803258,3451282942601178239618333159369778604140512510178140197048030877103292,15543196574248815254807607971965091446639949851497288223938116262171605176464290493630,24771844671099974804638117280661409248446476779351237905571005075320066364520350528703,421299187329245390578409809493380933597032343407634735577776960705,2416734624242149630103517410499,2525685431496448285460685862085,25680894312502955259079,30830530399284500837718460707812552,19428586289649781123949650024066406668279761077891457942868745218228413991915877217487,287758586387105632583103696,2899434475798593656230554629411527792432002257,289508496003156277411066415906961460816417776201503058823321367150914895262931,1257898209957242648199701640412,289508496003156277411066415906961460816419771017052397172410903210975793427678,2535592584787124932802517710048,3451282950636775785078271123300013125946820199841026531131848609674469,2535609512109944928430023750886,1633524184859885214775862547005283696030951,24340129586531653062113214096356584,3050356800613450082207563691242,301049538270257990450394347,35892532286253532872900348816999902129354199400424922427880049100026983660,212686865038479993277221117149928273133,25962752021863400093065534578930926,3367323858974046723131675653361,2535592586705766480248910165314,307100807367438569073325379,1383059084789230668206759490851594067785028,13738500533281190009235736832749392862861243719,2535602258554919147658795332937,3451282952444581081876479830031031303106062964470794380668176106960207,2535609513290716693142194075015,2436557382677474330521583990161,33059411797997385594288,1897362867484653916040038772322660691157718556086929668661556811925976204132136429,28272909865788852138953385242092607566027837578554369744491598360316130798,231612230528695712928066535553861476453193949096679118404054319565689255278077,3451282952443771846406670980594545520368346097578919528166753588655615]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2642158943474319770450702443164531307157093215188658404397569155468923171501560461952385397384798089251335800734877381912467625329626150292885711219609050452458786672853876436715689629984161446051943046867371089062186573239058951926063080914418304192224656567448186374071835885310313273672814126221189792041464417022139267425510855379472446418926227933890282640984229352709643001448390892476734018764654919417017878950126863111840314876127425865956777208066693379622805279203637532541204162909538901536194124108402143889602358795987278826272897844353738349554901068594646657502075145865738640706468888956745274736915401998504709269241854652619177349546939123068423190002535761489488652560040441063460058009006124661687578024675106241304722465012598879094580032876633447503299171677689859165164809870326008460456142590204513482563322887316918676864840813175139163644533489645915022376772086379759720912732445831719094213045054589541308997885149174763244733376738017092475175652715433015432509865645012949624422324118709544652274155414139317466196395111854972488159057870548593979033832500932455150452218053799809935265824933561692848626808214893330240542200869381782686774126598338272881947208250475696331454836599052438755697793885085336095169540313563043072648655193855341529034227582325456209021410113650246853611244272040757493325828081974179916129501401278923552144069495167217842447661540636258445225707873228453362997867325772535812265746966428360796383404820166577820410105860734115618131090383722881698167844894535389329290284512977222948558877590072742079681187964236797755892271660663929897446398021888871191116778213505003985431885733378344203100734870978376591719396191051022968425445478873136944412931480807383781917386139991982087966046511323172142813663079134147830704479672364567336255262614409105236091640053145092999877560689166780290932143661986493582984675359834016532269613861579665296887554077777854095740920800660617922935550718051809003112043341144914123064930111824478313943177034856621299791744102478108979386796724662833882084532677222078324823720663047626468506454901455243867325688199849566914582203080695577402355694296446573047617439734276587476661351186632945149688251301885844297807184324577453273205659861322169426089571081108876502410258129503090350679560296058995684017213830138082603236959773792023707978567884424250345850664456687351159676305705566188051038484081780800963372726542656659231658889714265652873973054746871814411654783365644449143740512988039265600202325852237739485211704008365759859376850697224373936580375148313500867363512597377404810485932920944247507239766475871976741355014221172251579983537070928320014457297041174632892452596978101692195135673715613862797468256650743071527933366188725929732831992186168787907976111419735233577344156869471290222408545507064624873006040622925603787253600894552689951647102377308215070955377158335096712513361409085670527496042416284471883626276240290912918148113088581558861358622255575778370328845346242777390788297069236411683787477459527674730192438150961487951924297691712814613126457423067070325212892028218654248582117116060437067532941666442768902675404097195102217851310786512329529879397428846576243786246348220240058828162191741158949056308900410706264118891568727745287450810117388088507175051770654386110)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1742394605801750115792780062607380875064840,3451282952443771846406670980621778743545987453982972727217777288328713,28272909918445801491302945956619097253358146877914254660590035941158991370,28272909934906069711244550118947661895531657391144085728326788456469411339,2535609513290716679936242857484,297431321127621364546647566,309520579431856258723264016,127329866647522571196136980963036323528859676742835247692700320585468490325912581047236116,85080734083975371739830841334800856597,3451282950234771509901000859170113886324074986823295928303238614267414,3451282950234771509901000859170113886323936337538895965712449912354327,3451282950234771509901000859170113886892071587408371247553554387219992,3451282950234771509901000859170113886324035372742038796134441842292250,3451282950234771509901000859170113886324114600904553060472035386242587,34683500108955326232092,34683752310534458979869,34093276356190658508318,30256281531265033844255,34093528557769791256096,32322316867520503625249,21251820181392072685090,3451282951440391968683864331953045043924442758213973611495924071052835,3451282952444728246345733254166771353179360295635105944800742129710628,308310325320554326405625382,276876482852898336198145575,301058836402119036642309672,280504588657459513487668777,3451282952443771852393712571768616658939359987338794503828716617905706,2971207224918288568648252929579,15543196618580996460098678045669428533478148227933394404425797699093346817493481469484,25962742157029449979542806043866669,24421288964529243737228144368989742,77100497796108037216498384104569222704,1677063053379051514791020067932264828155441,1715311621939973530932598653565202749634545095668705273167106841728108684599569895441228936758,308311653486127635640923705,3763492480380958365525487564346,1897362863067482330909131832569160270309065922051798359230612788420279258875606592,231611677971066013223638272598956928313332005153559631466044747475263052232263,231611678146310603073789394882419392732588621973340551013504691229513560798798,421299187329245390578409809495377290886799139119250152182617388629,3451292827079255306379305340498005392415131403482043639073181184996975,231611678051908005816753733276623377096012076431516913524577944067874092922542,15543196595055648055332178496174020177060525148648585580670321340164911483797868820147,231611677620542276722306131901030433326408047861545457369991320010975355647741,1897362867705860311357716725036005783144645980252176917671837259501670494144214814,231611678281067552487534171531293005335678937157432641116172810157254780041156,1897362867705914247706096599527655538724593515514682271597314731900414109714134981,127329866617863511763537969206797733283295078634705783807721044965214033274697065692051420,15543196601388027908534669654459895951996240841180307000452151117665034816538861811694,15543196608625916963322506006689176426183481278650608374965947867450475953138120439794,508579343481602593797628508444164046106348004304592861662643203999853923158420364242112518353428258204580129463515135]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 55324152911814327142307702861614121599816145228627550762781509301689487571883536401481255689078719630220988712272622442830896373607983777406724764217708328582697299077449195596700614246704650770387654118483407518838550423130065347109321102481274698379038422294549704300126184517726767838971223548896541115622006999469876851936741712803314795348272905159180553509534619358124508062424001698085415401188845043002938295404273042825609263227862962245100620657082065415798045606929225376775221594619386362476057461522224126515603627357487321494506958982417619195926649611431800846539567782046895003137019148679894338770452350540866396536204852560837306880912042226922106079584509305224098980486568865817778066491144035463316049040352699417742459474499178854319969600097749030084143134379100800412654834811947050377627869919094649954993729531770253555785404585623554416885534375251585322674409580794029160562611354810574582753290217000914344362115143999194391523062160958007514921819890143110924160357266274775621146359402098422772601260748064005943763463618211460398570928121924880487491698401169510950452546255562958096676265882917945409449387909989404990902482408777014633122701072369370938337084035678822941173400904095268258060177021150844777489880728689486992449017332964923462156284564564521768268830052882691178867197310961933640636637633135520337242548205609185552132523617216677314745728141627759172776793416880668280012267305691441460267736321025230013112565951781888418675777071534353671020542714051482419950043738207196583794202774534935318340872555172730459969889716221508728494065271547276443425125581633886069794523423001719730211737249940462610235552734170932786152865775510197346289163049101348339176989984300336913341877310036701970484883940433868121101372594263220545830733458227365377081223459138038617394876995482545684233452906431315600669134247083009773470898818122414610604160349900169044472300096758065442398067295856983491539193669828488834180238424964417241468165401855866558797741397352051761742400639171524553654674580224771196489876853535987867919618056851176286178777162484710158721181249309978265165600250827054415793802700441222148348643619526232420428620064885436909595399063131306544024827591490442350391543011364708908245876022754682263156184473372001614645686022141387934486132495544367918032261906318104641396912863032965783894458953422940536701348499079019506514846311208871911971113360886013328380556931693089781957526681462857861488858924970261344945995005765338806597596924253935805005982264401525759871713213567457824852747490385470737872108986532096727387065763340511825533001308661994265722273901980215459627198447549894533441149128282102994475637284470148408964099593007755342637774453945281615466030756304279501292981622350081058108068346071689393271548197543400566221589367777823821776304486305663664460709809959920190833976033699125209710535911374865018284737953591711179778743622427364335193355660596322840578248231856187133624100586805255762300213116307670404473057636907569951425185841843846043637)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [83085918386032233683047832667863660665,1897362863067482330909131832515270684294226689685557213516753233749005281679685794,1742328800658982073091122501507940919064740,3451292827078053817901914230596660131718346292188877760105052747249829,83083646369913287367029703097401129196,3451282942601178239618333159402464322261249613851074460377245727766781,231611677620542276722306131898836664120257138989234025802341954230418316114189,28272909938199288365697818314886541244567374587366438451780033630706776334,10142274488417794773575698454853910,421300393930426491443104759027296094110380877684380644853437872419,309521759861331986184190244,696981371100481597020858298937996603210021,19489294688002412224991761384655939302209428982935225127091475205446313973864507160883,25317301364679599437750147105126496022136649500091643690846912434663026829480132655419,3451282950033364780018185567281609027996303747269744956703204778621245,157530394208515795597996632554759174464,309521760131561158234913089,212686865157380271538707378892490717506,3451282950234771509901000859170113888271275440456684836381967474669893,309520579377813059704207687,421299188677877386597106545252240039852377761733798350394728823113,421299188677877386597106545252240039852377761733798350394728823115,15543196621292885606045440302329775809311126163483601641520572706948187756643910334802,309521760077504773130828115,3451282951038338623717732826842786574576180511117328429598583034919252,377257188628309956755491302983857632013204078192869494290827227623326669912406,127329866336246294567383924506338029178774456201989917112381741072131245287095547569551703,28272909928323851154154597313634005480772650703237470370961134133802088792,28272909946428418727878225868444408329068568624802552917414448771516774749,17039479079113582328013769840419368719509895524,1393956765138023519500501265801823294077287,3451282952444777241305710663804901173472679236557800789101349310478705,231612340956637261577087134509955272885601852928341337425661389732013432289700,127329866699410094695102226314566147341703660531337740283059072247099354696157841880693183,84416119937478124540857959035077736898,84416120086082913803342902408424962500,10385831735697826784412456428419539,309522645683363088961092058,28272909928325458165782588969889098804723940377361164112568743541187983835,231611678321588111050684417902628204714325627505569490950336559806258099435997,3451282942601178239618333159386130769135753000913837913456772951849439,25962128094038380723412692691302880,28272909928325458165824493144834650453194676428884805379308318439060191713,231611678321573301107934090813846663299622233076563712577103076576454492731874,1897362863067482330909131832515279818813591174685051208079757994068274967479073256,3451282950234845108597982014133274383183483641535817651179380311767530,28272909928326261536701057145193096690178664727746257567263154222763260395,189001529921169459728835185025776928122920820138764406622951991822664638840793677685504494,28272909865788852138953385241557226325119078483379324494505727909111445999,231611678281067552487534171529831815936003403589723650648800462481509091031536,127329866699373905139292509090505385912713893872357974569201958075418662155263455760660978,231611678281135026611495658282350477000327617923850092032836137831315603896819,15543196623101474217015081011347418680155158012383425003691825446312890846150573079028,3451282942601178239618333159386130767107512098577995710329585308449272,231611678362008282586021217589791203746360962039743667022614520702813118315003,309522645467177112707250684,308310325320554326405724669,3451282950837741117332104971376004146921779014247846196014736724638207]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2380063518575453902764558080756768428944725452269724179218542762118505698686919231725685820819006598403767152123142469197731489342201420173269284087290111395336632952889224652798893198772639465972960160832787042753544427512420612834019397075314523577086261573280954522211937000740596485643196442263444190525826574135888595366624745264197634943031339370099285203850042092102223092759243357704105419310601715422593122195097251219602826235832361266251439436978068996066427932908429140951738570028896971696768407257677803921576238791050636029995274966132105147524723357466080425646090078769093830415439113488718082380410663638773608694436122778425805703758305646961025899845699075682609721843148131161628870073078298555203397550735719668377708529535784095700963917943416207530609203554966328359756437827397093163134383262355745115428988705437418440696489791682835500228558368759646238657207830029922830254032311175451606027781805278597529101965599765915811547244150809331755960837093135029563922801906134659795545670124956485712693120653446197785534092337754758235599804058857692380013470183796186561774365060541205051910915493065763767282938886490887406882701025963752770081915858925545273712960274707076830721439709439045994528622704791559609301897153788222263567598673468689337488498913967774706166085494112392051974944850064184537338361650745022546627141223571964480752225169364215805046503564257176624369371653299456464603498071025263501534828802101747383157574412977547764469597089330913832614389153418935924935953597141793554180145173830423763404709911870630441256140990388428823573758238438310252780011240218055169936815091521766358204976850471350868872448725405110296909497977562874776116996390700783307834649057532335088933472132950003343531431026766370886354345575753400438480723168755148764079414181284943823516603904989110333318991894621531688465499347036766302830075457848218407947199253731381911396709827939058057590462873219131165832609361065962606050747818046567581847372412091198695823309946403522412270180180063940772392412759503642046317232826592092094211067203549848119123022531628285879667039789471383808797916370205777560403665586496086413890470402348272694225259368992523612998855621579809057094174342892185001707398447444296695855024809001527434755519192615363889692120056999077140104449055677952618320588167943788216801785101396247985270585179120412637806294722201600438802345819236231603864470303643445972083492252140484131797354076579331380318726140619304619027032096873685803872725086666528020127302232093940377305288113073965148812199616673729794438032012771550189745498907428809752658945065918580686528487001949839971409422367346400634246568059853358930769007884061188988204965673786496073463144822356336042084203665545097178683880321562782738198041611152939476875975671312077509047190212655791054533919447862610354370840663654675364469030866570708215626872570613970054252392336666800894809518062250105812439454867347443974369181940913040662500149103454342609807399178566137113110808813261255492640)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1897362869031346128745509854893596310057464610757784716688924890027727691543656962,3451282950234845045740258004949154430637370348966773621511082549885443,270830671595758254714567187,70000501406170470408215753270275475501677677419568434927996475171798071176744860911447440940184943159,231611678348552994231629719734279204040505154652895624418852493634189967407672,1238070616261937829774353152569,307090477190757282328033850,307092838373998717151164987,28272909946426008198269065527062663458861878806462903306805627066600307264,1548274671880545671858586107115633740428324687388098582289359148567112457700904028544521124422,290165515716152473882147399,3451282950837373252551417795612189015662718120022615755873619696073289,127329866647528905121900482004471198528654640284479398179214148913307917913376753256938065,25962722311302752391850715301984850,28272909946427615160776381757889750413089243298262560128629250070953245267,28272909946428418997675264561616299965972597526607658251063303983791520341,11419337386788614214197956812252551509120072282,10527149665894360944619353851074914579057621597,28272909956300441097997681899989208218081089230356705561820038865284414049,28272909954654334453840353819672609057608877962185381314248515214109489764,3451282946819488691500205060842738695150074146713452746120955597601383,297423793991242603572083304,231611678321574938978628371638753226061182034540770286366713052900541554670185,3451282950235041279999834260921900957527545030723111346808419204905578,1897368297227308282478876374870403167955054799674223471355519606183798417610685036,1897362865497058814533846800496280339744405230454306250966565074079234776447761005,1548300533114220214098617835731164595182967358576802620534985954291272465837096656636394158708,81091670744159159619976816494625864312,85080734004695224972547160525899840123,8194737280030591702492266353408636,28272990839430045593770751368808690593995585206331883007687689679653485184,15543196604101905040477479597240352192895160522276976852609559483478981011187715455624,421299187329245390578409809508669570914045476187742206288959814424,231611677620542276722306131899934173125104785920551468486816317098836186020638,127329866336246294567383924506338102795428540993611541260275226821807532555586473665805129,15543196574248815254807607972038744034303914648298767841692885693216784958419127548752,37635519740046482914132,631625222361430574600788342190643834665813,301058541308287835116977029,421299188506213939315710106955446881325922517608005048203752684507,28272909931617471003668526520095784989197746364965037026567895216846453724,231611678321507472488260134217545810329168063215309036761477393514048535837663,23042055352555132662802367977929696,1897362868810449812310029258934902846219756867960583731207764665289975961201064931,23042055352555133149195526585760741,1897362867263905879312231130079577840487323746281222210662720842579843857125391334,2387027685648748032800162626536,20771574454575241987790491187985385,1699015334129297642242451088057927724346133347057876156726132067380651753741234771518104189935,231611678281121854941443842298049731341592711346642202723529851089975583357941,28272977359450083300932583678030979010883981229595579202720864751902964726,459410703171459715525688313,207406860673339073378993896996499652124177643133621467055033785692137029964613238360292351]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 65816174381458547189951919655118007521357861876981949429690009272670979724532424104954885988701828129296924880445536156935037550827223571082244208454726479787188055440267045670425814421627803720290100685636282602218797195825730455768614310746431963469111089742040617013989829303693850537960126956851859837022054017668127359708448220371018343037574929025296547723036332388844687867178323196143100475765174469915950753890996260636135847855462226606608718077106815117394155677163113048326587692694321389497710554207383434426109444072606975627079278578938268515969841292885884585285511123007467460141886494053239377850497118596684997233578475380761035386601113609247656279691614604766499119404942591288423539759699278489219776680754901976803798258023155776148133850669037200736969527873417623451070632057431595360750347677973169136292315489108454501707325069857680979243262547786726783087822018908621668257269877897839450921047049911627148930135276594116931894510718580736880227909873387723272714207596762580131977949695350091036561590459381962817343651730573405368207357181171753655462818423093623957208727049049918962279539407212794708999067080091985614471393324658682126971093402957127969739934809798790319283129392239594335427032440906121355821820602133380416697807729519935236870989486647337921451947464384474570895499243911046847388546257439185161287151947047672293341283928816996623246496088959080718575149459689936403097401866507137303050583650254014426123006564580587287167872510347506316330330047423926310691574075729444522626879664821761139172942732732887038246410972378253338526784649132384959872979170844866779947602676816089122163980827323483652462064393078743734272057343774936387587822770685830253243500056421564784570537279607383440329319765090155042235054605193031953040710389430163471971456405208373285597785383089424594060542319779391995434646199675400346616138979447538621011814905628904450056360958474387339480099600552185016105221060421785273390761360874142941681626694199697121507184884742468341594588476261502934445279196909033847995989489453304192765801112025816920946756227608754096650555090661292202752064607305794395252259076213722053255806260876676239302895033870248852659506351984997232309676978885378978006378419005818170024196500819688890900288860570075329860853276753978023596347131052291061641552074991739195394877708996042592383289476213036945294769899690037471337003715587099640470185328370336765356861372748663732792573814374588743470976898091257787933628960016188231484587752911971207894755474479569616656603951110584516446985457510202004704739139457866342543787680609787037830754693451327373026712888826226039053704106130404156134495349268171041871355799139154368956834235820123700077543319246248768584987145650494315995892554656824308246812512606198375762765801575290912351662524339172296478069547872702715241483520187276657973719370700930243597723244910400344367583862352201595907385370749449130118962854866930348440126605102123528464270306227826281476695323981609937952002205610)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [5621570179288237642578651055453086376630607858255736967314628691278861,3451282942601178239618333159473243055148642942795467514308002929622030,28272909865788852138953385241557226325122972765447974721196154824103345339,28272977359458318956495113025576689037632282791811533854151563494630014243,28272909865788852138953385241691183244809352634067169712192199298334113069,231611677620542276722306131898836798055396759070583529589055669888961588542843,377257188628309956755491302983857632029556243593223383375809699422979513695621,28272977359450083300932583678030979012213290949232546390928128807359397280,296221952586148968490286497,3451282952444581016025600467593222177080659176961135647741916845358575,1043086268001582313508767557138553764578286820936025208277267840475614304528569570312745565686,8544983081807736588779687842354214631112800542955557609614136749535863848203059755298444756827643,231611678281128443588390645392575844377491405596456077808615139195488943652349,15543241089980600504661994910203699710804707602507404966653781672381053492912897048063]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 44812872453455998581145223313876911576292253187290995069589307623851759948155977299222646848970881051063539005137815692894066672930962670558221851202481493697076019305364149078900458559770287454042335796915661660102896029659142592770467015778689938142928380136991815018086243318898078387288188804384217298532769943314492445354737573449653955206796147457591141586093601206105943906378615799768796645562136382846979673429375454982224887209703270599505878552531961263836279604817277313510963899989691005997742540940674653668175061171930215931283348546053636629672106615930429538004494289672962125994731368680481109695359424644406324879713830024203583229698723927660259798060188951490886658718425494636230166478024376161838225123599590232722389075430988375308936119226506335634829289632471485945063680009600594277293801408211373522277198821064784884568075511558100863829277798453037532327235234097481221338323843113769497227592989491097151703191592109893540697502803370579926319426236854592829571024132965755273295855533939973736010262304323355099128889598416740363443866135657794257918509114473618353688438870920090075500058082002170326235914510659218467772074974216019569395944756300377710374231077466496797164152312236905959374475807456307421015041609209381750543673199550270037250570884604492661003078504939169698140114097820545688888144653094352868780194578022627359436075355428810195868772885172395676997113815464005939308006752005310680045800544844610365528277735866632025746978324975483605187892939470353461899544803694789378978336727738067496796217199243413632808407576394674233682853491597886697817786101020485739759025645481723565179377375003247473521085980807677231919886049896181437380107687465668557582790573452096443081062203875324895302927051050839841208235988817328924867898566215565141009069561463272613480657952771285387751162459540128545714556130427194608984979432288146424206277698690543664860652058567159084611731886269016494577727905475846279846109430474677432446768917335706434653164555242467260980722559617736220916867780654632216519950001934341969863850472058375077336752371934740981429853838473474138874004484543967584406988095005988462915823565832442978407735331324126543111592025115068405601677492140119774854820549392923700818308678847727831719301161805222815151585243187690914720894803947635184357490074144949354562791861536934718971523745705208677395127409436463914814112741708277679351816661090492662256094980159508549399190132386988751217040458285369736173929886100140251054026385655678831377815291164042143533177439915287124876183699374763204072010396642716609892842155994773264714851128304739815160592383214129598992332090037020005933283590015370431723770529721075166552702816151228280430127200647234283409355220852829152913353216753109089473966890018383654393307550942120094415685898669411001712443240289907374108991355220317717104)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [231611678281121860566340013381621538597680809410755826314759291875861786967566,28272909951365736040503474067026644440435317908983056142269941135916842525,3451282942601178239618333159369777939526514617720203745170889284435506,28272977359450083300932583678030979028163945174795858773011512648023326266,28272909946426611094217935081363975757851093627920887708746396063776030411,231612340956637268205804652780312542950200728733734457339312403650005766684365,15543196618579560330693082776417281851981624525056600197256160812956799139755477352146,28272909946426611094217935081363975757849551857709344004345224810113810149,28272909946426611094217935081363975757849551857751657293529502168327831294,25962128094038380723412692422672127,1897362868478990729902762591736083983632822508079963718316819101119609202044485474,1897362868478990729902762591736083983632822508083452352193396294455598169052856282,21156302939552773873755809924539394907793674660903042259534868107071363448350809903822261302366636368114446796592857477857279]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 20158675010895696030559359365887399574170390976623502383402857423447843568118110958944784727386314042891621046712532366903138004651886379678531809842702814852938159663398079569352034115069294070685355118779134211439730074115596683165043240251923155975176682869780029096697473063522526322241059515396230149827614184286055067762684359449986302088930431284824868393309425041049298233843347793571782592009434753960556649637769549469287134056952305429509970262566006278715378672859120187198898143712991733708438861578416066602024437664984716009507431275283237340360071765679774421244398665832252265113361278692943843929731878389504392932191663840003168063680972685183739865473234057632171317718148620512694803792293110123445274310705235421869318012464824079676451110640000968138434549608696152778664593429976475826304611933390242598356585613604512347729090416097267576903138035621813668672609069985589429044823506272450287350397547227293732309510211466726723852091529540763452537047216550625965514945388431884757478246235236567144549568644481226941894190262492557934098266354539698579296180541478373135392918474647945895401470431819901527124325757721790911864869830033920636045296635070735113494617055668843176365733686416307518949504083795842785918673777583447826893799985267514924123796450065399258112708880473152059808518729170457173187410145374480999132593692562096480392835627998367314692623032715563602934962475482807699688523199126441898690654340852055478582070132567013554468076957651085758165020409836934714248764100483920608364025735625198830049326427461059886033262372113738382906889553154396319048096690450332983175569199757232827710895662698084655060875028544443501903510974115693523713764953640397227638874172915520739493112921562665610411829151821886133872151337247049054797888317297867876080412043698645927819880598683764159672411009451013804213763602884621074697080825928941965735911421361719647965249026160620246876168034699186068570304794159080266943803167156553577335680872724419265803219396468365661762474382522320095419156232439810572280008301349829484549623291820584852772775955633684869068074109943088443403159398081983874677435913869143456111027317688014205416237834350949773105889901539158302591197508035404689076916750963197299903555810429973099750883397952060625303207458463846010539197320133210854637958339161244904182773763428083042892397136686233817620221778325721876251187172981747615856207464801910220180708182802352354399190724598835863212527326532027027948857725642707551468178077587873579623009708868013485620084461259776096664372078607256368510932325595504802147393847582972041882721880673964237500435106071937048605524516653539547679413695892718591419577649491942787693149154934251179700266738422910942129302729530271107093589268791053658774176825342553054616061154924507773429552)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [421299188530832643557812557079250753909383153797005778411303387455,231611677620542276722306131898836798055407392894549808916038882331045858820416,1897362868478842395893639353546446558814563300312476350225594218682163168153616705,127329866632677661738598380526528498541720790525244323349104737252690422271828189749625156,151550166658241963561844463319507190088,3451282942601178239618333159369794554876461929168615042728355657695561,2387028893689268060276178305355,23319278725499609596236,1043086268305094688765014800888820346780453392175971493714468284620919937996612935926890283349,15543196623104456162356120806804307614376184849981604796552998902843156859351603265888,231612340956637270617118968502342860121532868002636827231962091988340062470497,231611677620542276722306131899934173141478216778288161429813392776561299472758,28272990839423416876252481011538538874191350189982938662490982059225170350,28272909865788852138953385241646581752416502282784773905930519438399816151,3090490889243115165740984754043761721586124764134930185995941064310672716190368221,231611678267587579153958851633959319369853370357265472193147762034742865609209,28272909865788852138953385241557226325119078483379324494487713513286320635,1897362868479004190130041479201508811280746736850737719522852348724178014654349823]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 34803682700051679728112476855553286672785557743468665284406252275241169064724506395952498854821423372493063367692756656140610966849530561811626896752675617010565618186064643018873346818212497713874028686789973040094295692040260191387239482317799873463548875570056997253039554540463689765084723558850102943752695371296699002864193686900050192185084721976135667263033537405311167205482449542064875418484580170804837621252705141358348245315220176025121411260738028574014541442303666399998312743336843142358856075723021420702044984904037809375593871823036867149156136185157395012943049950167160020382676749740493022472841360931301290256853368377376525895180529421297147384586974743487750656023410498294020212875392288219306260205525759458019132107232142606046679669675290654231985023435796230425949804628483250447572032802142845321150566873081959333394954010957579258838967338837660041308944097895110419174248607495217738766956547172478921628142622120362160221018944392101021713379354761649575993663166982827909574004770570113307501390244897416360795793882793657841743121205375011779635242942303057021466508356796767183473576949291718670756427369057448593310183918841334351082799205287465328484859474927573152066741701048965437827036332782487826359797192651137237744500454687482945593682843565766562349799740676617182977494688304680099946306768014630236148743314282739722872624968334894374698172789504195906077892240270343155391289995567979195196557473508932969901746890708474874871809123905954381899288146808488595032965281357050475232008255592404950768508923772147169866231743765542610122818461081379818168393110163601031203418260637423843526255991927646524740902843033820901259611762507975007948399487004021811039373199519645808490559566386791513867716268463008407963880185603096288895498775024351442413231543268482819496290271447572877819127851927304560509417025540410704089919732200959929266877018660481897845826106133128994001430083640927637420070055421519933982846495272802156055933034948911258089006879520899917176997892078289207598533285396984680846539709101808582930625424469069009290183789401375675970429427434911396918524688600247271338810547465143608385838137806323833969537791795596471817136648227881402808495854241262903090662773353252051108984106891387209724140646420689589745579007293174610020713378313520702784346665635055642635201371531982064938996542407938376269851612238320676139400319474985972947987641009481219972441590546483709809381257675400275003049007257229460601408805624181450465629327370128616816015137484024609776373347983053701290866897966412838010748254212847292489799383837741531900208839316357530056911489811331018806859239509497952184505630377001971194185106695213065033277782688951858453853465473633289057966626874682499801648641532397986431514101433223107093740478562470778812153624407813777313832)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1897362863950959789774681011352395542730884260162169511132529578133808572162556477,28272909954657346947742864343202934147400823041131398021179740911760753215,1897368297116624228017300616342274217394270639480523091250031964634487017087877698,127330231009125597382384920748898867155594507313863739899527187046982625820619590796755527,231611677620542276722330660815727818371830107132533117102466843931682049802832,3451292827078053817901914185978824881551938410030215240295073115456246,421299187329245390578409809494712676888906680887596293674352165768,37192905966452840252297,28272909939844792923019024357041570316819031418897370798577490803607651212,28272909865788852138953385242494080869297967028824386941575809847597646733,3451282950836833802147680705079812663520560182428315441842046936990606,28272990839432857735348204601790889031644865950926759646058058991281292175,28272990839432858691637395454403190877478660514069468606666367005818274704,421299188138415009507896780949443594809848313539507658879688164243,25680462072496139060116,25680894418060366627733,28272990839430849062792880863991079406303182938465214253101801598824137623,28272909954654334527400139781235268812295875118360636565808566289833051033,28272909865789253922513287860091148919009537428033998389694322919233995675,37486108090093774357404,1263255766827695813455123735332400299164573,231612340956620813361098696252264777701127062911110793752974645275359655674784,3451282950837373252551417795612189014607725795786950464530008375215010,1897362865828234792810303438809411895360349525194339608850311395800590357583807395,3451282942601178239618333159380686249074398906060272117445171474252711,3451292827078053817901914185978825546165975989105843499010487340680137,231612340956609287999612674007238638322384095680657027335899216056094387258340,1897368297116543287292827025467298925850610712326623598986847876410919128413422577,70000334519935209324657149167018721703393558002713099917349400027799540523330260523377357064554169333,2582563900254674845633965798675148109101765135685480598966335085555720926574943878712101652769805998869704095958812869631]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 78580713597263355129992753905273768498510015886524926693853947701218960070333436453485656693063238310251627109809847941690643759424488566397132467336139939742714184746155925985662045126794573701083126714580230250358620728760106911342946955214361053324743644852863690063672779969791971028915387794829684943508759072745939116297423875871892159392759058253354982569182046409690957166764106618256557783877112607243767387048641509046262808737722003190868148170484972512375829646709103608174418190373479880702423642467207612416691699200993670247278636688908081486824100917315687692717824272534277922266407553046643481062294435974499825436276931530456652556334150109761658014107089671244930882771248369851506096136007736868602044779052781020784765289782731562012188799087448915471231921441383466514370997326222827779451558224064244441344753646155195849908403943637046304552712481715080647857990227980002163479540397970014284802941075867068528058316444859627132902794990766640033996451049199256271245353152669200822057248197286660988443798963468258015613981883327140190116425439482160299752759962279664388176425340921459234808208355899340324783155897934385944486700312868325517053183627699559209506663610162036061927367719520565687627571946596241372170264384759781332418736808263794129693441542698897150255598287908493290420075392980489963101106647187732116234157169829403378595571035186136744916811352321060440583736152674417765335194452364842820541616826015314388141498759067977137032114241246421186330865512471604185583449867684394906582802731678993729011924495471022019557634839564426245458953550922899825242864563510905600837456625894941447542330634010385076676519790706986448735247187529048919041658724229297378252790379736105228907052666041803237071016122750306174916751920998514240360614646541198423211277695675741393314352612887019831572334023871807757009049759503434060873837995280050517384760988176033268890403362780918241964358104645891406449728496302197133638702139825673341175187964339886490800396958998604515197297701231703172406625833370389612213464969489152553931937292921120031812467364117123698170564871813274674096933601043522975054931009717648510873327136476935885609861771101596871997357642542196434242343687685406716046480431801268010487805645344240524673210060497473758551074073030884802731034261669372196144005254336162639882296792536411287835429749527561186927711204736821013994618066673784641743530879931536585730908734492759258231730777717387848875156116175794914966497266068309838158493204907135090306143183447983597192326167053190778969694308222438659377162575825049236656581994537807619797940730319001716764002326911420088989145322258799917269269839083203143556295548375608049634594420234547235299215084708242196114781752584598935626080767082729937030642344527931294305232278786873835493979022277758619276717749842672983047626778935857984160645418696558799110640233014197990585068174449264687035540334527326071489092328987587560784732555244)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [421300393930426491443104759030618352803459021299823204614087296071,421299187329245390578409809493380933755488668436163410768622961755,421300193063170959069320316285356566472112852775912628422177637509,51428123453277025217091033887168500432320963720282343040009520,51428123453277025217091041197922477207044975506943820394579418,3451282953046373613003792333950001900264297243699350638460128247858653,51428123453277025217091041197922497086622038747671302335546846,3451282942601178239618333159440575947924232793482584532341649434396152,28272990839423416876252481011538593319372329764287995043211453222058116606,83085512381309802115088962519009740287]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 4324269563567010823868229956841188175967604642662664125909920932490158782311297809713109271752885280029040920270101496963766225084492372782066056829767101293608927308828050576750443394625082008588595627663192722731445078480911935715005274336599891323995781060970547945434363254718550839425857152286904853047335190104702320323767641620075878146385706342265883091600616237390486336521526141401643735669843861981491057471278193031679856044986210574540666855512173525409614273102667865005460164384509571640834659051210397679881041797091979875197942013247187465861995986609683605968729931371849929119513159196579629201838131699989629523311524145805427784434388476406909754371613765298320292329880018442925355031527953709702208857607762980678886933581366061579189228822265791988055863423161226588705953853146078090756659908804563043738532340609397829186705408797101908805994307403752034704066224153601497533399924474698424800146316006141989083512983076645699002969998691750348755321917723696738585462010433711611178799131664644444401229849205378403455661672465824725175904806177684512920736865275128583869717418176562812196233369160473013329546223261001248230186384484526807336750911589294386292981678936645912451414036355023862414241479670936849294999499364857405290744330381681118251511181574432401492420849251925627922297321003503290498983172344295141695630454121993390615420894333717719842917806018610102128091866529067492581354821550764845790358537386311721622747538055517681809538531562884686536316894800087456234747694576658419217259744870651761204818743223883001630792446595795508150043094099440749960337714058664777263836747006823932989873561604157103659341973393372974593104801727300132698114707859878369426746863012934566439809867018773725456290527481921570421054604087787911356183318300552024481429115974811292226568043839544148043255052161543458046165677924342405927724485240384534348502975418657998665879432619105713469044694879919298768847750699567105032530408231168724302897919813608720589907604278571830667560130379799103421554478358923487857880998308469001547904383981079278885703415946713745532925755615655192323752436530023167259234385971810069949483277077242792922395731738893480188746170827835932934492076423615612218495112475244697536866353434351045532466855231033621987022394129780689575481419825358673808654506002210830840545833531877271316068088174109753932051363420642112672316869574287193691630594528582379020357178310330793943234353173446256589669603601562367732558871705738468272698428729143974853254676832936088122226347864258923908281488927956637040231951736247843949756309203758731983327537617792146292961971329609218807178145926669746650387754532412222799628881282659227487118186391942423333642925562021488859622211963963592131951723253865868234937005321610791880211794320128689462559633047027409489422307832406554467220919475649665467732287114318463726936075045941330969550189748)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6277847101230105617320683739980771143438107361687477601914]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 123 s27 17920 (Replay.Compact.unpack 123 17920 6294148992088083585190254529134473540458925859312847821379186927475895443104202005391617332122338113931426536030040251761625732363647304976953660501788771326375516022548871167575139799008715665553921987087446884129805050882912054776372522717385786952503551135545834569185872020264329146209682131873992743166980925849871885977567282350002047925912567354456993655422455843886139958171532476201377612021676734677262771601502476530348421950951187943952909097051749545583716912176512192885186768384862610129595426411665578347672875002719011886179586810473590451526909397248401270155539349407470198318956147027532253977562504479399006167711414354920006641343323573480)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207098926097491184183985058744233846693544007526988409470976 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18042
  rw [show get s28 18042 = 116696714934482728207098926097491184183985058744233846693544007526988409470976 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have bit13 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728207098926097491184183985058744233846693544007526988409470976 : Nat).testBit i → i=29 ∨ i=53 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=125 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207098926097491184183985058744233846693544007526988409470976 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207098926097491184183985058744233846693544007526988409470976 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207098926097491184183985058744233846693544007526988409470976 : Nat).testBit i.val → i.val=29 ∨ i.val=53 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=125 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
