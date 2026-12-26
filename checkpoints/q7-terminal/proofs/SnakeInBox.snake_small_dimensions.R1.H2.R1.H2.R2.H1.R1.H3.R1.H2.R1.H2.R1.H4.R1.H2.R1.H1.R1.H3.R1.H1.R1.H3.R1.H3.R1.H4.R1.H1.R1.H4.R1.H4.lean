import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (leaf 2348965891) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 22541666230281))) (.fork (.fork (leaf 84122371432581) (leaf 110511187435657)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552966797) (leaf 81605370723237347941498886))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 83023128322179)))) (.fork (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))))) (.fork (.fork (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)))) (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 117108257235077))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 100615582834835) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711)))) (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48930482233365))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119309428007063) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 87421711769747) (leaf 120407060603027)))) (.fork (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 121506572181645))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 1318945) (leaf 35736342749213))))) (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (leaf 23641983311875))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29139809902627) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078370853)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 99517413499043) (leaf 125905692565667))))) (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 1368103)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360931) (leaf 127005875364007))) (.fork (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (leaf 1417261))))) (.fork (.fork (.fork (leaf 26941055131685) (.fork (leaf 59926672416811) (leaf 59926403964965))) (.fork (.fork (leaf 33538393350181) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390243469) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (.fork (leaf 8781505959783715651750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030849681))) (.fork (.fork (leaf 132503030833297) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (leaf 133602945163411) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002857884217955877012))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076653868811560468630) (leaf 101717107974297)) (.fork (leaf 9150449853405299277976) (leaf 32439015923739)))) (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 35738222026805))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738222026797) (.fork (leaf 68723839311931) (leaf 33539064504365))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 33539064438813) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 68723570810925)) (.fork (leaf 1564735) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705567) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (.fork (leaf 70922862469153) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125908377247941)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5302198343))))) (.fork (.fork (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57729796874311))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 5302231115) (leaf 7181279307)))) (.fork (.fork (leaf 6107553867) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 114912724082885)))) (.fork (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 44535523139655) (leaf 52232104534087))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 113813078204559))) (.fork (leaf 62128917192781) (.fork (leaf 123709085556937) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 132506252353681))) (.fork (.fork (leaf 8855378520966094717072) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995624981) (leaf 51133264076869)))) (.fork (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 51132995510293))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (leaf 48934106488855) (.fork (leaf 122610110881991) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493385) (leaf 123709622493337))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 9150562459341049888920))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 122610379350219)))) (.fork (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 123710025212113))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 65428391780423) (leaf 61029808136231))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407277777095) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 132506789388489))) (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (leaf 59930565173323) (.fork (leaf 59930564976683) (leaf 131407411962059))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 139104396091627))))) (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16846315747) (leaf 16846315731))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))))) (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732019293) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))) (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765))) (.fork (.fork (leaf 3244301) (leaf 3162383)) (.fork (leaf 3211535) (leaf 3178773))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195157) (.fork (leaf 3277077) (leaf 3326229))) (.fork (.fork (leaf 3424537) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3522847)))) (.fork (.fork (leaf 3309863) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3326251)) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3227987))) (.fork (.fork (leaf 3391829) (leaf 3490133)) (.fork (leaf 3178841) (leaf 3211609)))) (.fork (.fork (leaf 3227993) (.fork (leaf 3277145) (leaf 3178845))) (.fork (.fork (leaf 3195229) (leaf 3244381)) (.fork (leaf 3277149) (leaf 3342685))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3178861))) (.fork (.fork (leaf 3244397) (leaf 3260781)) (.fork (leaf 3309933) (leaf 3342701))))) (.fork (.fork (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3359091))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 9663807495)))) (.fork (.fork (leaf 10201653272) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 647175) (leaf 1105999)) (.fork (leaf 14227767303) (leaf 14228185172))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171975) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 1138767) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 94567664025616))) (.fork (.fork (leaf 9664323600) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 94568200896536)) (.fork (leaf 10201194520) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 11543371820)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14227767375) (.fork (leaf 15033172047) (leaf 15301640271))) (.fork (.fork (leaf 16107044943) (leaf 16643981391)) (.fork (leaf 16912449615) (leaf 17046683727)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 0 [8, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨(m.upC 14 0 [15, 12, 6] (by decide)),⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 0 [24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 31 0 [23, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [38, 44] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 6 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 9 1 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 9 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 40 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 1 (by decide)),(m.bitC 45 2 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 45 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩,⟨⟨(m.bitC 53 2 (by decide)),(m.bitC 53 3 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,5100638211,9395867652,36243148805,37316890630,39464374279,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151736094461968,81369497767953,362875617185810,433244361363475,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648986,59379265671195,332092513292316,464033908625437,340889143185438,464034445496351,464035519238176,94567933251617,217714846175266,21208797219,19596021796,23354118181,57720213543,53959954472,62015639593,57718050858,62013018155,230919187501101,230921334984750,230917037920303,459649822396464,477242008440881,512426380529714,512428528144435,512430675628084,21208928309,28725121078,24430219319,28725579832,398961164933269543421546554,58794086459,63089053756,55033827389,63089512510,63086891071,34536232497912903700545,169343313154114,239718501879875,239714204815428,459650896138309,486040249208902,459650894303303,486039175204936,521227842523209,486039173369930,21745864780,25503961166,29798928464,21206896722,55570829396,408630210234900743977504853,32174977212080062009430,208931102888023,195736424386648,490440443531353,490439906529370,472846644777051,208932176760924,204533591281757,490441517404254,490440980271199,490440978436192,481642737930337,34536448719079703908450,244119770468451,261713567125604,525629111111782,525628574109799,543222907768936,244120844341353,239722260697194,239722258862187,525629647851628,31947657325,33021399150,31410196591,31408623728,33021464689,31947067506,31945494644,33020809333,33019236470,26577834103,26576785528,3664450022650534889795930886265,66311590010,67385331835,65774129276,65773604989,65772556414,67385397375,66311000192,66310475905,67384742018,67384217731,67383169156,60941766789,60940718214,56645750919,302267762492004626020765832,274910391472265,266113224183946,266113223659659,266113222611084,274909317206157,274909316681870,274909315633295,257312835670160,257312834621585,257308539654290,556418657849491,556418657325204,556418656276629,538822176313494,279308438048919,266113761120408,266113760596121,279307900653722,279307900129435,560817241297052,560817240772765,560817239724190,543220758712479,543216463745184,279309511921825,274910928015522,274910927491235,274910926442660,279308972953765,270508584964262,270504289996967,560818852565160,556420268658857,556420268134570,560818315169963,560818314645676,4107749085576597678,30507002302834934255472677865918639,379611858025047785011482801,3723878398533908715133967536307,35421856170492501987509,290175846307156131593326775,295012731564574974149791929,2416686261896018120986900336826,25962752021863400147132925538177211,394127675786517427570020542,295005647204103767823323329,30506011840789485172599468301488322,311907879299243541086212292,23909610725211147210949,2416152775,4026765513,10469216458,38390698188,40538181838,3490025680,4026896594,7248122068,11543089366,37853958360,38390829274,41612054748,45907022046,129756600832223,116561923903712,116561923379425,402469848453346,402469311058147,402469310533860,33650680691584670011621,31289353326164871090406,33650536567599693697255,394124871286943072905269480,33945864629959086248169,472847183614186,481643276636395,468448598135020,472846644646125,481642737668334,508035851194607,516831944216816,503637265715441,516832481087730,516831405248755,25962752079892577304348280902127861,25962752060549764262585005237047543,2337514919485463383937099796730,2476167837747515523381427867901,2525699946428766109927489310974,110874169599,86178107648,37635807919851809476866,3109892780192054758674024435973,111947714822,86177911048,111947911434,110876397835,3050432971794649084212494340364,139587144321126226558567657786004550357399794487565,3733767402735228284338795843857,114094936338,29856974723800339790458176694391059,25070326037989090763931326180462870,461828554846805744978694427,473913975381508598435877148,494455678061052546466844958,25475885056066154050721312542724384,117296390357397353511685126152612004619517305622824,113021456681,3050424500902124420003460845869,116243075374,24989077512599129068293972283920687,291385511383846930658562355,295010370147117758516138293,85080409585223917500413821525277937974,278084965896596592349352248,3268312835528038054057002471738,291386101679666085457367356,85080896343200216257398988732896514369,102823137603,102286266693,113023684934,102284235079,308311653576219430940381513,102284431690,3773395991840173693419877044555,696981374102783336584288512231770890441036,110337495373,696979375635865440794415236090395668844879,3773388737842498116878146539856,478750269027835068952154449,484784271504135513069195603,267197991683150166724317525,696981373615926277934134157719443315626327,37783490022612003590490,31560479225249853180377613014798688,3783299521305122794240196153697,470287788290532664729211240,8600633083084023788327799076557163,470277161668759962972721516,67797605706495997883648211980384342384,309522645683378482124132721,1992894264339822927009259099388007521128821,302266581756288517379789174,461828407236833154376339833,3763492480381354750471275680124,10304702164991478401066422056653181,111948763518,10304702166201142054406405964435842,3050424501049752422387882791299,37783526058004213338501,111950074246,102284038537,3773381483992414502928971338122,309522645737421677652578700,3525797111177821447951515521422,114095001999,299846219936483630902153618,3723878399419406515654096589203,10385831768338971542009828030419349,3367340786149004507199609901463,696982703330274003277621201394617241899416,297430878405763610013012377,3050428136091370625695795515802,2535592586705838537843216519579,2535592586705838537842948084125,2525699946428766116524558979487,114094805409,26043228021892487421968038046601640,3763492480381408740881655828905,302266581756288516842918314,3050406367162458202950262493612,309522645611314291016176045,37193104116044647141810,25475914766626949163754738743677365,5709671416649757704383247672157579768784785847,24989077542822864908519858592584120,70456386216624323759461067773664432572,372358007887384040822149566,43204940494870398008804077117526118848,115170382273,461828554846790351815905731,30992789678531565930422283925426628,30506011840789780536677421982454215,479948568225676996370371017,3733781910583041524623105069515,101210689996,24989077512599129068293976579412429,479958604479581744309408207,70457359891139638563532955323616924114,3060266366442401038075685769683,3733781910583005487027845075412,3773381483992360453135567294933,3119763659362643182769737044438,1938453072505124126963317885607733932200407,696982703574227489305465605738508566008281,30506011848043778176258150432543194,455783925748717205942374876,295005647204108173386584541,114097164766,253228318989209752806616308309103350246,696978715322273227601225813210044405649895,691534197451419366315262964140858274222569,2535607095586705468456820969962,3723878398533908723922275439084,3723878398533908688737902825966,116242878959,30830530399284500837764638585557488,3733780710070000138483015848433,3763492480676610742045980365299,115169989108,843985350698070795560546792405904435778039,84567298552,379621450313938518376616441,4090301387899555467252322341370,30506011840789780536692826153062907,84566577660,85080734083956028483959120700346536446,3060318349957280364977865232895]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27022247917646241607527308469747116674737753982249423135495334887817805725936363653150497699134190118953870046171724344554722141868514372569739736906264352063069297224896996024991973201947467259632953793767941358399050372581567588621148752877469252063526147768914247514659725574174340874656329774227145105706823140356417173069070933491012930164591398705386046817557147616200890983091552985325039530809776959522929531960874365485054311888253129339330638857180358077548521280731422526949293362851455247123371329058327258565733419475913968063315131617938408396868539215683697187496913484246956390719600585419419467578825352553303334136409037774205853173597139810749978499835372106384741426599359552648840263669679909249922348487390125332265288058291089702604316136023501473943686071635005053296945389273998847817780989860120266594491665886201159869579269840050888702076234095253210528347449978724531157561746545469665279957951998372118627510204586755068193882788505164926917126607022622855342054798443310555478151774186031355637919430975716393961371957540855184256587496883564413494879233083881034294371433671890129676113178018825464129731217988983043682264019711768469454566345227001265004558423881137571295877172922551705347400949149845847866529017539849460367580626877043990709210554190764059204727667512310555480966444979889232795218218053576722554866108049641667933257573212181521027918725136761262439508245958674509230912759879133440000483462428986552031171217872750919833952468591631432320203108653809920902446329695706814151579752086460389779842198618029540929245986829766158651484454964380579698737735541302852476156235196636658861815119349535659630755614016288096139743969092204763610397846032047587610516343399387960102360075522558702321994698016230611040214237694528869620202115003547695483298500862870662010557755403032156764293547439254051803368890530950637328929445052770210829861415446639731782884394880172256522197827466454486549914490665776847644543903239087561694731362029841747461519818295075804173973909848705113476055753846652341058629570247641183910939626791665174712839910509860674285557738971636404878281681785595362362131912531204937166348327408424036978521492057826443307605926160516419479995999290071864684102680581844323711461367344806651281618654373355430914008854972157540261960708396932562778569508233627133188346192995508927130977488357393900028139200431463570960036415141774396468778302128504310290545506388792232155251680890538748124423583440055495925811125640757891897440992005129922223185566892634287902988844033925079609567472977024189255524126759358101243506313753154518380660239195858872071011943396886900516171508712193484564807653706028170694690790527443882725393784584082253412700510680332941270420988046619930286101446438262979808426926712063491410674985042718851192058782873163269582285420720232238905435333432349101013361553688950353595420408624812773181991204965746401933902529998085199830397044348316548387969499742673170120230219241338925846882232738673343801499274155490768171650306035046570950175576410115839565496761032997884328549669028665500078166986190530881012786273414295505233000067849576595291566810975001650248177667125305815235842587171814312768874913356117139429685351555524441712081730923210918178002772271494225581780452183098965866076961886938977553595245177132370544007884024007941649539745525870100239621438913541165938541253378359963408773798915121311243765211966501335213736036148838678420058302033610620113713734468455413954489808809466445373640660713847601445495905825997728319481082763282263694129340076141516459635270099008791854304428463794800843403100361360799608110060028865689269311195667108747427100522299001227309038357172796446550021802520882166582534505372047015871670996074739623500327010023916383906263620272672928062490573180025796464537514178385815015387835067631296868974374976353670871499073825401104594646436181132166315599383873106806189223839613647845696745812584594791806577582919005731726767594549396233710063749359621896492046605027212928337999922031444412875112622987033303032716517816406805786842288081383511321655060867432517591867678459044001379263934869793423408996028527823669315171918968023072356942069693448598776666988132669823631923809583675110908780667510046335172610)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [77103986340849304360926141043612717569,25962752021863695313052498836361731,3109852876785534289533020738052,102821302789,696982703330828645146361929322973008728585,696979375635865440794415236090395400507915,3763492480381300654491941310999,113021063705,3763492480381408776077034000923,3050424501787622185336264856094,305885979562621034839183904,113020539425,110873252386,10304662483201962970547870919430692,25962752060549764298607203038302757,295005647186089369313841702,20528274693986792055417305246896679,696982702843971547809695795325185538789928,571742174032912832430850755511723606807081,25962752021863695240977312612127274,461828554846790343225610795,30506011840789780320504639868670508,2941500285440398148687665566253,3723878399419406482655862362670,3179184781248341435964895007279,372366714822651027402134064,372367305118461386107785777,30506011840787714231125196656087602,5397335743342004957008384139956039195459457587,305895129976429694563029557,19960278086147424687431953821438520,34831632655246777520698,3050424501049698372594478256700,111949287997,696981374102783355927101626065837685215807,83086648750900355681845256572353122881,3723878399124258614864468775495,70456386216624325530816945786311742027,9317956058027188911068416241286539404453251273538647953999,32470161148251430589009,30992789678531565876407676504609362,2047375332365407684828060050160025454383701,84415795448678549124518348053125010006,454574999821002989960434264,379620269776376397172642393,1747775316915505365225059051482657567085152,696982703330828660867710300640776039666278,116241961575,3723878398533872701733869458024,114096771691,696981374021574484519590694426090201551475,33649779844097590301303,35420667275173707649657,36601258895891119215227,20284846164662158320711406885868158,23909718829193849737856,34684040540910610682498,32321614270791040504452,3783299521305050712447506158213,25962752021863695295038104890937990,3763492480381300700669818606215,680645826567375713745676341840716476748424,25962752079892577412450068075025033,3793203037191682791817545257612,37486702611429177889422,470287197922664710911758992,459410703171527897864082066,25962752021863695313052498836492947,25962752021863695295038104085500564,30506011840789780536690616122512024,1125473186451626877995780006771354576774523099680019107,25962752094399687247816819125555877,307100071101152816676704935,290173043338979383544615592,37635807906642369122985,33945864616749645894314,270832296512713941435519659,291385511383846913747129004,278084965896480041432453805,2505877187106718511123523179186,32174472690159508329141,360275537912893099765469878,442485446296811935570006711,442483380261475680100225720,324003335781555780356018873,355439244482743809409618618,2505817944724565500779637281468,372364058473490014717514429,1257898213499540007081870234302,1257898213499503969488221246143,1267801729533547841065361478336,30506011840789780194313689543512769,3783298311641415378067088446146,35049271596843900279592537636475589,493257378863210619048628936,4090301396164705704361229619914,113023029963,104430277324,475112864947218479671546576,475123491568991181428036306,106580185811,479956833592163865285169877,107654582998,484794307758040261008233176,489619974782594029768020700,489630601404366731524510430,109799183071,34536232493501704016609,34536232493499556532962,34536232493498482463459,34536232493503851500260,34536232493498482725605,4215848693054018278,34536232493505998983911,34536232493498480693992,282922292578601187304149737,282920816730988899482604266,307101694414609308857602795,282921702282790828598366956,290176732940004500411257581,299848139496921533809169134,304683842775380050508124911,282920816586803342661260016,30255578934535570723569,34682797512225863111410,4863988756925354741,347484333773560,36602663928806581244665,2476171464820122279044031419133,3723877189607998938343701517055,9817716331555491812103613364081410,295012731564541987458781955,295012731564574964215747332,295012731618624756815860485,2505892906980809614469024879366,2505873561363520463010705937159,3819512132756706057,2416735833167861145145346495242,26043881732822558899625518589285131,3763492480381300689674971222796,19798018806900064212536808675185424,291386101679666069619839762,295011698492852656843920148,460619628919076135833965333,1377629194593401295419422526826369738511129,35569592490168375710491,19148912353176656261485665282659101,37635879973032500040479,2436525944407211570107343934240,2060145019929785945975989375777,2456291877425353621063954338594,2179001772729533281170834887459,3109912123005168592740819735332,696981374102783355927101626065837685740325,277154422952952319775224271699651990313,2535592586705838537851002164010,83315049540807017343475764127626766108254620750639,696981374021505136901748923785648958378812,83315049540807017343475755662341385107510759035735,11419293828651806597939565698497329610992620378,309520579431865057763955548,696978715322273223973710376501422668944222,443691420259010822885675871,2535609509748563515426315703136,102285611873,277153449228916991009379161167478526822,2416730997464582686614689026923,77831563905430719480449824596855048864452083585908,593522904539841064509327857251793105982325,3842681951956134581177951196022,309518217960342649125507959,307092543226093552830649208,24989077562165678022353925388538748,10385831797359241744817104956593022,4159633292952730481638818845567,279289906678997778231399297,3060313513663706087305293992835,33649959783549092664201,37783490024808610927499,10304672454428764718536550725424012,299847992139194520522986381,658865095573719212305854200108931993080721,309522350535433726526886802,305890702469599640033039251,9898816217095866442381053704082326,3060328028448395935792596390808,168166490379153499568087575219468211098,307100218566825491315856284,3109858921414632362678089487261,2047343430893508856518516177117276456227742,2292346735076584550212145894468149568476063,26043881727984345999176293940335523,19148892559436573398894741836927908,317309547632615659758158690172641915485339541842367401,2268127411667122595333709861802,7847143503973658535388816043758082239705411682559988110255,10223285293052291856124158849979315,317311739751245410837715791247498266083292263993185208,357857391305911442713318330,26043881727981984815934859117728706,42960324988981436912474616236541192888683271637341314003948057160067453896,156176859769755058398343457923974353493632987648067706656232886676665380545063662880166873,25475914823453546451572389402186714,19064558105406516364574902771889932999431824371741328621301942836123758388851419255772,3119722547176345631982457656285,4282227697371994104678583400641466611057955811,97988744164,5397335738024849575049956514012681388129653733,1630497373912140746649119025355020642737724187887011405157107941508185968219788283,13783058451583900705820522462023868138477130751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 607233587499274750390189296324598950423168179639599413465446916622441245838521932783154730300749003960315000257989580551494481058425177501788665893585609912126804833484838463096656195935613310993644213586230119433327362420413130259872956436698983051759724624471066173347917964006640421551929126677811499402979125869123307653645558117783886743522876723991996780861403528265387915630696418637483269486912418805098433190196679685007419572786418389322390738122368392578940876852828636539056111827522049375649897546334383538735816917608494826939914533714738893201486030125512588426447100471099515375667622428388280871317877763235815393647613871449339312138068412043658212950175077758517692882840130549171067303930659103330500431222479802803788986778974579326280181605608134132163627320911988390738987363101224877656598663850286631143128632363415131557337000711037191741608441623831962022190197526887759597886597636266607513470158312323525288070507001049864229624649595588369382516663604634352053945705822934587786590973289124478211117242742039847133815835042199931496458924678991389491272342362833605714374218960292346054934880496530930594502457292990172145628321755122868838973660854203727962418353389098560371171217404245908504766135510234150569578553779021486981938155796037500286067746250698969069447321071395163152830932164835273041134715542855008198956646898331444849582172526214803540653576446203088863438079138460949898796119408480645655189545705032336937353425963531476050237028290065314565489370324583801764915976952241446014184661444944514281589168629310772561131730793840889675809813360329358143177709241874544876699153787990334603819544275344749364216500020424914129825863112606256968438807830425829854058108819019339732509679059004867082399560768464649664865861899380092599420678657711964972018541034647118429305241373684849512506527182563235452140602772091191621008492080955469572961200478217625396086840811894864382429272963364720675186218780147888770911968760345138903251513931901730033429313900078890418393244521256615085054468281940932104166515780744724590651961644906440888730819379865824392645385801286307919458041661644397435644654746355309694934429064765921609637001768916218539723698486470786213303122265945292461840965418139696144558717206906622087070494193840837895395173072984957347237281055822901979605123424241495582967763293628973381730586841607589659151785942655347927681815905803132184585978519575332095144058899107559996989873451832029714012304460417130368395916660423063667814627560696012379017713230810488084277356348869902449650784317168142140120503371819336889456808809041186962796338048464388445536345478225661789987490971017865156625556561141865361499787300366011158751250305058091164304774512610273258004083318503412810990529747880561411529294598158400153915375455669519965641010343374500202987461757279627967887608716524028677032808701036983826731534806961738660663128058328527023924445015380339319679243131868826494312723948829331007684024573293282803062241943927714846825115099766319985455111491549695308369478310101118458882299214156645016949893603858753397684625481959478911001403928072138903245095848270262901994111340621423700039756682999256253613630316120546865779070327482579293279743208768452029502637925637089971739603948351337409740434829225171256576287885990043069277130463774464592184072777196936445438542410655552549214572535126563792010477581119553612493149896752722689301811111860588964509106867510403523037668968802395570904555286250047966657913135683749451316684409658559161465337373954915060174364582223935410407809064098449386471148406377424499462307631420514694920465850651483417346037855454715115461298731092256253834802775565)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [231610463506356724808035899463041242465404856328969367376339953504141343429811,3138925054501040514326453443418023682092333586416390870219,14006065884959771518190459811669526485491324110,957903260386841246432690249253358284573450054390486275,51428197150765670558158035279942816858151873823502354265019672,1393956766192847479054824814628202761819425,265991427046904532900549922,1393964077190233026840677726772203355411748,1125473186273193690495435806302118689965776031868654890,2416730997464618722024078578987,9612937585880030404177053209725538007038655396531092526386,64481527941968846306962201093099468943267087740358485071828285,7871280267449522012933440070197977930347961438644809700684,117291216067217618419757989511375169434893341103441,2052667653387236356515124800078343146804567,84415795537766710180801705832625771933,960894953568836277347217360715666036766397214225307059,3451287888154661345887012777842598564922925886559020635590668170794439,13738631220989491523634074472511866071485289931,309522645611320897482626509,2495978505300808042925529109967,380168002392596665094567311982422365111180523290695126,15543218856994509716247719316649670352964897101784313599678344175254133055246841124351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 335602257299248797113019296015500616424585837485473766173818454752752132830764062031791187444815072194829701312162470169246338418137975892183653450170320577104856886922478354223499611116286396326235999470815973300021363709507299806716294246480143708028337838683495632522453026960118650704003240489912533425981693312018479113572608914691807859054115234746859555737285979596436079416052527139310568259605701877502874404857541195112362891472736209571248002960189037188757429934665322881459435235477114500535598028018160570488129211626516300304214695051282161734681949548161842185495151026376457659847372714061033559495577372361307315420575294996639524222512538838455850705558063124388712698795029788172549848330612593448013569445355712770175669020130859356489678020754319243687617413590084202330173212313688897679035084497227250977246094692751487812413532475118470657924994216565556551993404547251066210309885271207964190287842137415098643296828690037056078398252266675854397177396450671105157586192442498615965233223322327456399088908418603298862863756073215171048425860336793034751909470899300924023002571344937176537935156232125504721097699327227712602007830231078864504830712264397605713523526052486575763395152901361373125171779947745950178835453371779218221733046593679784629388792052364450798816706537970009933264467338543664655955002428581131246298114701232499206133748933497843639330449969239647682058789264438203662677974285677446357193961498252996625631968126905280091775594150678702213688049792894821361984022156491238362230887615876265534651082574910730711863695665677706072057929817791648342770005325805299086272244707395630692743465773404530590874944959259123269527550346708916458425027265983580548438882585662790431387060822468354920681694695024804896380106268565412317133921107832331550918431454503034132220427462031470769750913746888115100123348351380225951653409415232821837940246618547707135295169866515305007205565222930106350016637108658095607454462328911050774515003694656005521032173196212624781039174094238921227930377236647106055743474744061510254282981272912085120406981250092092019581929612987936994437488744690119847088371409635301703574697972421491406268298359778472069598225565436770130334152260434893885503040546684470256748991607436193833796197582147747965032869682942644568363466537381347669532797437896472967199405773479595299745556193242208432545116139038517360868926090871523410843398146608652823159647650733831801723748208263548469060456991900440838786835223260882985079243863538627914307244016726661141076782966501959495693127526654509689123149988809754492366029965892788162787722555221382253207020066286929324070266319953154212981678620121602479373776790192485223171338357957413300587664143394378288580843761879140998061353864816969292406832943937756115038991066351737)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28272950397867152688307336638943031168678750079817410583426955809332893373,1897365583129212559190097782022318392650054147027094619353689431432633421946394329,2278081712621663925529324230365,295011108088942715088803555,2535609513438380746313332135655,45677323562231731524274072920384882694458347558632,2535609509748491449034037270249,5397357526731373475494443725714463767805499131,295012731672674566862411516,3179170265873301733925773776642,1897365583129212559190097782022318392650054147026526711884787184660762898910386050,1897365583129212611846645424395711713008410290745155359704311184446178030185846742,3451291182177226323683258028634323694427621802541964721245692636403681,8544987157372083940623686289876463369951514466285734882828219877066431536767387351637203065214975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23693590332273685136573275632195959387291249365361243687987592535161829042699992770505866561028237228264244584868882313406704920887859134817169397939382992319378051946885863764919178668390067618046461798280209873895445338349300394685897194634636730042529260780829963149366393156837828968230907297988553298724202814507145511925391867951885935712309128801009187801809705357038932503822406977268851406871151172196557160703832628858432143068892469362866960172176716509637403724052039528259696022548163887402825803126679460133503825599074626984833334844906335560515640500541054834668101274739970980535811257492917497863423468142414680800253566936236728847756064964839767853292763793327450391508615273232764625303386916542716296224590083658162486956748723552539453239253780497064610769923445154972207528660746397732173016459323132173190354242437705439099266993905606136009701829499410560856425481068971810592464723236836941394613852463510304260412311849564609906791118083579852230057232168400995553523027420437023724518579130949014594291746704819928822890610366396792058178213287872537151436591604914986572700824299467314067992712705733589678643472363404322969090604098817785033531305602231385998136879491465382848482816964296464780439865342682940895366411973732629306401766469377603356877620067007631753270882144912000766016941912317728826088160865841823943627895694830730523491397627509601667176562590104211324103091015411657004300925315352092851686500739907744648673226962655329248533458968413870890836912578171977048528857147987183750483757468984157186780752640821390842771855467329000519834760978022504149715328425761163905943023040534970424329160435903248678416320169277085237320325640438694444791800959135475093828497047070950680322260173841216118546571476953474173331240564492420031989267853168542489779568306537634706099721547040322247031764917857065412853276841377600024859463189193150650964509701673710881402865756046034319559989763146696633682206001425821648547321831565854694460861327704645955185834072993863609304112460926491211421914528360097797884136852812221584887618961747664368738640323804475490267294718602508014743979876663061948255741983386835214166887673769021738035227053113699732992696686244855190283370528438292555046860594624155869921738024492928749173550700352725709145081457230077691959920323559242754844736512445981670189775209250450348764285290853265052927941228903457259692112299996422869694742940066532176593053571541400704851827204507755156499607325032317853015420917013247629673858608976574160854111322182157306291136258517514366698273472481359738875548056968625425276578376556532704610217640326471053206308897054370018088742899780536395030184713551106975307020546715388263938191472899847356380474044259331995926782334051791188918394153672151626059566908625062235629565305968619777983475092388354342904938614316935006676078691452638324229581472266262261736003271078856894)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [231612009659327704979259983157021288165289812869409379727384907274170099800072,25475914766627096899847911732516875,295010370201160965587343372,162184477412298826322712789422541314061,1350403944430539332438731522341208832808999,24096770406033785638477357816879148,2387033729982698209565729757229,20771574470294229302108401752348721,34831632655242214119475,25962752096817538851017280992876600,696982703574217583366856150860193460918333,2535592586705766480249178593343,35569592465992276482113,85080409585228759254296400410623383623,276876482834883922386098259,696978715322273238481558189741706977777749,35569087794527936714839,13955308070362652726132898336479320,309522645683378491520424025,3109856503562993133419739551834,10225193418219527299371861103900852836386578946086748231790,162185369996797057494959753289936345199,309518217924302857793476720,290167581445112009000786033,85080734113695610434880810926968805493,170161792617184608397706758685618313336,19959772940112653781115855713048697,3060342538067312797528396535930,85080734113695610434880810926969329788,276876482852898333780482173,3060338901991577922423774582910,3050424501049752422387882268799,502932032605588156948682880,2270449032992933821782380903406934020233353,2535609511667114973284484847756,691536856231969060364920366684918390986894,305895130084535885419649168,25962752060549764298607203038566545,3050424501049698372593137064083,270832296512707344365754516,168167626213903181131345639724951935127,3050424501049698372587767830682,18243686561005654557808087485114705637470836895,388084079850297963568535712,24989077562165678022353925388408993,278086146560158352881686690,170159845505865075983268487661552343203,74445774203715787254945616538280204452,5709671416650001251754816520731342320740636838,2535609513438380730910772795559,696982703330798934589699265315005591984300,32617663014660034664621,170161711596501843242270540642640173231,3723877189608053051911195859121,36602664199287515420851,85080895838114635599865756829499791541,1285060426521840917218436199570040850421945,295010812923025336249751738,549939509884731427354822205739844720662717,3109856504005751019983640271038,3050435381382074904257051629759,3050464403865959064571037161664,3060335274918953139165031372993,44214974365898902536844484252674918008472383723716,20528215254729396253992505972136134,2535609513438380717724418382023,528232676876017020910547964086997822909143682213523502667588114648,1747775317402065267490605270938613531842783,4120019202840080170391631829216,3050406367162404153156858976481,24015403015424706445376282373134562,3050387024349290319090063022307,2535609512847994848568916416740,1938474340153056681988588876679491552418022,2278086547882454810214640326887,2505877188731221003691586099433,2515800053039407760213662439659,25962742176372263129407868882032877,35049241881443712377145271124760814,275657520292902210743572719,84415795567531677508404396564602951921,85080490189924980418096507144166086898,2337443590648406740186889230579,295010370201167567222085876,204721719982592190353933192301741644021,74445774203715786664649797383481399543,383170293290662524400346080925110632539191517112375567,33797732162838648166676,357850307612056555664677142,3723878398533872664338930374936,37783490022612004641051,2515785545929374127323915163933,213351479115647768475856320331592931614,459410703171492704633395488,305893801954967166497823010,25962752021863400147132925269547312,291385954213784485354707293,28272977357808395221457510348182217395461582357815905884375718459199494603,11419364615360143234281420370750895949180967373,11329965605998184449905615719940904374116850136,49417832540744071195671593877558272089996167823022101703727585,70000501402094407766448678844439742393026041143176590400997350090234134646722545370552524215268907519]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10594277394197326254335182887099682425511551641708255566065546249013059384174817008755310871430861508692958608398514810638431525712894515653343442618138494533209207241179272785333424668225913160074017689145646681799554841811254587824670650604364127644960877932409966645459075870732395618757349595597049892630816059421842607697625291136191427596796976322199639787693379183213580910977258214473414033076449283233160104146344794719847280664924843188060418054967211599769557636830605194996842661975596031225799416248914978082977339296837630420708232487971981185107182130598860252023424871963480815727638808005218066788587730262685526594201831028157662977545815590592204928138032806533087000957895591516264207329943691129172217791513925129713143762729211167696171124809014858845592272925001304229136432727336738585564785341109957264727924396070308175092435258650155482561231156407897227549322194554626653841454052722751011012423460455010538759926869305030845495226565593535173839987386559649750630129698815019958563653359225857456296764794709352188735117018722352034823992153702630740623223017976578288722261331478635996484587547486799804295433248770427362356067908362598931486747752211264979809699252561368643663096208747397925650695675944481199201884133223171550362265905745054228533417464597762620356579377310126748371812700491280088624395265412914994541313296852519923513512400140531696734538248784732038566490660023846013404344250086720963071123154742125648954460273130540919748669957352852991926232540006212557711714110141505346719701187739808353921968145804378764485900282809202487819536300796338042301271378414536634053783537057632585096569270304244957599691584260119410843340769228710444978733007390459591307198621941162602739057370168761802873461902737336915227671877712914426532845465882039407228324070876563042634263236906505969204822825292908775474122630920227045644840688480613725587163954260591101292391891854773398183339113053524735029900498683654639878942433901053519513642982620658163792490511137653070679618811022828614279902290682543992100871226545883043345828110688119026753990892835995513178823496569923193952657102177552874336761179997408312014784557425015735000196695518271046587740017171114144457411368503372816478077953536035611668673102812343396038736565862562054753861470187780068528943052820616374606507087424044248510667311940776547143069169098029573929934415750552931434439278125389766358311088096463255899813148773400596899588038635807770058336533458847215538367250085088112304812919888720218446634326886042124507501724718640059899523001299380609413831776680252948664839386079733197772743430452950467926632097864453195849942588919361652585421645064838354819023056445404590885292100410340459757283989173522552272112979902315164645968518129986560417849895007478568814330512607623445225526733777003083494098068674600924076961553691028694806971549741227655478384918834233314263761116751479658907344535249895272282125282577378905680648706924730589449146109865196289236898595234844548136017774834378918453882146860008498211326346926894234225028615204867878445658122549729100233018294620518343800504234906035662026773318760411905462358845007978733484122670599028862289684261926491697951389879892967624)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [231612230515166373654253508506070875268136166472298712740763710312992721574437,162184964348604985494857252019271506470,36602663981589582617133,299840317068524611945896494,307093871986212386994330160,25475914764209097524518883861436978,3882326258719940343936451811894,37635663736470386219576,299846662153929443692812857,270824768637645866464057914,37488324131594596031038,20609384513268855931935374398495296,307089591747032948176329281,307098446184188333862722114,307104349916928658944432707,3927605124642085444,308311653558191823258098246,305893211515041618639329864,35569556421802632583753,2436557383562918052652147776074,276876482798848542256011851,276871021877967608932833868,2535609513881102575493447621197,309522645521233511772428878,459410703171527889005484625,454574999820965605759785554,1267801730861713414372449491539,3050430545678850495533756324436,1267792054142494204109090363992,84415876746687694719104620514742606425,8600633083084024112648552952437338,10385831800987052239343518724266587,10385831800987052239343518724790876,9087618921352024811390322480585309,85080409585220290722954977637754509918,84415876746671973370733302711711668831,249923746626636680276808656936198347360,80427868191265308566993721445680716386,84416120006802767036113277992681085539,277154422972770233947747054236986677860,236630168396478300087043061359214991973,67131287827721168169719828957738572390,1747775317402065271117677877687680408787559,10170294133399294109292869080947827729677720168,231611567812679501417750233257231879199132951692511929940361324614430174976617,696981374102783355927101626057038639700586,14317775398827192630992840816747663542198671979,1137445807864647083870656279453923267145172274601892460,1248192555934793988723529972610682611881254232887859821,1328619227943643265179555042191337421216369,1677068371670753600593998911891938563758712,85080896392752877563080789304779512444,3179184782133857213492353768061,691534862065506381993547226121776928299647,37488107697126567352963,37488324114002409986696,37488252056408372058762,461847149182795861154798220,3109912127876279968501304203918,276877515834509061624371855,204719610611981313057817560680578194064,35420847241015636302481,272040926085408733606451859,10304702164991035156725125017770644,37340732067853147478682,2505874764828293120124231490204,168165922333009920608984598455236663966,430393531643407235837729440,305894244640800547561446050,85075865770821159674155958126072830631,25962752021863695295038106232691368,17850550900179861893186884204632748,379621450422038109479049903,264778664304524769823431353,19148912353176656261492264768346811,18986494583748145968577939650353853,3050430545531222493145038887615,696982703249619783404944207696114732047052,305892768648965311202564814,299849025319003227543575247,2535573241530982873046192790224,309522645611292308568742609,309522350535486500937538259,2436525943521749829174854392532,2505885649293406934004113480405,305892916078840100493892311,309522350283243135798516440,85080409416844729344488270072202435291,631635859755516942799583328910709858900700,383169560621908991149091840032848311675872798493055710,25962752096817538851017276697385695,3050424501787622185336264334049,20771693310119853244839845563964130,2505873560772918304522170800868,275666374730057602871630565,16771401888260292465008200579203912894803909355,32322569069099636366060,33059159596418252905198,37488252021223999970035,2387033729982662174168150743797,35421784130494945860348,22433835009961551174398,275666374063410497268652799,275668145167014355499391744,290175847388020042164214530,92816416381565961351031434622148400364758978829061,2971186667866800910915966475016,46773628005604124896119467856474943560161574460170,2535609513438380717723344640779,2535592584787088904016773520140,85080734143406172115689785660422920975,20527908196026019966970600576490256,45676252935874829992570778231714462987175290149649,3050356800613450073411470662419,3050424501049698372592063322901,2505817944576991548189960870678,20528056748832210384516832245717787,309522350085040771729627933,74445774203719413442108641271005518622,25962752021863695240961919449340703,2535607095586705494845100038944,279811905220486822755186775288039217954,3842681952546502449131768650531,85080896392756504340539633194451147589,309522350427382525747665737,85080896392764966821276935598674090860,3723878398533368230394339826574,309522350535468914121022352,85080895838114635599865763428180499346,305895130102515090966092692,4278471909355921905637561998230,279812878904908069673603906664735579031,309522350535444721643166616,309522350535468915193944991,51428098921375019065187842685659504793136987450971669485951943,309522350427345129734839241,7061745375082159050,20528215263190548771623417768877005,2505882025615091082925696228303,309522349724715414117587921,275661653210383417452108754,2525699946428766116524559080404,11151684884940129915589644085357694429702888405,25962752060549764298607201159257048,168167626213910435128985185269029706714,307093872184388361979370460,3783299521305032669462499662813,6204242416475984126196576849395020119119422891264921213919,127330109584903716667776180719116510673330929080703620070812404843627410936981861589556203,3050406367162404153156858846188,229802868639013010159172550426073579842316356680468174825360930852006130097151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2844072390825483826508929073337135144128868222836761983672652351960209575575045785799502982527539687023822741617076549042612536950539705843245202054647771990510977390301285601774093457342412234420472380674856025827526209330986476852509350423428005388277539755708117906022101403212975600287794039487593421052446913213631516535025864103833333002822542630724272013991799688634271719428060480968555615580908976011841051712556815174074412969831293160015391825775510174369970745523974589428141429569921050608772763266203926601760723751071654182769294967894844350288662631672497632924770548857307831642814175272743630407643439893906827294227559959080968562866367629752943978784797375218530027000930330160313592445704937120525458979780492628256302066362992110811569116475220319201556289971747809688124631499215096633069967502239759979376022206943119970700191045092254047202553548940814745917459292928074818142767332739905053676345534210998263715144420409603270270907045401096555887034763602623403378100301214986344197825384696239440817070680725654549257451298292322139745957379436225691204750204927362292556327978933409052949942748956125726398954427091445683860257909353111642926675433849106222280262184126180844100686025766794569794619955778261284647003417506229446747915570957248900506435126456286594302446680301836397071150784424163042904075049693362538501439939440648032598877582399529626061470522101360655699184033095983009063475608135609798773938636300052056966881770870127230780238609396579275236092820995841026477945330156560654844516841417126071337912430668053923770963889621080812701501933319855084993199901286424151779299068615946216976926779557010364486809716510719774353188397587818409775951051924236312569546973976437242813395768947031771125416685647964733576917227533358201065509240153898771037988257095045457572631804330647441262477935424811744979980824163561893461581388892888276392134477279905342041780121332429945068008531379473387999460681874525389027661565166728372272549570883595979568448492620947020513576942076214174640619809853789142024333194797459358654602506583789254105739326622992024458098022759763172735916896553795786271218772525821327234445623740475941008036545113871511602202897272725033991036588226274943198577321256392763373790975932549809118711166314267431576043598052031960698380975694502715815989139012572729936306084939962401111659176972133280646748141572930023634922269856576502173681040534400408587866544336459099198820178237530803167416550570890996188690587517423755977895610603289342371661875673027032116710513280005224829219041795009401819921084320742267158431781250545641642372490668364863066652073813165005847484241067804649643420411083645541503480695218457715245161277088472192859890226890159995918652839490686882727804230120456714683072907677099759471762387218021135573617985477353542509052209685634290116224805757560717356431890463009342142196741079144311461590595734842705294512401531141720639600939478720740050968741015906954629035500967906964630633490695041156362724295276061793722249427991122015433092416421913754376340841893134332960511837529785068596151694485848598822198664951237491668985738334403248520729056383475213132217116462256995016838667585934595307925742718752242750224129639614122699142016735939258054647884870031196674557389602074910473789262827318767441963325660700790355452356544680170490358654820662383161476246888457753392548037394282781464094268655168130866409835488833533579021194467491874268669872297764652)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3050406367162458202950262365311,3723878398533872686337485446274,309522645737417289002294403,162184964348589262374589562671094471814,3109815400085126236027799542919,102809329023408596409306574777260946507143160345557347829105874177454567799067700485641942916885781641,2535592586705838537842411216010,307088411101245885639859340,26043881727983903277318524911262998,231612120087265962619165939702858142409515513055357599865296582995917814078744,3050483746679072905235707632923,2505880816246603589943026130204,3783299521305104727055732284702,127329805598198828085811476897333454401006064240509688628329941660685540278031299765214501,355546171882826614359959043768870349729546593855337329650494871320311856504102,362783177460158876573932230331913343970375967896939864902960970320806427106599,366401680248825007680918823613434841090790654917741132529194019821053712407848,369115557340324606011158768574575964154347507702492236583357535711633070857513,358260048974326212690198988730011472793103446640088433704658387210891214953770,366401680248825007680918823613434841314036492436891285863682748586447606881579,351927669094160483252972450487348852832377744353686215358750550585458465676588,355546171882826614359959043768870349952792431374487482984983600085705750977837,370020183037491138787905416894956338211205341938542400155427069321300997709102,359164674671492745466945637050391846849961280876138597276727920820559141805359,70000300908838615441163081586624916177507017697287284814915186369114857778725289754695242881154882864,290413121686836254434200364701483401905130719646052294902217580441470238924081,1699015334068559594775969515610318720408960524440305774908456409200207050758443016187734596914,8544958607035963798970102732742330607683348067928295416411739341824648545679484232258057333316916,127329805598198828085811476897333552492693301248817341856709250562370828555543410955656501,24832019504034712803211105054916208349211799973301422883233724646302776296445531331895,1043085767460444799678967618742959475323248581281173331209236936734201939853937111726182047033,15543189159936380381568783800944055136124477351527271466563028463545047247454479555898,127329805598198828085811476897333552528615550438859298685905795347245406029366291098443067,842214023359763221785039460575321673786523352573714661850029751338568438784456378897021391516948723080511,127329805598198828085811476897334092035884122914941877915274438653046460672298051428359488,2387033736918908172859996249409,168166489923538365290896366932446321987,1043085767460444799678967618742960680747464126929296668089034642946110509416633878492016221509,2436487257009934314915255262612,56377825827973983313369,170161711596501843242270540638076771834,1897366487754882772358627415410468246429939572432078125530646760999799279368248828,2535609513881012422126838652414,2505873560772918304523246083583]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13746537099016254770890126416457724332761831220503179764399217145496966671067954002637993156592154649154521950357676476889887949198485347262483740237717890983242355564400097772765108595555351946888127663887358503850797267745126684203618827004337849503510528613081311249054477096455250214039741181893813028835163766403076725996136989702861155803571301627828070573101720389077116454893755100439066116461793135338783468692547001904107754393663387137341249736420143228049835770483992864321816343005685735234136592886810226038903039205745558115461286895553869766776524227844705567118425369896434254050879688663355219253388227343655490743856367696541615201485667204251338909708698639410747595075822334860385728331989131298412064263575131386802595388406836265234322076030943364054131148936419465994710624129089039097079604272345269257050237257108990636275989121947211669322017861663107654447544251473404781711907448835092387250358163849646776212619423381925715969700536493317963417231549907988593410471976454024273033138532502411771938871806390842835183719707214333822705420966622694426399034825736128025616486125050123075741215808796962253480102954911881914695616208058883400130103503745126641841897423263759884077730512764808983039276768840765633929691399920282122042175656384100791808207886504498087777210773890606873895666814098048011769706136194647954257380860697676874403000856741608758191056761271120978064291029862631830264060863684919779756725232886903690786429000645968435902967061859453130890631086263809593726573630697829366160095890857806084927522232662789035997484050479541887836358772612467753699554487543339063686820819345857995629137987715984346161381594692623329570214805466777203869759875199872357665953945538689513420040779565220376722605597278094756930402395374373263287620262440458079245497452421649437262528232512619556036337302847828485588873436109630145472529445117282702010641180163466655591163848755250587090541234796356858131868906842390331493796085331197602421028452315078639053252900010981966871190771421302621701004884609043483850618564785504508844222094254487532677678764580219852947596802763822323480129825697625949014032109508382689880777655588760950338287304695265055667485881469013153085584462639981400579646735533644652936110716188207955546857087454570584655533374102324525888607311562425266386413852698805140775496318409002211082319123681596013283429498812407399683909742161826076428980739698528760642397480140237057284255129567795409371568219074495874944873933087931291868445702302533751180993653269596742009385229106734739351478638861156310140661647983612659574250443400847248726186530494546940709619780124159395937993032105713558515884505364943817173894626000933263363704193392505933050537637071681146592500293063479852491866473504803829796948567975314632471527563030701868509115039473029018609329140541267117518338654548396234063141062010707998366369912817092618599596934353202813824959931579436858155823910144312379780601070732538222059671408820396805727232000823407154089262639672695658071100687180139094168785066612047834717761988762)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3525799527258447132141183704582,231612120087265963422684010670223174613029732962900086853653964570015600451173,112906711133438861516108431621054600356096385883751,127329805598198828085811476897333920327544992832174474254592762961804073661067912030658152,31732093114755835895402,213351479115639299944514897552012353137,25962752021863400147132921242689139,309522350427382523064327797,10385831793732464285973217432346234,127329805598198828085811476897333012979427089599724494397154784866566774044924586699660930,277154422952952317414041030264829386374,18421700565165500312196900035183871742348697229,37193103907133142900367,696981374102704072153261735633763421200029,10385831793732464303987615941828254,84416120086030929107583693624746057379,2387033727768998828933336571556,127329805598198828085811476897333920336523362453426328107171864633427417073395740629409446,3763492480381156550302202994346,127329805598198828085811476897333699669145407668001050037120024764637911119565931110440620,2535592584787088897419703754413,25317301363774532001852534943972806936635978884105470402654879566783873832200773508782,1254941491227641627969448355537074281226132746578666487069980829330464752542424310913412832943,231612120087214952781407053282916370568370455097245622041819323594251793571504,231612120087274190945470616700433949458942519715425000532982132469332343496369,231612120087254444890782762227928089828751831509365207702594529510972160188082,231612120087264317918126689464181019643847175612395104117788330990152251842227,309522645737428272843038388,305890112173789270858407605,259946208121448173377920694,461828407164722774384025271,2337507669619858438122719321784,3723877189607710707967549284025,10385802025136883935279261779664572,10304672454427731124352693495111357,10304702149267915897954249730956990,84415795537810231953011675853434986175,10142413171556249846133802480869056,231611567138677543127071616067649469252290369540652212349813117956866982485698,231611567138677543127071616067649335295372677976332931503911657937265787870916,71786750255154611560057517348058439365,15543189159936380381568783800944103031724136098015365875295046646574529037870100061894,10304662483201962970547867698044629,37635591797640520965846,10304662530350955433283740732038871,85080734133484513781951766325177392857,1307904426612338266212427943435718113315355289776161744384903327585225127820938511091612458717,35420342837857370808031,1267801731894731082500184088290,309522350427358332196888294,25962128096456822802554303682223848,10304583298561663710102259663937259,265991427100954327108984559,85080409486188720408187519901994622706,3723878398533872721526152503038,295011107998866309462499071,251482546468226288100482819,29856974723800339592255804840255236,3783299521305122776650426031878,11419370053894946336970373285013430024183947015,20121408169417104126361673997262601,2179031993956508213441542364938,2505880816246675819069200408332,309522350535479910310223629,168832483719567635392928339428204650256,309522350535468910897962770,4558181610442858260,37192959791947214528278,706470171562447216413640871718517923539099608842182423,3723878398533872699523302989592,153833931377792847520508659304428458485582438932254,10280480696136840216325720928761935152487816606018417171630191123643529238601065811401068126150444,209388625717680112727797495256625869972145987032812044320388502188063878012818031423496054,245252951014500257569193465950643167099,276877220794718876200476540,20284846164660682256897749648842621,2290482428514581823960174444265534636573261872820613369052897531413920397380288635191707649545484983406165266243714520581699835633554,309522645683385077314592668,170161873905285387496332415602447064989,1393966071032097900415764874395086840373156,2357267557714295065875093495718,309522645467177119419146151,379619974628471217819819944,2047347418577496177410013833326671870893994,3723878398533656460770491015083,197400175179536548943342957997673553836,29856974723799454148540266781777838,25385314061759374729135,2436557382529864254574740086705,3723877190198438969444404993971,2535592584787088871020418604980,279289906697023172663287734,3723878399419406447471489753015,1742360043926778096590466979967491650854841,2505873561363520392640884776894,93547479481516040617842618565069589045807509020619,304674690433802035743039436,2535573241236033231803560796109,1393966071032206883868296667699119102664660,93547390278535247063287240353032233355886498029527,4697656368269738539678838366954057035084871166065746695561782824326061994789444569740155422225391158373097471]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1081096393593947619461299134263050158152410596235311157465826732589927381805127745859712815802747179875129940569538709381362007982054743680058773686670216545224903368388819430777256464125681422537785255894598648346358656649580227363277354965055520143601851627166597293408153392672397951521099925568524459524986345138156782766705973065995202397777846622534984158113965637471674864806260643037544772409203313623057024301222706559254161410462601323401490790070803047859946603541092626801327092540380992887471392204387877566012341199961930429866986976770829145704609767571109279751375079585426070402081635037236551499658484745706678162319153604684848163661594909089225054389760116677070135238542306893929855770988659940141849367253726818006591443780675933766024959879968707378577638427836966056147361783307753471064760255249014305138629946258539033062320075311790640731146853642643026114102283680194180454054161098267760003063847141079722813540289785138350162412930515733146539745950205513497035843577214233190636700116854497462564761967275951847170758579999356287126418228314575139663678049099101997008819556270265985890185155113800668059601613051866072361625592065600173179576201412124093326151834668957973407570618087398012607554501234508703274954710556909143781176381427284733223420329016591150749360576404755144052756412650998696234737114853130991546456358095610422114072825516219269167879767709915585972107647172296287916614006502574334726536157280882521228481555363622469218817845411865300568788228254540585852677922444485552993485763183660551678346068199554335390056240522171846982795154731181397370273363291425912065767427134148556261222337114990747500141645903957217911631472138347383317140562914512325416782970429859373317338889061080412946957683318739691428935936844136399727508530263655879728679444606284191063147682985283178650614846083633028178616874695181325367434239902396224422652035520065933350337231193038644493051928275856206891631788827843088521103475502676066202066423179003157589005057097096062047824161428210661785715569810745189585955824925304346469769348958105920422815786341774013467009763858594397409776140701443347446966241675814252759850342694373486861538614242935283304684137946396281633567164577343579664969654432594914686463670260301335090394744020821737489681509956393291576773137604409820066168565103317462264159949453562870114991412053966349335489335401065158459168029483745137535723952551023669464568846368665733632587281381969738678181125210999414717258897368327988822495702518471721332426472857379420188724983693892869945287900993699449080666999653102596583947758565405229318674361315709277844427212152488129187462441194776281855842801251333210120641915175467767783601465611829702131012354614492008195216389477536214793728407910071441753864910834814675091907870662229668538547239747814821000819809408908372917441430808875334820563113018769119619035753732180265897952463091577152860317323994783291887886899378357976527546042449331480961361137017636991451085232353558054556825455875972437970242353742306042393452136686591345542596797966157312655403935629015812772866808350506178535351457445041734014514298141969387250131243780683250598450829941709762284193573401426693981687893811928583181238026451995403398864958879373691356580472)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2505867516734332337680407634036,2535607091896852204368834633845,25962752021863252519130538968064181,231611567138677543127071616067649469252290369540652212349813117959067616354486,30992789678531565876365894257451207,10304662507381364878620179015966929,46408252830416905764208795625849718115499338047715,250569781867939844448114086296733851888,84415795537810231953065727845861957873,1043085767460444799678967618742960882007143290990251804442937966085542624243109017333809750274,20771693316163154681712055216021763,1532004245303536911096035396985065398873558202795068415281259134268612950448157513498396664111,28272896440117168955233285473000460824409446019556857832849563531571339722,309522645737428285191496139,260551891181435958332511601257511133644,2060145019929785963570591343053,33832327020622881016240913838121422,2337507670653596796545680417234,28272896379233098526253859383257975499923422604532828552723591056794526168,2416735833167969238120587764186,28272896379233098526253864865004327005883574153064338170998521609594053107,766340221563119704361194698819482513050534713323037174,2786699488062860695004499028956049856436337507811565280059396170387625551603311103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 432481019095545937725479839454351926281065876184430909697662468815957344652724585407105381742316360337250098844884462005661983887835179301746100508067693192092758572346016151499069772815367957916722790339309272321192055183459291649301677600205691744518166062705237356331602893304644909719846764530846611115116713931847618325228268517229373370183780756018042183285947790961975412444047845624631046987398402706660753539120585813106748872914575295610724371388443201220430011119897675339942571517410831870142296935491871654092682816877612532231701793025733766178101371324722870815256191538158579294489187977415612723942230606844444230130049770203406844629792443563694358795538081115372274414657497805214135228118146548002891600090926431958086558087531602637541707657559130660917903535965611564017704326615932566069342326376957303677731913144740556075277633795283153442802611059281906865065132132966734414721558869636111691421951456025160357970741434934654368426325158328165986428919435156239179033589132886030345405159860440633248682964002610489144392739415128705048774493011816845752319510307537339936910373627853569176757433616543865530913167635687934481267227459753133902621358330886074438903688723082225000117244671052947861295762337599022300299623355639924925248183099428673313276264209113160868649274032026268788057879149776164740656276439631405623383442290836018090557761449025999011555082748370028514532835066205438823021136731382842452052353903116710013265117520691750364870195379885335944858285156810863864991423335709048578562916756031765071613645996769975747295772322991172733349540661850400135035664396355485003554258214543018441744792240427581960074051858802035843617273859047660026467343832285878092441072473829704034346537069312494766228321921383105557783355205165112986108529120451318680707644217256280630420749350046537075662032756725978679714442882357062793333849909504516493707542722145592912735849238242629249792311805912519914342487011798376044561816588864598564577705905960657481224496193142972260773647573552924730996752327022760571685766281868287013560556495246640259369838179287580714159524605582502466711301835565281492219673686191613527092867111404441006696159803730278882652747865418133208893178954550534741391218120299863701724612279524083664000188563036801354749815508637620934085319545569822331041344847979443076013538994917244453828357794023274851470418321793484344038451494708902933554214195670798349685224282931107179316061204397102526802274364181666531857840999035158875452073277198968414099312213295947581119822120689379781401861963564226252700950583811570872951339557771256317809856510995482294922738620664684728791688858103003463543383260013580559386791115245427032007434792560998596811092650197938165363072817544324692733488755567304785441738781926736458253446248986625644561942289618711266859879098397232697554841094651290933267012)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3451281296293102847443098738403848511459832727569574766125582348427830,14318407026049481629844376046253218470037201464,34156647478486546852604745595626041,231612120087254444890782762227928089801521930265125893945218275336485220623094,1043085770678368139421320016400878666235822153910144664719059656491873623726734609351185507093,30830530401702795198710924717499159,25962682755250377431154673724072728,3050435389646270299072333751071,3451281297096620918412290781458497551198868669813137137357819331453728,23909610736205724885796,1393966071032097939106703494096485037056805,231612120087265963422684010670223174585799831718660773096277710395528660886310,1897366487754289646949530063955362893178942887566634577428952869945415180024259368,35130371519858318572388527624921936,1897361958441785164376354963303235860953293916634360316716747011073614704733561735,1897361958441785164376354963303235861354827122893347661452687776881171797055087583,1897361962527672924861314939333597036543065932845218893329997934766490292413506530,28051784376640252768913873296567377060402120259819240643206925518327751669,562771673480317775007414863257570449767028583573234686,138253992012268943011916761354578928639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 687637935881277403111132316375264743483197631711252904294872394937763864820764554058772896247121023249141032675200634134613316689489566650755972040544258005388609534437814875086925883580367723299143528629959944534019845146782850717117922281436782178957181593903936416702210191626197754205076399796976880824459133242244038975356486340053610186772405260275404107763175616815660616080839276778258187558324836670225530459688387415046598694829571044802802321751560321700896968128992356637968834891070584519818801587025581576324996031464159451709662535614555455632690763841093603191142766399958623505177253830259586530850656128009039616049176875107338053447211840332396798933030763634777191972476947490479209655915479210337938909711083519704181249148501376468849894981806310120505015842756922446837246800670095497792021621693383971540254226363954769155315976485627580295782927224765567339807788383612560568634019023569876354763379316103143387381452979463594706159578878290556476366801550185392498765612685234807288912496274639882421932705692801855071631531831495135519355105433871764654397187801183131081528857687335200976235829837008897221770695961386061050808720836400718640165555475138534830594126923369515374752392621913255561878016949930389651020765542931374980683688117813162752976523509723961957463722439485999033335820102284463986791950335091193222103525040101285055975712899238668463012395520361646653429160727041802323597177686134307943322901793435217101554475719172017564985004614513210497707018573975093414771391807701203749225513015804999838933867104453796057529037009759372279461630405902174976532302225907167008262972982683268625458741096407225061402043560638137292007551409839560262133793675336176697259100616109350274651851583337615425369748360695368555161157785072653670158553655918376953117474554165884598445400537399462553818070342076283474348858209964727791503729701656116234791641670240601072119369489034170013606765920334582685948327388205250310282825265141561695337670806175125232278858024724875872042126619760796492370765678707952098712417011586792323927600363171482029637456182250355962433797251811912993016394414085319253336058268153670353757936709683564185477371115207664134651614544585158875658338242825498870682240812968848778494140980626516291155403204328682654374216798436625852317162687558062630696739070704831686476372412356038280546127948522826154862212618607744157351184696171291644844862546016339092301098708203602277348608506900035748519492404651499803582290474888381572609818927381767324477932122182291603757393953547786530209285456148928577481087134073195598296084016724355084393865591802796454595871630564299916859725043823466799707466181607307512174765151050475845512502644404904152102517297499785881509723191020933149930919193821803846817943245006977450767963968785341651229097165556729721191473613095425663859413)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3109852876785516261938224768073,3050430545531222493149334381643,231611567853200059779199552512291818969952162700595013387515773535008332948557,28272896466445241872372582878364590881969696939972262350764241342151238734,231612120087214952781407053282916370541140553853006308284443069419764854006865,28272896379233098526253864499628950349571368705136740326532341136429655122,28272896456572214528445345894505551159585889823101145052640065442045469779,231612120087274190945470616700433949431712618471185686775605878294845403931732,28272896379233098526253863403012007946400074883210612211744831092131079253,231612120087264317918126689464181019616617274368155790360412076815665312277590,231611567691359741415572354182692169838475767186093342156780352828466759967831,2912634240064169548021730700456499610359254392224707817446001448237977509333967964,3031205339443181332135467389105396028001002856522323755022406014262080554085262430,2942277014908922494050164872618723714769691508299111801840102589744003270521791583,28272896446699187184518109641441904370461249379278438479234101551461016675,15543189203358634741898542237271568222772511784813016093504870437103288374352208176228,1897361963300614592516911894198189480318910129981894596843001029394918359950140517,1897361961533767527738527540074007584004229881406445696611097529937854217224954982,231612340943147422648256342074198636863006429881519936477970688261857337123944,15543189203363162651469546385305098399578776271743810168321945113652920779693706159210,15543189207887063795890425860886951856586583034662990844866451663834057848902579627115,35418919665189675902061,1043085767703293235309366886793558803682295736791324776332617676116605259072867920051364308078,25962128096456822802554303413789810,2186386256367722370325093482482009052303545048401810199790523481340346360232289395,25962752094399687247816815367070836,170161792805357538259412144143890621561,127329805627843412513350450048041846152630569001604834851665794831610411880579017692292218,1043085767703293235309366886793558803682361595344239865154043279035519223935888635522365662331,1043085767703293235309366886793558803682361595344239865154043279035525270483718363292894209148,57121253253734368121437970001188155307624955802337155038743853057048345682971792925710104863054346968026963616893,2905223546352981311514622157415943584256645137799015402076448987079250490617209982,2942277014908922494050164872618723714769691532892020382569075413961782692101989503,2882991465219416601993296528294275505948817300743212413780873130949731169726342272,2934866321197734257543056329578167688667082256532199936208121558251842325158274177,2912634240064169548021730700456499610359254419476396947912545702122323004267406468,70000300925135898080496300331932333832322303647950090993275180240853222590869916846883924704334783622,290413121686842836854237744328181851925218059663265699566813175782227814884488,25317301363774973740583614328257283988044817453442402191879275744357578930722859623562,127329805627843412513350450048041846152632030681669905414311923710390530319661198838211723,127329805627843412513350450048041846152637511848098573090076463519606697292645680697484429,1307904426612367910796855482408868821241195346245156191238803525627300286205363016193717085327,127329805627843412513350450048041846152632031216964027387510487388563338945651640347108496,842214023359779519067678793794066980907571033683666958675155948118649046296555802606230182154449949009042,2905223546352981311514622157415943584256645150428222963812311706580228343080133779,15543189163555104066571099859380108172929696106160583201548533329776418319442155381909,231611567192600728073285517981352033807779790552863224716930149442924135097495,231611567192600728073285517981352033807777794439239671734133706250241570546841,1254941491227671272553875894510224989053857169471878742066172459013039242308472229987907052699,127329805627843412513350450048041846152637511981886697434881231928738904497624836678493341,1043085767703293235309366886793558803682379561950581229453361417204326532913303860448429319326,231611567192600728073285517981352033807779790552863224716930149442924403729568,1043085767703293235309366886793558803682424464396804842236345606588857376271099509179922556066,1043085767703293235309366886793558803682427458283087369553222628437508220049025973418250445988,1532004245303536914714759081987381457309563345460925727984445802742370207480227544959730623654,28272896385815518563633486081708011939426000297758748990983118438750201000,2505880816689469727835197809834,170161711735158381787897022507543700653,287758586387105632583099566,1043085767703293235309366886793558803682349624915659240120345461532290603832926618358255461551,1043085767703293235309366886793558803682361597537250682616711438562187821452306485438881604784,3109834742898240070094595466523,25962603507745049944881226211927344,231611567462206777164829295550700880692868129382903465234004424426920864621873,1043085767703293235309366886793558803682379561219830399901532997142576775899709305682415035699,2387025271191850134064002114869,3050356800613450082207563687223,127330170293302979777861934671893157091947785380333602952598328533668074412977084108350782,1377629194755591236724185251129220162790724,2535607091896834189970325153102,20771703155600364181283541454300503,2179031993513732310275813942616,15543189163555104066571099859380108172928714606590471944695920969575236845931184923994,4576211408288327005,15543189159936380381568783800944076088577548565914289353311188511196189149065624135006,304683252407503301671527779,299847549129044784972572004,278084522940432892753093989,291385216235873573263615340,276876482906941517497279853,309522350535453520957973870,3723878399419406489252932527471,170161792894517030957143591850128483696,696978715159895061379248536524209276233073,26043228021892487421968038851880307,10304583255039596334212659381970305,2918653654321997189,25962603507745050016952017342145927,127329805627843412513350450048041846152640070591197186675973761204323077878505478967764361,309518217960325056939206026,1897368297006344559592499176906395065607133003587586378135864337541428803812697484,3801447146244121998,164843014325508965640800897648511591826,3783299521305122719464814519700,4143782301849331095,305892030851352330064143768,1383075031955436382873283209752802017387929,4449996285621544347,20771703234185117501003680843965852,2446454851130328475446390433185,37340551996455952819622,4215848693054023079,3169280050826692269940902634921,231611567853200057569659741656180190099754285731496434919486657083668184409515,278086146560292512091055532,37340479921269728847278,282921259560952854538069423,309522645683363088961086896,8544987157869407080654647511760407593304811179383744641023539177366171485974882363969494684804546,2535592584787124941598073857476,127330109584907330311735418709666590897578547170024747703125974329469217444483701630838234,12549966921803050027306061890632912232094571496301424921617695429062141673770966821358564100711899,10714353062808517925247840111893453383607872297401176848868769792079226648979577298848178777335268,5709649600691138955972434200112839009040868839,3451289535869199797753916523781188496202318617488346924011058944026107,88066134358283456983776186724160008757469640402430,170160737931885216001222810663543121407]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1835938465679897045742207999487979954100081732869829292276756879678947905384421049496566536757251994511843965689562677083282138678295669100476578954963177843111525987731511269445200912831352411231656833683084682108774080910422401541764187003076454738593376487012737111066558057998626185396982753375629302398033565835722805283091810773842833955188133298973984790925368767820975346445423996528849516024132349128774492968972513669869609202463819442775073672629878400534350954233519639635160050193461067455058010370641367183019945939695795932794267139644744623266246461789552706628706307777529978088774768466845354932238545667063980243372762995215633935492954660437534930472189281552461527864572853868702061001987221046734189762809340470993417808603933179878386626668338081794824358041518135947773171938776701521129771963823049646520425145762754380304131079960821256145299998334495763164274048306107234840351606394731501354328535335829981355687767049504800894902798834299259913431629342665163574482193975566066750637688918288394901954607969502951350322810139569640511567855162791979051133790618572760249377589014086325497795802589151524444553638665722516074428846258663607940186792630776773181236020283450357263487155840379366950558008496157791080817343488526122855118435402353235249032425887878899354351116335335714590749000612631342690847855022619789334416774034603684260811225105110688584927877229487089944671609296019397588080924390274414703617022322695256549031778232859675564007028845955197322059022117454329099767255860135997429072757882669209006290593117090012219849564709102539981054302891057384942820798720645877051721259313621986691382973153658015612528570851874979930510985175422829170444574283365295998080157813022733234938667361020508985940600229939424193167621661377765525050030221801194683266279904344892674493603532885962023623144712048938406779031229152177174571188682115408060569369362287979492528373034989860952033761440315413244088231143569899332172026990154249721868431625514735559541421306250157921541262866753199028870689483883670661608260374064243371440684231101322118785631470875151470624277691507731022652287756421269025534023194114996853435997051572175530585799453131019518696155842755857632836815426864834842041683908931600927526435514501492769643190748262792889703274106104222297163325719776152301555275791424899170408715058252575642820147968179866154760931245619656111333017160376035033481895570822138519827935744589897590240048381246611435728736891743200521528476486670792633344574967885673190711936645819240975038906931307073871723616081430409704358253412110727173817465761731381773390321943276956808910946421811758525736332010534829312607079707281265452054169770792783658736055781167026267171926157965506826303884649162478909985723035115195456949902683588890153458254225591948127020685108754690766443900618664370829840569244747925978098967157545689659980113061242429576816817220127529658921378769684550224968082306296099810560172192596184719143230983083442667361822347719956788403275474694203796352381219261364169008957882199510051194212600490607265164097640095437927185793858745863852738909896855356876666217066888025346816521029210839447731216482223753947829474741453762282875554231549984940495057689906773202074850550673378214215388379436630242788854308937908750997704365128826667897446953662093851049300265379799318077418792419907649950250463140879910470142165391708662715242930524)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612120087193560418643806635176134421263660664345826329645090023570875885133,6899547186747479862583362370441076341351731516431044640759574481242089578560704360137059456649622133307221589,3109815400085126236027799709278,231611567192600728073285517981352033807779790552863224716930149451722912671328,1897361958441785164376354963303235860953332044209055536881091784362563895806633569,1993708219876828221140271363427552373635703793918184301228866061551178912511436388,12549966921803050027306061890632912232094571496302887181567489327119135537099770300983410403812968,442485446296811936375318121,33060583054991455397483,35569592490193611892335,34536358631675202610802,2535609510633466722034417903220,20771713134084115336170313695602294,33946062812535436322426,33945918688535161316988,851187219725428354996294591606086390721625105738701944208808301755319571686040649465957092361832443225731,3050424504739119251528302044849,1043085767703293235309366886793558803682442408346034609701984909065852252279823833923842549456,3297028590788552451,8544958609025378183654333536612833719766396653491643331661008260739298721011637771688882564212501,231611567839646030504938252676039091911142957840436186019635070530289627277109,3723878398533314187198811383607,2505894113692731734072867923910,1897366487754936726808360938506353657712919604040463645563312432030247742740604877,23909808916584127244250,1897366487754936738326892839754795952797703881941917180442463491465306786180868080,1875126264106525724502557616936471434957679713139609802084945276311755939921242111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 24270628882048281777699459615103744590733254576670176385956610291121588185685788807765329010813983866271028885832428539956979480488330772040600133116756264233829172634350933396592239475115244951437525179631983849062737153555580526915194362540354185449976228943312742926340805142907129320600493162677613114103494092098882020913896619875481704777345788752970840816867451430106816776304153095748481538084396211147947507689878785124275426570250288682795049861676969593132442186722206012427966762824535463826122485495048250434137357054666053476066603917021913887947289221041770313345577601044722351501084905673885124928164302640658536361965839688153419081756740945233882541658241028779085156443505729995054800219910059248759373279184175169283597571069935365928428349620736584667220212917106996542848033382683711055833269176644065803240668093393326190040588469705689197636000163207840576385078773251025248310786676265475110288542875173074014108549317406572614833154278732323473705677103137377100122224308826591238861618125019115470683858084260239845701972726411426087656009937999443802358555432318227152096924182800048482021460801225393563271500100236564613695903994732270574406225637799915237259919413448793175474974249658176699520116014369570178578032145873913232699846443645114183660202852933318729857321752348600801607583189260530805197949111785923246660361442556207583595079175876629704645054816922961417386653212674698441096488576623521624924551600320698278813288461566797820292131987866205528831010369046894178070849447739243884803746444210114452389724711492416126192194661946270978162446257842805717451472708186090021111092313163899391854196388740712615109791200443518298684681972105076143232688217624244812792000864114429459409174220041803719041503928646058956631933524939340845921473712769364422263613452667730250034136798473618965090902274894269590323874535467016138552242948348277706597828333735569471278751022950171696070578312745176271230167004255952520397018923535913287674155331115315094017816433770162101233356753006771618786671663540155458868851086960665712277910109386199656056909731074986587133580812784877335460849881761235910308062831992178191375738190297504822705578886062708900874289051167878809977635251388941715949241625434102021069714779013550281502824502673128268828204762533656600110983796092523078568509368833719323589796097559101194363234881057043395513468380918771782131115583452717479301354669948069036480545428827486733460834940397907880722612815923014342564213522793054000499648534999727738971341371884384703208335871634649289229581494026338139904270328675048289975779917335908921681363137023616254716677115833171940173189658129166140201245183831907997376315420478902106881626401158951720191039340270880377730752157376400162811765541105638155195830418063363046735645185941302257235426471532692075373968826571996718987642827768543922602835927391003099692)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28272896464800540833122345297368053211809443095712848148721092211424340166,19797909859713536228197193616959688,3090490889132687224192335733429844236821877130547168741396550958281395817377933517,18743095767405553096919518754416846,207399332772044584882860968577083670430063144578600180023766348371675073124496395970848998,1897361958441785164376354963303235860953326599691184801865676370296780793991637235,127329805627843412513350450048041846152639705126454169498625647701252017737081543585474815,1897361958441785164376354963303235860953332044212949818949742011052988612312279296,3763492480381408793662777600258,231611567192600728073285517981352033856790420518317111910096189770261854955780,36602790201126675032325,15543189197029015802919278561571097784510462367092534891228733960653811587673398159627,742391689020279798126579545816429320404453891065424141,3050435387432661010227188246798,1897361958441785164376354963303235860953332044209055536881091784344549497297152274,15543189210600941480579608569011819950853418718978268991335287283357629638890679675155,1715337483173640662478919193944225491804195500890859990549010819803368664833543456108542142741,1715391691406409329222914130609273495275766450611296901450211830376850019218717822246475245846,1897361962086190346188172438002295922549971454445434126619641084476467506528102679,15543189205172745262233973638020972044997760051725186049244525135827065777191616751896,15543189205173187297519528239911045405377126825589711003864477111053465951985262897433,15543189205173186974000168234103367869372945781354142920218744040566596178741939906842,1897361963411595222846269428341067978021910654745553294942942906616800476069341467,231611567192600728073285523970220858873114809641295165060836720080985714043164,231612340943153997234397172200537232358161982206128303465013372927786754222365,1897361962969910477482812635540631021806648309672998203231759285040479467253770526,231612120087193560418643806635176134421257676623346003355409890328940209219871,1897361962969883471462017879907067174452424178436510426570732506727762189882468641,1897361962086190324795809674755648182313851572899947480890480731333753201323125026,231611567192600728073285523970220858873116141384775213538285753049398039783715,127330231001705862163138754366437492061175097967062426810617765484249795438369265639467300,15543241089075312118458937117432253852903670411858162498858727928276186687113515739429,15543241089074870352817278613614321971524770933748826605773262433263079811949146384678,37486108081297681328423,36602447773617727252776,231612341010568673443289662541584164798354075044766009144155506349315917326633,127329805953917554529317858674666341880280421238588264354725330023849231551968131899435306,231611567718387154974899329192789479399818873450957865431467992837059515492651,127329805872425254661412048216392639489860376605493067353589081883613866791756266940115244,127330109584890145073813774939431112823421448525635459045675680600270559480086036579592493,231612340970128753442563702849583642167824629034310292510344647627660501952814,1897368297558578633731901054496250229983496847020365392272220485395202032305940783,8544958631407412911081583259501988412723773344130454091936059116915526939133455398545109675911472,1897368297558578633731901054496250229983496847020365392272220485395202032305940785,127329805902061697567996594709985667509666193760105044947752633948269903913227387048798514,1897361963411446943139600099822197309438932046776848290648618933468154406212970803,1897361963411595265630191436763394266272629910868339985496146962029021417131977014,127330231001705861058576259439942204353770156255061768498555107426866157124001590687017272,2535607095586435232696021526842,15543189200649285573469668648654493575979318209349583270709743400101556776691106294075,1043085770860485937377967446491035609436936024595242095874251528528745201704397207785696110909,10385792173606578073745673296324928,15543189204263702177796154196993998516607270067307396370948642944551073089481268504898,15543226269498576793918934226134495092166030916490489157374723040253210360830057490755,20771713103859493331578179474139461,127329805627843412513350450048041846152639705126563091093303907054303878939332204003109192,26043683637025878683025845081221449,20528066691042578149846847555348813,3793066179109021519387406778209466877586562469893609391535523418465381827869013503581449983160214378932699495269585267023,1897361958441785164376354963303235860953332041554494213624456519977628791093569890,231611567192600728073285517981352033807777796386826369913777346589869527247204,28272896385815518563633486081708011939426000456215074019511793625838102889,15543226267687227147430986792981609978204917752491285744960996768056935558577092798830,25962128096456822802563099506813296,1897367392932881406314652168892337097653836479096104227002528612291560471545227690,696965421338087839006106409514704732924331,549939509884731430982042440486895825725868,1897367392379986813482306810603683273553272011839025642450108018410658924883585456,1043085769706700175001577530135948151106259481917851878837850631372371315572908739034933602738,1897367392379986813482306810603683273553222999878615139263056422127623500683258311,267797258401858950114275646082024668666128890242623955580400888558347321747919,1897367392379986813482306810603683273553222999878614782729071110244502395990026712,15543233678376851976047057392465373376948002815005612300146264723286101557991248472543,31402741072809305721958532818909722648168704589373890720907126357537893872689371500006209304622798428564529604141622009637345,31403326123656228586297593981108338181103322094850589186853558104366858585440252990257045310665962150478754245309159342844388,127330170293263171387777494159076338727908397900587738772193882412283045534249437314918903,4697640686775366818385219144445355651098032647461221547694893337976308915004547894247485403142062932468148735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5796400897903793412559260112758721732438258379962087871629012282080195198553162296622050405154280774259405885696227009700316731167520774376932362556096636837194717064428611105852485674903173958755315625704650150450389772924960300654397614970770220211595919503354176967534539546413017382851566480412399490407818096879276676486792061302330929036714628580107214300780195158002158992061186902196775543516036562598028555176543623218905351267127529862357076117345404066664000139063639701313725976814236599700617331218710090139965387347901902865774636914120190602288864516636568229579032440918261653743177692416420974331540119138028191917974173177370179457524707942565922388786685686405894564691681742208602209032001471027248018287097602306947062315304251366597421103696400052025790032329217385000923696263960238393767886641441793652284331109266186888904018442407220912217195995881353668138243392682147991339899107073028453672491341412828710993858903775364940402286414366481240493278623818855843010345382408125595626552566922222560510128951380145113619302294959511672099725572782268174303483315346287811864978278347238355619602923543450985071448610170332114271963916556243421138732776360012548946350577801264085307452601160112615364332902697206227158104635067709965115376958491810841261236829533403108165261410063585171711269290771675162818432018891529851648014115959707458551929532984112400979022817337516003709223409180116332567213781266294769943929974626641701387125744636451735815169395545504263883079956115272698751284525825699470899601708607167622872548740071180353234798629723447955611837171081472853281452739819097880580312994201237487696004457646752803053858030369381202852725122670962837420775251620603695357581689372464332705875402902831978304224431431026366656635010017725859427494224507333336223302597225699827603743138224688281532994813598260189511093128189217519225203707074791426769569813105106498094745371285767386926581287861234526725450050113374884971070463995876805908423315724927833572986443705149150677376353891315800643844879904505707363541675170736495560783518461511836329578391174644806073234496371959062237556975494190610397356106341288622228970574746019769873463196478225012095957131022807948249540390976149206324070794115909307491958317866398087730075647090123072047964533573598816100560619291006521913711243043602306092815004735006076190440832087627523966588131654049390875220729875188435911256944843385982859381555212062081355094613824080322481345030138694326664175347597937753821575024394730978364895103581086000648153576848670488236801206568885884389865285331847738147996291300580570350606450619244519978266506517926983514634065368196992257032307049774731485000777648884514841447069604294014777334004498351430158480381021092094086327402909664453028928372485927062727622522582787499202014312974939688464589622964498406139031529452677914099028259670779476484681855110033231435811142517375167581141887486645665075880450985107299973981429222005373851263775560552366285752791394348908059037880996042412578485894780493717197109351977452728184175175753613975749656829)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1043088755042723182619227748716876611426950336752597499097391831556859905689132097655593216670,372367600248352166950611615,438394519944272678933171153918058053577216089456374211857955566445927138962068691012912819277471418194778998803180201,28272977357804578743611377635653067731160268185657287095469765217745873587,3723878399419406489252932528820,1043085770010397817598506335434430291106276331051327894071760293337137139006899432160897247931,1043089252365892890731843846567914300131093669471734793025200851006496182362570236294419425983,2278086549505894424676361808576,15543241089074207690763743957897745421297033846298003804386392657340734724956614535884,3451281297096620918412290781458497551199185589717191888323324077386712,127329805902042698551000203124906491523598547704339658020426266940490259137048048561007615]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13929408620486495897709637143671584161567885597672049631227635822655832859136114926826174924956482355576999625099353025213234840371954044501046935178526623430180586465988451908932950441737850788068682665952420940312002554182787587334664946503716004631973047529521253921136012781988748215983772244963622167953453657628536408553431057132819313526243827356844938809993447683551636497768255309991988847423350012789199350432120274204845341310419226053391977745673025906192898735399610271248530658573295569729954293025256970510506137439531139611281231179289896151075237353689410002899383472696542390075172828278102010808875950539505533475427377424737939455727658354043662106802636709588977704308234056712055359377440854643168343593474739071795047766696853198717757362448057374685042796408186391195371261147505725757431320201729473516638120012870891546290263172306102712481556464584782333786037597910900058136161118416507295299123200171817168434000391743430961133078681639878038566065743477524755820892483494121071816896522565044302231520697005409534454064173533171391853835726337226529761737980376513768559287217037104596344683836013905484808643263626260482061731502857541657725248552227372890438902900266297882939293042792423898167758807603174360018386034870207765530311568716092061578308423900452173325719503512465039227407665890257761137457803214945829528676987459074101274221060904636941512011481958768444259999448181573217641549080562336769084524570259506438146667195632587596177941554386214180958238921307131420783603735484740455895297774718916295565598105970385025883144208841061423757402754774843636310246009183066220977286470374291123908245164669771205064281309521592539161553888289519676621274976260820219908688640537306848771857349987975306466843004420966929582223126109078206382547234055150169283884180930346389826854754702123724115697941980374879746155667555595668756219233671644066715558817399697660936779593583983234583452628738426186282237594155602619906485623923217677522380990895803335840141481354970340857661765962433810057966232832903822762892377138478449767354074917355933807651149972360442735499620934986656169844618730089125383856036289710964010599133175257994252805225037268433395379822891232853368134804320557954190201109870094425164761646929824768596963690907874590112448086783948525315941346068011803873903209628493432121562558898755464070224634327761046452627059079650835171621202522673071008500198379645756966613467716630044048129060231068115825268016221347276477090592260938532449537359373883566070582358763341557384200513290316599040996105887316527712583524449958024628564652182139385007708902665375848918942352352030519236745147634766358584730212693057891082775987855065893000909800671265824036749523816685832594530329034195211904740842874957268013580665023226657642931606904603932905626611708445924865126625060929681468212001850771032674307974252)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3451281297096620918412290781458497551199413370684420398293905516244292,3451292826877186562369540401508863676876904833997498192968361387732443,28272896385815518563633486081708011939425999980838844936232161732782435805,127329805627843412513350450048041846152639705126563083782549930237266577968399972215795199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 895364571336951346622178269413368839393049909206270737711372042636934108920599380959469106631780750469660013390859249595628806646220350608245956160411536327488636420933033951597648077125166662953332660498315739024747639841867944224055261797078266753690615256794965552233329459766730954431949524811803000389800759733702847355729730755009867548790285924255166966521818433080785894450227541224144279760483598796500065178723409788395575997552700850373810891619448863262166065177547035031972265547127580857484273362593520098169799101056662847623755651241131154524541694101171753789127430579551316428801819217612207157488201684383433360539612132014956418598005879248541252009842483618777902583598265891514340724342045167315169881550830694756432420435304067980533832281833137113539562642022737942710326478360659873075425362750315686678037088332651842148968871131205721025987710124087094812848631227103299478165725528380828924977568811191439881639913718072734660041482314566944110538146959746454751314170644379742419806268105356635176895273850789994594737790415347203627534388224437962458125660484019422073268751043477978765241142639775577760443037773330778602220562967761281918316060389634914732253752087459230246425473911993936552798415959840041066172843139496782598861169205484490260938967318172439978537395113642224844733173460830381871918042306532939730782544667386789492935497520779519402419196826113134898795505622871986733073139552169646191196025620880778896003766455390817761070943211721493266713149846233629345894598055245583101950696039342416513343937850141141410577323631143884533028263213511541328916145339816773455027016609777932283375412767265055000716787884824395099471881860451907526509807669225621254364765353357373062349273267782643583158242466678233338928507068771960452131683126723852339404342872540010015474526933378164975724042056899866520077183280575419400019233754482074117068879776420862655672064082844835731717116366172692120157434701424586530271835519944172608997206261406056396735361577560686679302823668052011588122024718950341744094778686249317921345753280392305392150983140036849618690187874688941482709335149050412713479725657138292365308936124662646170356904150812607217058406622634561372087802476193657795150312567233776342236861272876514984259781680172389020860280526050693027379437742320101298728629979580637457231454975556718111168946240745570099806490781959987942686966273767899353718192022910516116195206716252885060385612503899962304425465246300656744262008632925341179085504482816655492856688861374296726292597944734874282397539558432578956768168974864031733567824486874653393483468545219393188397694536037937686515638186438217833177978257872322068404454748582855113356149827344963162347647423877563120438082302958896893)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [421298986461989858204625339533508001855330648170548966962624442029]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 174 s15 11776 (Replay.Compact.unpack 174 11776 12111616262596453152377135371116371338237417635803905830851314346753651651051187147473795584254768708332268280273360662459499276251410965027808082879199895972272061216273134216214308727144299692320543562087621653314717944934221677325272512034281724153883773609841242614631816056597883912710112355008673967359065589655654218211061889751607486874529793089626347198092822710208092976683279550204915901812290690114494385712149387449903652889881387974128316287134551358879671619465457141500001718734714275063245067410038326023746889924453149653379054153382450769006808514697236587194651772072386264236352817275350628302518301788497013288521181416299287608285096482641972804109573158522363928370521460134452818073405298369244146672846166243859094754093768401318564564890655259401078485972670741922059937213632530379175958007867841878008397527007689654087275011682183489406038465838995807444832122131412486453077372348001463908903523899324276)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481557373476080679928637315582680907032526061568 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 11949
  rw [show get s16 11949 = 116244402085899461818724117706481557373476080679928637315582680907032526061568 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 87 = true := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 71 = true := by
    have eq : assign z 71 = true ↔ Seen z 6 1 := cell (x:=6) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have bit14 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h14.mpr trivial)
  have bit15 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h15.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461818724117706481557373476080679928637315582680907032526061568 : Nat).testBit i → i=31 ∨ i=41 ∨ i=53 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=143 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481557373476080679928637315582680907032526061568 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481557373476080679928637315582680907032526061568 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481557373476080679928637315582680907032526061568 : Nat).testBit i.val → i.val=31 ∨ i.val=41 ∨ i.val=53 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=143 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
