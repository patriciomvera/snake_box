import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37935634227203) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 44532435656717)) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 86321931657363)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 48930482233367))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407060603027))) (.fork (.fork (leaf 120407194820755) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (leaf 88521223348365))) (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))) (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 122606352326807)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589))))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 87650737709102135901454371)))))) (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 24741763391523) (leaf 55528088969251))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 55528088969221) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156))) (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 56627600613411) (leaf 88859811120685952352403462)))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 22542605918217))) (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 96218878664867)) (.fork (leaf 129204361732267) (.fork (leaf 129204227498147) (leaf 129204361715875))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926672416811) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 33538393350181)) (.fork (leaf 59926672416805) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (leaf 130303739125925))) (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577765) (.fork (leaf 130304007577741) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155307) (leaf 131403519221931))) (.fork (.fork (leaf 131403519221927) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 26941055115281)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 8855301943827363070096))) (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133602945179827)))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 101716973625493) (leaf 134702591025317)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 105015777091751)) (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 135802102669463)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 101717107974297) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 34638710399027) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 35738222026797) (leaf 68723839311931)))))) (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823216705591)) (.fork (leaf 69823216705583) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 35738356260913) (leaf 96716463925156082222497824)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933703852103)) (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 48933166964745))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 1712209)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (.fork (leaf 63227623530515) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 9150593986187843240136)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 138003542139083)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825364451415))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202833862875) (leaf 123710025195679)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332690018337) (.fork (leaf 53332689952801) (leaf 53332555800609)))))) (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025179345) (.fork (leaf 123710025113761) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63229100056611) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 130307766132933) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 61029808365639) (leaf 65428391780423))))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (.fork (leaf 132506789388489) (leaf 9150666052579048063144)) (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68727060930661)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016824881924623630434348) (.fork (leaf 132507057873125) (leaf 139104396091627))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 66528440295513))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 140204713140467))))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))))) (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3424531))))) (.fork (.fork (.fork (leaf 3522835) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3195163) (.fork (leaf 3277083) (leaf 3326235)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3457315)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3359023) (leaf 3359031)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))))) (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3359063) (leaf 3490135)) (.fork (leaf 3178845) (.fork (leaf 3211615) (leaf 3244383)))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (leaf 3391851)) (.fork (leaf 3457387) (leaf 3539307))) (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 12080021511)))) (.fork (.fork (.fork (leaf 12080701492) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))))) (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 647179)) (.fork (leaf 1695755) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203))))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 98965710602256))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 98966247473176) (.fork (leaf 10201194520) (leaf 13892780056)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726)))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126)))))) (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 98967589650476)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216))))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 58] (by decide)),⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 0 [29, 30, 24] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.upC 31 0 [30, 29, 23] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 7] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 5 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 16 3 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,151735020720143,46182978195472,81367350284305,151742536912914,362875617185811,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,332092513292320,340888606314529,464033908625442,340889143185443,464034445496356,464035519238181,85771840229414,367281180872743,376077273894952,499222576205865,376077810765866,499224186818603,27651248172,19596021805,27651706926,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,57720410166,62015377463,62015639608,57718050873,62013018170,178140481753148,195734815412285,230919187501118,230921334984767,195732665831488,230917037920321,459649822396482,477242008440899,512426380529732,442056560644165,477244156055622,512428528144455,459649820430408,512430675628105,477242006474826,512426378563659,24430153804,28725121101,28725579854,398961164933269543421546576,55572861009,58794086482,55033827411,63089119316,63089512533,63086891094,34536232497912903700568,178141555495001,204530908565594,239715280654427,178141553659996,204529834561629,239718501879902,204529832726623,459650896138336,486040249208929,521224621297762,486039175204963,521223547293796,521227842523237,21745864807,25503961193,29798928491,21206896749,56109797487,59867893873,64162861171,32174977212080062009460,208931102888053,208930563919990,490440443531383,477245765030008,490439906529401,472846644777082,543218612277371,490439904563324,208932176760957,204533591281790,208931637792895,490441517404288,552014168559745,486042931925122,490440980271235,490440978436228,552013629591685,34536448719079703908486,244119770468487,244119233466504,261713567125641,244119231500426,525629111111819,512434432610444,525628574109837,543222907768974,525628572143759,244120844341392,239722258862225,244120305373330,525630184984723,521231601340564,521231599505557,525629647851670,525629646016663,516831405510808,552017925083289,31947657370,33021399195,31410196636,31409672349,31408623774,33021464735,31947067552,31946543265,31945494690,33020809379,33019236516,26577834149,26576785574,22281818279,66311590056,67385331881,65774129322,65773605035,65772556460,67385397421,66311000238,66310475951,66309427376,67384742065,67384217778,67383169203,60941766836,60940718261,56645750966,302267762492004626020765879,274910391472312,266113224183993,266113223659706,274909317206203,274909316681916,257312835670205,556418657849534,556418657325247,556418656276672,538822176313537,538822175264962,538817880297667,279308438048964,266113761120453,266113760596166,266113759547591,279307900653768,279307900129481,560817241297099,560817240772812,560817239724237,543220758712526,543216463745231,279309511921872,274910928015569,274910926442706,279308974526675,279308974002388,279308972953813,270508584964310,560818852565207,556420268658904,556420268134617,560818315170010,560818314645723,218839483159155665702949086,4107749085576597728,30507002302834934255472677865918689,379611858025047785011482851,3723878398533908715133967536357,35421856170492501987559,290175846307156131593326825,35421892403824187412716,295012731564574974149791982,2416686261896018120986900336879,25962752021863400147132925538177264,218841106616742743149580532,394127675786517427570020599,295005647204103767823323386,30506011840789485172599468301488379,311907879299243541086212349,23909610725211147211006,2416152832,4026765570,6174249219,10469216516,36780085510,40538181896,44833149194,3490025740,4026896654,7248122128,11543089426,37853958420,41612054806,45907022104,129757137703193,129756063437082,129756062912795,402469848453404,398071264547101,398071264022814,402469311058207,402469310533920,391704363136410020340699425,391706724319651455163306274,31289353326164871090467,33650536567599693697316,394124871286943072905269541,33945864629959086248230,191337842970919,186939257491752,472847183614249,481643276636458,468448598135083,481643813507372,472846644646189,481642737668398,235322603573551,222127925072176,235323140444465,235322064605490,508035851194675,516831944216884,503637265715509,516832481087798,508035312226615,516831405248824,25962752079897299832976133247766842,2337514919485463383937099796797,2476167837747515523381427867967,2525699946428766109927489311040,110874169665,86178107714,37635807919851809476934,379619974628471217820340552,93181881081063554290827707446968378520659747344715,305892768649057683332469069,257527913381994995692802383,2079954478262363281442927645008,276870726549865660946780498,3179184782133857213496648733013,104431063382,111947911512,110876397913,114094936410,461828554846805744978694492,461828554846755158853521758,473913975381508598435877215,2476177510334555939557612818784,494455678061052546466845026,2525699944067294602927847412068,24339961177120203982164849943744870,3723878398829110705291095970151,158197117715687752731464747466059223402,2476152119350389026202514690411,4139826251733796529282320437612,116243075437,2416735832577565334771339530606,291385511383846930658562416,461828554846805749273661810,295010370147117758516138356,278084965896596592349352310,2228553225847193157073919119736,33650536567599694778745,3268312835528038054057002471803,291386101679666085457367421,102286266751,113023684992,102284235137,110874038658,28042366043830084112772,250273620558500082613752198,102284431752,3773395991840173693419877044617,696981374102783336584288512231770890441098,2525669716493522697844599230859,110337495436,3119763651097492908273139454349,696979375635865440794415236090395668844942,478750269027835068952154511,484784271504135513069195665,267197991683150166724317587,3819501137640591765,37783490022612003590553,2535609512110016986025940717980,308304126367774272855937437,27747218134252147839391,2535609513438380717716632736160,3783299521305122794240196153761,2198802769024149202000746844580,470287788290532664729211302,105505984935,32616671994013257273768,67797605706495997883648211980384342444,309522645683378482124132781,299846663739403247293075886,3070244840157428127491185906095,24015571433298488652639064568369584,302266581756288517379789233,105505788338,3723877189608053071708579172788,461828407236833154376339895,3763492480381354750471275680186,10304702164991478401066422056653243,111948763580,2060125676083438264403349377469,309522645611327497235796416,10304702166201142054406405964435908,37783526058004213338567,102286004681,25475914823453546451572389402186186,111950074315,3793203041324257920268678074829,3783299521305122734857978089934,309522645737421677652578767,2416724951802412891149093212624,3525797111177821447951515521489,299846219936483630902153683,295012731672674566863458772,3723878399419406515654096589269,46773449806549502104435078530350984275945695023579,2079960525695456527984223687132,2109671086638305654581802668509,297430878405763610013012448,2535592586705838537843216519649,3169281252668854067275066937826,2436495720376259463441191571939,37634654943360616010214,114094805479,101209903592,2535609513438380711117683921385,309522645683349892941976042,696981374102783336584288512231770889916908,302266581756288516842918383,37192960000856571286002,309522645611314291016176115,37193104116044647141880,33650104160455031427578,2476152119350389026202514788859,36602664210315653419517,24339961175909654795021939850646015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27283829676764659426407200269220936244733302703561113453265935749459968921208165473610159923862283415571498676393658460285336182713145424086184555911372904850871229102336249143388650159718890827707227674655828649784774333433228662197609864698525794275723396819564331523313268249655503089571081872376720989449557332134350982233241695731028253314701248940015175540638643223924050012796064037026830030730741339963943360231556399183802104383803054101908169947194199838554458592910454960148943868435975187876074962812404450977631162150293562527657921897923281417814941463610956067250794403649319966695764934748533727339828455977450774696777534676566682978428792443911681719556375417824435672546736839034615464101537630836215831298674979076437176525398951836254321887436150200119500066695472041580332006593530289757768074703263546785514716129426521122455281638364406502886528462378282338554443182037889768289942238384582996325325219002118731482787634582800554629100836981150713683127119242288837658883320752734394329844213421748590896584169087375027602722557496751601927382383867139670164238187362542487392350556364749412403388210805497323607969938587997888443155362333326109388362113770544476988693108124662812678161467716282829479100382048521513420169991903063332005994900346859645640540128772934617503052887489996517461845555820886217421974609895911175216869498169519593995112140760103449465326679923564716293618584803499373802406745596871633118499494094307609238241760911989010897998621155782594486241196781657328002696313836707261506926432547645601214376587133779639417281373214389043742282582972429891479552559701585905222979126388443045881005799604416382385255702585848593875020993429290229737623564360798001807589508897045488079413585168407770347012598157589397837902546559633501626336682606286460809297511172250095057416782746348577698139190390891738469097680569458664229422326935540904928265380606819427741371038451946046233734992938918581349544852447664050313261076094107487873466585741106439097470009471556144495206485711292205181823716242668820564930627542686487391551440038265091455707837466248530618201200681954586928675944068691267660196559431947154420651369118353432595538935024576866436597567581383711339900828330763925571564378530327846151656198054996404148460673461996246534847899461156343897332853697625373663855174201065172794981321434486904658875483952066120241025177543430370751242423120981818393602274448238869377862196132568616322972992115520925685930321047632275319808101451837359390322171269617830721369453348929482892605940132750699793479991225152840079386023762177045567729235985280973389849533649681685672751584038227293012590270278882098998799870091293118999693920191004527083416832846609556570982819476665682063874092844726053146766081255323268881332962125546150574608135485971106320798193826918612703653579627597486765823576735403014121469260915697786642276100020516125464873902248154478548201010665940728215744823071814580646067898835943849060458974567865334568264976062235026021389941660012639613640290847066922959929687615579101123540977512697279628497785071702934772211754559491350196920834813912161850254811462898301632444898793211921084760534690280063791558102622177915362011576468184516089119507362180135958043981552922565179724979626920116257369908892582339385116770808448685043865365941675468534017994399828810099474762205691394940581268488042811578464799598604833031029137688930776899796934122359279234864341052926529606872666547825555310039249966176081579892033473914591589467127127874156381496504665305634266097289142136597776508860533037678327220485041565498984673972723000176444935248703528774287099053283555574985537295480218953961710214270764646058284790790303808962483086972231154268102378154596280096497533456262381605375636384660902913798267764314977066510275099811566976837850938693658549064577828174287660089507778795816189688215576087989843398271173370784509183501991233827332352554995905013157193414369964998387737146743656537419701034673047055180294651217495143304261234518041578743618285514809400126262338703626641408086134860396165383407798622115450887337874295427992909141806920072633085422261326656883146920869942228246448929639887025092738569242917371065919267957126117238635270976519807429747155706907224957092037764837754562474171463192452233987603653952333376464016465540445048739015414949186754805067899025607273005641273927711976325122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [101212262912,86177976834,70456386216624323759461067773664432646,111946928648,115170382345,461828554846790351815905806,37635916008439206875667,3783298311641415349487571767828,287752387290192786956325397,30830520495764186554687255288386071,116242420248,479948568225676996370371098,101210690079,479958604479581744309408289,400169500385016218778800674,70457359891139638563532955323616924197,110873776678,3763624253738522702411986768430,3733781910583005487027845075503,25475914766627096899847914417197616,696982703574227489305465605738508566008369,308312981777792938081489458,30506011848043778176258150432543283,2535607095586705433272448356916,3733752895034952956850416652853,22716853402797709424417319644860983,114097164857,37635771961429442105915,2047375332365407694500056957029573159162428,253228318989209752806616308309103350338,696978715322273227601225813210044405649989,691534197451419366315262964140858274222663,1257898213499594034883698889290,195868859424670205243167307,3723877189608053071699988222540,3723878398533908723922275439185,2535607091896960308367111754322,3723878398533908688737902826068,116242879061,2050258428414242615468870799972,30830530399284500837764638585557605,28558900509164714169729300489081446,1862074615562820714623477650023,3763492480676610742045980365416,2436495720376259463445486867049,37635645825446913348203,2535607095586705459660727423596,102821302900,696979375635865440794415236090395400508022,2080014525801965732134944946546010033033852,31289353326164871647869,2337511298759113074572677255811,2069166696128345225447508863902661367042693,2292419178002394448254877134422637060821641,213351479155282403686396023352931914379,295009779797226819544519308,3763492480381300654491941311118,3763492480381300689674971222671,30506011840789780536712618435154576,111947453073,113021063826,86177518227,3763492480381408776077034001047,3109852885197285618142229107383,67798417171261757632956485501488140987,257528946742000473762337469,257527470516024240295744305,6277856101158035712999525811642758101081390416472105227062,36602069506435548484407,305885979580639835958940472,305885979562621034839184185,114094019393,113020539714,86176994115,15543189177124489483625880500641151160301060769233953754409722966195686751435553182549,340167535031082778940755325100840132030974169509426070032713509012698370610009,25962752060549764298607203038303067,295005647186089369313842012,20528274693986792055417305246896989,16795568477045921105488142976979855,6277865080624095474067055255082370309924263182521649271765,3451281300109629742415508395871862692568233365515939211281712068629462,109799773143,461828554846790343225611224,30506011840789780320504639868670937,2416716485041508486718147040218,29856974723799011120428926998320092,421298987663523231098755586149848595538735059225188904200431408097,696967412583903376551116235834102146798563,24015571418791378817272311907095525,6277844113555160436263428270642535690117916322013677294568,3451281300109629742415508262056495153671340516314497318870205271577578,24015403004543193405155310282773483,3723878399419406482655862363116,3451281300109629742415508262056495153671697047881514786847892918178809,2416709232076922644694009910267,6204272363011781964249024026053343238172629135151709099007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 40606131708936221806399292754922840465859011176992172482094163756593656369783671622387254278898454541958178253414601365657753530794622648785489058926231110502341597967556676111645172937023369521456821639965085359806824195046226453806279428373754457759702953244015356338918687385175001653615834966162020604189160041664067571355582540648261400330623047763710905260792301265308523136084267221220293895431790028478057448603243395519486919399594376165837233762858147613401078370235448573927757527048382356727223664802610864852820983884139340963397022199866397657071022220908495353431663602274231855853164988364994309881708577781853246889242962088890674918683270959027866631934042401247396779482166209787193620367567773637695377655480658344074841938195909436060875984395709659176155430807978379374453031138785417837420668475365501968883850635179811494622825907534944945942569777361133444797096651563424429291102860873463543604094051775308838029665621955144755037664840261280509393361568003098502021709416799340237027608713905229460856970890210842097258625848834307657613958715557618084650592413307273233929983328177678156733687879804971227169747676342191312134612895400987661273429541584400880556723498126342434384290742337183798751589357942947435096831174122184026385817524539224179976995860521159973806256100177089038699415346338440058785476783963736401800638258825880289472474958691972182433992224927102287790526063210565842723239202577953521315166668569743273935451295347684629577229756046976640241148675633371500209362792607782413238092844218437161406995576316753207957353843750955701047735864799718948356788159273812995390531438257081216985889855045350996455994163793302715750696537842726609522978825633668197623182011740894927561233845626462886102439026865248598096630453240021688106423047495197739070583974078210744140162764110932516538639493546294261725937632515584734829771814792726180574896979880944893952362460393551229025418199784147816652446540215799386965020438693043441340922229358620091999315313247867173075869396853012467897617617225904930791870965861976942168535882895478423985324652791288367145330312022071068230043795694849262153822771147305377090537469038284930024738720528964463553477239420936288250244949454542199290614774486242778891765251790652703342049891462670887496670899011576868705637004242498509708605827986197741631964116436880453303254347805482822019106915396846925871119875902405868632331090919919554196542327420298725575518571377255802939789770428831813294468848299085683161308477559744654935906808680184332095167125764912302400730558626313219311540911429103997295670465839353929460873705594727569476418777945634865422779418955354808229823152145321874751287849546536227223811386297288067599004479293335380476490967099807667461392838724110367378437698090033980512792188929592503807984139094214723846013380576069450338021110334891325652971249433328372229224433000994339361195457789969408620426518267620034156801224518358678558964233571537849821808317609008794375178567352519683896702227564259415776785910095156361235160274793952637456337948329324722171001004117844840659665352620563638057898204186417577690919642097761331128838229561793430637944016720069421244188984430)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109852876785534289526578058282,251480184924657299323393067,3723878398533908730519345534027,3733781910583041515824864040059,295005647150053944082470155,116241765645,30506011840787714231125196656088334,3451281300109727837099920154572030052174901713399834131728106450261264,3080149569840360739476367480081,305895129976429694563030291,1043085770981939804752815192353327322204291614835451896294141441411686065778944083367757288726,305893801864919384413312280,15543226267687779206239143981944830902166995023277901525419449561336817785668866348315,34831632655246777521437,25475944477188039748974511996179742,111949288735,156867484428278604078075700368811660579,3624823851101936661010415195435,696981374102783355927101626065837685216557,83086648750900355681845256572353123631,287123632921345234632269049637967238450,489630011036498777707058489,3466348180898822679941262185786,3723878399124258614864468776253,32470161148251430589759,2228553225847625515833628431681,1377629194593440915545604265296652741776706,2047375332365407684828060050160025454384452,84415795448678549124518348053125010757,454574999821002989960435015,379620269776376397172643145,36602447773617727247691,37192743583977506772301,37192743713720954688848,26043881735241000870702729293337943,10304662526724177974439851060401496,84415795418924466409405199440967669081,304674690433802035743036762,696981374102783361978372380764608531010908,29938104371886057809117016161916259,696978714916565614411619260651752140182886,299849025120563342383289704,3763492480381354750475570648426,2069166696128345225446328200138586936743276,3733767409819642805337719969135,5709649632596505552877699659038353708949837176,696981374021574484519590694426090201552251,2436495720376259463439580763516,19959772940113096557003625862894974,23909826915584906827136,33649779844097590302084,85080409535713575534448343484636206469,35420667275173707650439,36601258895891119216009,20284846164662158320711406885868940,23909718829193849738638,305885979580635431469421969,383168100815253521239532163320635263188547134939370898,34684040540910610683284,33059484033738884519318,4540129834176255389,23909772878986988361118,32321614270791040505248,25962752021863695295038104890938785,3763492480381300700669818607010,295009779797257605867541923,25962752079892577412450068075025828,37191554706249824998822,3763492480676610709047746139559,32026394321216353146281,37486702611429177890219,470287197922664710911759789,459410703171527897864082863,3723878398533872701722326570418,25962752021863695295038104085501363,22717170333583424789525594193958324,680637185043761743939122031412482794526133,30506011840789780536690616122512825,1125473186451626877995780006771354576774523099680019908,24015412928616427339378711030011333,304684728561435151883965894,33060384698677232178632,3773396000105323967916474635721,85080734133505069652937873131429991884,2416724952245188739340851320270,10385831803405642649062245852812756,696981374021653709050014098948264025003477,25962752094399687247816819125556695,1897361963080163138240511243950770726130785525378993808632455880039855288642115032,15543233678380275646680341455092644455202969214731065902683742812136957827581802911193,15543233678382153204799026217724764605870681659684252393913961568671762671996456867290,4697656368816784889276908143491383538697684832464068913724978883406394324863352149381269637781267773083555291,1897368297006425398295690213866597204999685006845694299666070494867373899704636892,1897361962638397445570562630990532848295005126931373500579681339698003280932050397,15543189206981113246534371798166852336686920181535912363371551673196461728731067520478,15543189192506991785264512161914841429917370836568832171899545903026401787456309368287,15543189207886733064790762526142371307990280901010947061723078060787895135494174873056,15543233678380386142028343209396835136378787454166277230515001751132936373567033906657,15543189197934083333178348356615400626849669362678440152318126969712077849949744600546,391706724409732243803739619,3763492480381408751883483223525,85080409446555291025279223808734008806,85080734133499024581226028607584114160,32174472690159508329969,34535655962384952006130,29517817271173190391283,31583672463447323907572,31436639013189729228277,15543226270403202181046080330648785773875731695871732696556105335597288310614587807222,406215605132538870822868471,340930363327552033328272888,442485446296811935570007545,442483380261475680100226554,336094069753274360757032443,336094070185633119124133372,319167042135229309839873533,324003335781555780356019710,355439244482743809409619455]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8041999637723540887042394084561275048191975983500131155830862502991525647539810941350981427972985816441770948950973285347663493385265980360245374388022459225676584716337225284953715151464862187576286687261170331190573905835026647388464022502087364976967362397267928571462718649758147521825898050381726250366785996930558553580246931690300144824657438568482846697466475313581143226689609497083626854424789575211811264480967527101273727044829848744453174968436049655958756179146161667647732980424711218831790489166056367083563395297097902991623252932130338540048756445860939920943101738971902648555770452514649342624402069837948849345084822194299117494793532182796847410365402846740081229852476073001512603665817854276413097837300700388785901790159215730347903048479023009865915365459968172872110448801732962424900358415041373464917436556839143417500822372021751234644610882715610101073913072909976780362156454412774951676065974645342967246160280014790547978026131566094656123927168918870587666855950269017199129790328362365479309217100186314103686172981884474421651810995527833410970386030651262053477803159146998915086244138350536489427858989397589061542210221039883722600727986604701093799615779256939222532723779238371265293352649641426306206558251714581556883386235743875814683447716036321974693487689585433793514914295839939327386567511413563746216377093216020837235222236437367797954087062344741901847195334133516387124146433331467835191153873351601098527474720994834224735514745323298661967919079990611642596401558569989354429743747394446335659892253256240571078254580004392445073604230286614491867930487782063220683798630372247325107654244130234480612081778107139102505949995367156081994860940251498741571468560627278832762208993985488113836588972824251420280487012672189978417930913922651807850629208059691388071663152565504252137184525410051662139004070090032298645284171034972506960817944460694209953666675347801598036552741503239196270427227769036268160253817940687069830094157999761099009269150092802434340249271548656609669381743159530566024135675130786686441177910921744872839323156107573267212201133796096451853475441068372971448964125095429243690136900527604625385415826621209106814782670226900679774503310291209280568926534769013607688780607446477043047018527832115764678172879695368544418680991429015623399135345684553344328643680415669723858083354971552952703162763310120189813154805985628452472334732936793915634783359712352883300444558176091668287657196327614867365708675280821516529210755652975561151473940788918890589749283280126757236060921113027296843783332309193638911093178385549061983684731849319684123219154795671696174188206176753964703769221913934093287118013827561710795120089425607697370413372114689487947772178623875780272387877899975700323877293400602519281209856665942604869112959160013836161708152145315660836360666523702238032616713230412423976978664646739355747411018219375091540249845031461123481385032304861863623054434919351769031124831733628142820152669580992186354719912212709181145146972524297307708359632465487369532953452576445186584706376843242177450437712175738223667864381114658387799811307970456510408396064300442991794721136829675124613702918474834976323292494838432284447719532760403296)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [423142632912737698654918144,423142632894712303955416577,423138205676134613663028738,308308554216915279507527171,2505817944724565500779637282308,406213243949297436000261637,297423793973223807016080903,1257898213499540007081870235144,3763491271455481050856539723273,3109856503562975099229216085514,30911660032861337989466484223645195,35049271596843900279592537636476428,252583825181264243213455123230047507981,493256788495342665231177230,493257378863210619048629775,4278468280955347790035913348624,4090296556919147956344774661650,4209114615680069486109910996500,4209143638755366494641562392086,4248752881947676631531862562328,4129915476241102157048018441754,113023030811,4169481191609535217681524430365,4288323435380931724071840355871,105503954464,105504413217,475112864947218479671547427,475123491568991181428037157,106578023974,106579531303,484794307758040261008234025,484794898125908214825686571,489630601404366731524511277,109799380526,109799249455,109798987312,1897361963080163138240511243950770726130785525380048533545927024034069342480963121,1897361963080163138240511243950770726130785525379399496438610170580503030439810610,1897361963080163138240511243950770726130785525378993759114854308624644292677146163,1897361963080163138240511243950770726130785529367894780177503856108882101332284980,1897361963080163138240511243950770726130785525378993085668218939666147417228940853,1897361963080163138240511243950770726130785525378993838343016822888981886221096502,1897361963080163138240511243950770726130801866244576974686039780349556476907296311,1897361963080163138240511243950770726130785525378993085668218939666147417228809784,1897361963080163138240511243950770726130785525378993778921894937190728691063133753,1897361963080163138240511243950770726130785526044824790715214173849364450631423546,15543189201553800896621128128911107353768546107815506476212244710640537628647617402427,15543189201552696536325801637253198408829536522684222277706807856141465506273890866748,15543233678381490354020921548746020911813180279384457961712092439449124617659400263229,15543189201552696428466268110444713788463395023906046832831417143586125114772461983294,1897361963080163138240511243950770726353831096301366146163058619050915725132633663,15543189201553359184854933532828711529393360378186549605198411724643875058300522272320,15543189206982217647269616683514591012613570382880972313994316750870803987734346012225,1897361963080163138240511243950770726130785525378993630369090222945095703168226882,15543218856994067977547907331659939799760975060826420759700088348249805520380420363843,15543189201552696428466268110444713788463573489765971637874320952060111962147560298052,15543189201552696428466268110444713788463395023911363744814556807077740343013583623749,30255578934535570724422,34682797512225863112263,4863988760683451978,4863953572553266765,36602663928806581245518,32470161148247404025424,127329927459695975352862461154819662759484871785711434131739941048069067168084838044341844,423138205676125802537522773,9817716331555491812103613364082264,2505885652097600298778958632537,4169536812676645655879899420250,276876482852898319552910939,295012731564541987458782812,2505892906980809614469024880226,15543189181648059748632834778327790508925414652038806282701574502416410573667304412772,454588134028921648417871461,388084079742198385351595622,696978714186151233518144552314551376057959,302264220284781501363099240,302264663006639271734515306,127330109584898287699330693228214945630996764557920977761918162164327548257732257570035307,3819512132756706928,25962752096817538851023880478266993,2416735833167861145145346496114,2525695107773648276458404779635,4697656368269905401443306385594223425848217084117243882232376257266356907970548350873851397334854070220822133,2416739461273719756116578145910,20447046011897116604632826269275770,308312981777792936201655931,3169321156518168458377012188796,3763492480381300689674971223677,8544958629913925491780171982199185838668727591237293080766532548476231675705391651237401094264446,8544958634889404392892291766393062201486274053910015289760035119057194121357404265460691993826943,2525699944067294602927847085696,15543189207887174776563539140454051956534086507370133740444648144537632673036462134914,249913038346299138246847887147439756933,1043085770253298148892158217713918731157947122664890603863374596640866157596161323505799861897,295011698492852656843921035,460619628919076135833966220,696981374102832883205835612903788915725967,2416739461273719753907621893782,268409573888093161519683224,1881891329073773311748234581658,35569592490168375711388,127329805953955552121679753842917357413106264389191165428881324955009321542950444063463070,7789386226211230127458306797147810,2179039251643550627919248627363,15543189163555104066571099859478220819197425118605818583914933333388376767014282139303,1897368297337722709496989080268186988516402468608086358929883468052692868453570217,268405146651490075722094250,573444380959080186679310076109788029383536128101005908526189619375948473318642464793139250226722822362796,2436525944407211570107343935149,162184964348604980624268238839980660399,295012731564508993519982256,2456291877425353621063954339505,2179001772729533281170834888370,164842121859851768576711426947410302643,411048357058066173695497909,290175256011325970941253303,169497016617535866885980766130150708921,696981374102783355927101626065837685741242,287752387290192794472388283,16950613574683404086865992612748328347095570108,2535592586705838537851002164925,83315049540807017343475764127626766108254620751554,625367261009063525255533205211560501327004936663739599424392992451,2387033735443474937917381449414,3723869935315049452601081599687,4288330689821401220373073368776,469073843767443327503439563,212794558696989165732796108,3723878398533656513547049146062,24015571418791378763220315990955729,2416745504574418062178744145618,307092543226093552830650069,3763492480381300674281539540696,29856974723800044570495395517994713,2436545287220307378776486647514,2387020430027524740010880669403,279289906678997778231400157,15543189192506991825704432162640801121917893467098278182355262536837260509111724742366,231611567192600728073285532951148732541845025040270803136371058808513318819556,297423793973217209137469157,36306615475246240863975,1897361963411662670433372985326499060275255007618049446071995619032577011031676649,37783490024808610928363,299847992139194520522987244,4090308651047897095818109196013,309522350535433726526887662,305890702469599640033040111,2337458098201018016701543388912,3109858921414632362678089488116,2268127411667122595333709862645,470287197976725500236961528,357857391305911442713319162,10223433859156517706547049635321596,83086567542033778560863185592665511688,25962752021863400093065538874382089,127330048876501739350272231641396899236613021779142991178157316296174855553942768801748747,4107742508908418828,213351479155282403243602101392794982158,295011108088942715088803599,85080896432399607344587011642351163153,15543189192506991785228310258135703927797739999496098668642974084957431337386769323794,295012731672674566862411541,32911838036754411624216,2416724951802412882353000191769,2337507670653596706381431478043,276877220776704463463421727,3793195785555478722275456653088,8544958634888736429997442613314517394971814832363199736145736150104314433529447629160655451264803,309522645467177110828193573,1388516896887678726222996641882120607733545,20365995605281247586097345128961838,303472260534549017392715568,1350403942564537833399225782042702287705917,604413935096909969432821738572785043838800,1043085769281830286770457239711068099160106707718906632799797899794587268363198782522526734161,2387033729982698209565729757010,1897361963079974398866982983546766358944036585988306377528870817927847353617684307,231611567934019008679942132574903105989681755594498760503996744100245505251157,34831632655242214119255,3179184781248089192591434487642,8544958627925178921766963899892346083518990143374729913734158486144639264215701416341270992721755,287752387290192786959341405,230931840732585301810026337,297428959638095568348845924,696982703574217583366856150860193460918117,25962752021863400093072131648690043,691536856150918650112532729344155108448125,249913362330033684449547792764007028612,8544974933166508029248753131443706736564031131140050695561800306675347178637327330544297872136070,628608254103506612568437919512816461300472569293975172124856489869,309522645467170511610943374,25962752060549764262578406019340175,25962752060549764262578405214033808,696981374102832883206426034821534257518481,696981374102832883207163850541287111137171,696978715322273238481558189741706977777557,2228552017806835285577062619030,27156489905753658496921,244588336937369965121498379047733860250,379625582438669625524033435,15543189204267788416042528249965725829305607297184430075826140397758174960137068812188,290167581445112009000785821,168822178809387606603971444087015479199,1862070986719092325309359888289,4209150892753006033583738460066,8544958627925907422601548548293940881734048971945648511501672662010490840125222297124097458378661,2416720116099134423836301367206,259947093583189105867265960,276876482852898333780481961,2218654543006877775699351738283,461828554846816746537981869,2357324384901914691888170342318,9612973513974780909763491410909780671424127598320796506032,304684728399169200084916147,19311171596153290128352630305920950,28883300220580402643788181124978615,305895130084535885419648954,1897361958441785164376355085923835237674305419620767450493746917795281659243730875,15543226270403202464145267193936429059577694305845771436280239027261879057486386763708,4143813095423580093,25962752060549764298607203038566334,168167626213903181131345639724951934913,388084079850297963568535490,3773395991840137655824617052099,696981372966780223431342817348940668377030,3423140386208716744,304685908990807507532912585,3763488853161210035830299432907,25962742176372263129399068762052557,15543189197934966810630630883081471864934070995975615241540853624272283615257611409358,222466703393909317098969040,304676020545159103629891539,15543233678382153204799018584670968673644266363017383213594876432696711814796817668052,74445774203715787254945616538280204245,493260478438632557954406359,5709671416650001251754816520731342320740636633,2535609513438380730910772795354,4327282089772413536474130110647077138121460557721512021107897733945310,85080896432399606900892277393736374239,1043089252487480159642731587642798133636106912541390384592066234196102655756792472118194280417,276870726549892051369924579,2535592586410672580881959852004,1897368297337722709496989080268186988516402469273917390530243333277413026407847909,2416716485631804297076852824038,257528946742000473762338791,218839483177187659347859433,127330109584900097944630400378085719672390005646463544841960961258870518422230203783649258,3723877189608053051911195858924,24339485793635942417321298967959533,309520579431856254428026863,36602664199287515420657,2357317124706043034587751716850,85080895838114635599865756829499791348,2386991415807583766335438624758,80427462424200768616662332784906344440,577178715886279451109385750502753301633018,270830820106540948193810428,270826097397773511752161278,24352620850743750105087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 51776013916964059672674355406543516321916443683207943192594143932576875976585819732683360120733912847264488411700250164032404908974932759722358459553141823327263553641112941108239033112576270476798986574893092975780704010492722961547800555230691672262364987896050995907691922539971708924102971052112574752943939592797534232364553917028864508982046324087789010570145429974536031993712536853995144791741494298325163376345926835268026073096327056038289241490319741432572076856873614463429915013147844132981477712848305211246425982605337778302094347169080872558801191461412212529120256449182575061298732212048092157485335902300148846410934348604365975006050460986573163033486647450246896565502895056329913103609309571277491412757559608093211630925339468851409350008821783832459177198463254267834576136935483770934663774548514533067250299427530822621164731062988307175390047661214641198945177597811316526191099517218159642843218497715654416727334276904557676017784807865216282895344449219365326474556938709713074313878956054553805875702430496710210917887575358611063401813725997364311168521339320128091122809123413650321214109566389081055264935416467188424565557218433162899318670800695980618239244777971281608077425864295203292772521898187817124523699934762974503389744660180441605333786698730311826228597265887606497711322697203452558972231577626026140006622551807002598626097107449194442727397551481547429712384131098153381655203767350226660316809910644110691371796236697967438210010573321406503572986792343225401350855042724348131068458528432998050412574001545188041951864111326078855936066353995931594466536621968874270275240713556295895705564329165326828827198582843665588840308016258012703051952497886637844785619187268313649920354032725247587049041665172252596289553765734698444534821492769688879126690193071200254877369483505418834721500688040538403858357690873458626323966525198413902337686781913160394304303582948787339915401747265547211380890253836608162912927154463672658975373228098319623761436179070276891088909259778629015044992016853517948012705655323485112688149509196339410798172891070506162578447189378810540690982994319767520948486977565168675443585331822061706120433185109781100235778625368020610987731251458734141993457646745126127576971956179459397844740430449495584168202911447217859038505991922667309848995555959596075308057983047210485080327127113834033037638010758337810475351469782345777996082579830831207925351610943600235685422712380523877361830752558871797921581548805061711116871432062802467462921549317479040263946397165783114345327063692854457967119336594212339881471612288713005406135485591336271980545591856283799214052723741551358015797854514021773975782217816245449896682548738192877613114923307767567983584348187209547299431390331893576840727126923215027616349199043556762716821503716736486813927428685002302047844937071106792897626643546963804893288691608621895348712264348272668848892128534423218230269024441618791062967365246094987584652349624333072192544300647149701436262653730605979949790161137572905029434224051309831499535010430568740065007767329282847197773624413279256772192037992003825591464819462093693518608211918854955831314974003494746026392107120647884536993379814879709293206888268580318222431142626382553427303354684251358868329328713405392541642187364238228405074289297054998625492938740449165564486746527179872673635625510766655253607556206209929971536334677664264261119552325554404678023101489358494765722434182116748305983736696356088122370171714905689492962216154144483604767981661693228176114190071083710381255908897565547657319442347495439468777443021677043311974271520654553990574159130025451905347670765323358115028924057254559506620614278008622693984965918732853476402495197199213166375204892543433896549018778118731318316749795671971336688455237968684140603076904686700755956286960244810781785289498091967490111997795739478410680710609076183879655550487546)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [19797493857452180447155474391046146,3109856504005751019983640270861,37634781048553328580624,2387036148129485328603557599263,24339485793635942417332290862618657,20771713137714582828477245588117594,15543233678380386142021756771989842897964303364686717028262989307523456335620258863195,28558900518836120726619945607927911,2228539924121366487609947461736,20528274693984430872211060702746729,231611567192600728073285517982448650728413531563355521031660568826937223354496,15543189163555104066571099859380123143822922459891402879973736888450626402733746231426,3763492480381156539303864473731,305885979526585640750291076,2387032521352044518912463149189,2416735833167915194939288623239,20528215254729396253992505972136072,305895130138592277502957705,2535609513438380717724418381962,24015403015424706445376282373134475,2386991415807853988910687590540,28558890586300848794977315641628813,2535592584787124941598610725007,2535592584787088910602568505488,1043085770253268497071056493099271118596567479875823100828178627472264335989862519859401660561,90473404562,9087618902005669670419954672146580,302264220284781517201021077,127329805909486866284474063930114766088419235057595999115575045231585795358542199964768406,127330109584901002018093499354282336086648582441175548559692775111852970827991127832860824,127330170330367304394308834863337354388764436673208065834664720557092032968367257393502363,25962742176372263129407868882032797,2535573241236087292592080787614,34979170576848733149343,2228552017807249618943145875616,2228560480287554562585243621540,8544983081309441899337309325867387243763405712763569658600540091610785876350216652746544628308135,37487819466748268157097,4090308651047897043032960768170,615300976753017211059428764651775691266220,275661652363574724636481709,85080490189924980418096507144166086830,1897361963080203592970052985801317106271184268763531146724315220611856150685489328,1272149491666300458289085926913464087531104615779211445,70000534776889855405626691845977724891806177245474050115886166981844527487021767553712647614002829497,8544958627925907422601548548280447742957723605334548889907012331553823338041789432575226182310075,36158464879360094443709,36159653829664943249599,295005647204103770776639680,127329805820525067727929601546712518092453153445157581165080401410913764505897097258539202,74445774203715786664649797383481399492,960849642111876933478133627627552865785847847724456161,2505882018383210803498817296610,257528356446190115056556259,33797732162838648166632,85080896432399606901774991719746803948,16414045439516299805913073099222574590314289393,85080734133502650030519299188020517106,3723878398533872664338930374900,67797524626382444011397843746247809270,127330170293307503458339164107766075706544686929570431936877414341491092801544992513267960,15543226267688552417517785385080747982370465592198408597350155711774172156635460344058,25962752021863400147132925269547259,24015373314535170207209913720805630,291385954213784485354707203,3723878398533818623342425708860,3138925056326713173724117194342612265798562028425484376392,10142403270453787094221273487939913,696981374021653723560518189300762537138507,3179184781248305345582339823994,1897367392380242939558064779061355288892564582392307426490830539964993451173288319,3723878398533602450560311925120,196734181740043683186037375757038950785,116933333724597178116238984825139495062121455851906,307104349142302925967628675,2386999878141017338725234252164,2139403405589468602703200950661,3644650234838800546445638769031,1897366488086328376431435586971546227990887832186948345344274661954214177266407816,658861772179052696507550256243356770539916,1043085770253320384593671846095898197123844325859234903038184122070859704828344549662849440142,1897361963080257526027423745650554777318082538426893289398028388124098016469522832,28189921964418323650961,253908023169185270478725872963636599187,196735561181581219042491285537764317589,3723878398533818590357076351383,3723878398533872664346716019097,2519903643821431974088029909095579038776310392880332513763722667774766361417488803,33797822254624552360357,276871759909884328860096934,295005647150023189973277096,34387757706632512018883,162184396411408589521477366148541585860,2060180078778554770223666567621,10142403264407387631154403240319433,22717170368644487329768272528841163,3109852876490368332564515101132,127330048876500831963526040503301641917438408371169172780063915012188743267733373723810299,680645161304112933003215132460743217945086,299845630667687509874743807]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5023560275807076746574167257545455658975899788689719662503495889307587584001738316266843608187554954313829790530710944083344174133134765273996670413349437131680024873606455078210592641234642733373704528930674903078650107997971412348222925107562919689835664675632936987049428860234230644361085753493612291129430768921997342583562486876700188486465103438987107554857948556743092332369432595957403185110922339167303768952988613513432640105436266022224510865420066476230424688179552589244261563303053862497779996797706436438533152742822565207992828957811076091803484901346694270705964514556409971000235423480313516750548987789597238489052272038490939487476455180943634541796078440628050803622551575277297811673702302041652549626987799534041280334506062628367076250199264441963351479248216338542166395089951246937970468840997203864603747151421926646384867362817260565931613187156749060931329113771968631740647959821046570953116727754669135174018001231286559162211915689689125574581819014546910181408482964075717356500965057597327297149662480876279612460649415932558936045874337608873820195196906578330742505128139698378898754764021067143377265290694240728558846770461008960271427223505211366578747476636448100408001691169870386240775291448796877759357645160643799168476210354487379742567821809463321554792382422377530589177818700553977698082704429736378058299303368404022890184986842786114408826429789397135241200482849274558603786317381424959139325611035658758907085848942837995861286641695737186847641600243182354476102436897613285092614803927409096285296778805888079832389451173565605412764412901665647454007097044864120327267714876775213823266393102144985082360062091365682082353314013692855779542657923177304451523887956043573162432574671519642781792251098918906164698769046111100616554174131545833899662530132603751195563435547887670361771110816800807191194192123471145076400074167490372011010096180510386787819849206161075445922677359905655369916130006596087063389582455914169864145613924206660421815838927688742120725098322100135228092008860145104361940920472483696637646762015304233290556513013074153975191432470403874523550622189357947541735994025949613795589326048363802626171882425432722611129144925798314527140474472436141461494801420268557610031886882816764348834067445586327753460812758351272657902643674500081420954729747650361266023013067827021573124794323101416394540948135977476953652381093697886217920577848165892844761676815148372003305287646359385313024592118081994552937511965460801484855249999540430397380458684571490975027491209226731855858711378027485618846351314089917433542015921646626851213909810789944486656266043712710396061752130946120531982035832167141850604811872085877660975886423923661490665958168215113331470675005538763209108897693859389747759710305214069769593201067949960551469865148393720142350998174496695677112303643637744854153775540218534109563246478465553873027133554064014933182982074300394565126436126470358141832817039078857036445929817827407906201891815281810082275292165510718664471271118731479108792116945859891330374594464412019020971000295212798102279327262927614098983452844382266114862015073773791697720669329459272658366603421958304)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [299847400960540079474612737,3712299454132341453061096068616984329978939321659565395167726641416191575446436408089027839560176421814765810318020909636,1043087760396294815445205323803047050587655441376617863414285214432043226236502735954966780708,36602663981589582617382,213351479155282402505389974711704525611,362693684952237913229597485,299840317068524611945896750,304676020346983128644852528,307093871986212386994330418,9244743501107886287295524361774664081632241755830385646393,2386996253282290156061313080123,3882326258719940343936451812157,227305210955813388692921151,35422018535405181606721,2297888753102746234897924627267,299846662153929443692813124,272040779520379029367167814,304682366351142062699191112,270824768637645866464058185,37488324131594596031309,15543233678381490354020921548746020911813180279384457961741803000391973744256979245903,307104350061043847020550993,307104349556640688754137939,307089591747032948176329557,307104349916928658944432982,28272896385815518563633487543521919602110900831565321740836075754753039191,3927605124642085720,423138205676002656429775705,15543189207887174628241048549117110759577475876857030838694688077241681769875316349786,35421856282648058960731,15543189163555104066571101064755313799401694478394866701705013465343347319447762180958,15543241089075974767048953485146722566219360395641293288003250448522097401447454808928,37340443892473248226145,15543226267688110597911804120395792979327219514490928625416588725641437481657508502370,31436639006588096060261,35569556421802632584038,15543189163555104066571099859380123143822521024699093231819235125929291953063332879207,47815762257045511871336,127329806028068823822365135780899098928851820399880505709501130508151105697347048041290601,442483380261466868974721898,459410703171512495842433899,291384330359841057743477612,308308554216915279507200877,276876482798848542256012142,276871021877967608932834159,2525689057093207387048927239026,302264662988605082016062323,1990819170722482474805971327864,454574999820965605759785849,10385831803403870950976639739403130,2436495720228649453464509324155,1238086335987392001253194374012,10142403264408715382376749642062717,3525793483957514632296224037758,2971128636475674098945734384511,127329806013203104218823752378646451319344428172998362748107931201157374727438398772943744,1109328479248702872074074790785,127329805939126023509969707775378197891094278058988634960001929398547953643031702904183682,1267792054142494204109090364293,19797969280835568923860868998011782,950852810815935857141479971719,1043085770678375557356454331005553178501453460588943263638964510063110565163237146098991569800,10304702164991478743359784409111433,20608176124192823071773857920719754,9087618921352024811390322480585611,10304702164991035931339861804751756,85080409535713575534448336886492699533,249923746626636680276808656936198347662,696978714916565619247322701264044680158095,83086648750910034172654521025814076304,84416120135610193864954839932163857297,80427868191265308566993721445680716690,85080734143412215417198796830121139091,169496691514600756586147933799960255380,70456386216586847059251190246918003605,696981374102783355927101626057038639700886,573444380892257248563711723844232697366601133705962015213741462649947192155962773283359280572183224458135,128617809089700860333219428829049656055407378111388,307103759765233473282513821,2416744297419774144188359547806,5709671416650406791040807536877809832194743199,15543226267688110597911804120395792979327219514490929680864466433725805396982737345444,70000301137011513745314186802123558962350267072641058932728200508330789462006414885699418979371522981,29856974723800044516414816594992038,127330170293306598501007690331360194301613635124546696101575283885204531055791724615900072,2535607095586705494857716997033,2060180084829140869595927845803,15543189193408193838760999155097447861253606915575329777509565090826047616499969891285,127329805916893939063148866038419294944398923864969082649597047344333561800433667335461850,312683231492060567338143151586161891636570753655642584513621269478,2060143812922481758209747098600,308312981777799533271423977,14025049265840197841193108212665469577227660922443074265927349706705290810937918102513,38483072494863166720067763876294607230293941411514402721240710212029026611559249040969504928798716702996340415487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6933613215954896660271346139506270023199644299467772280167785833247091106452124342901840076244998891076688256801395935258938317535274563039342564640153415722623900583546941371273596952257131635187279201257976085720925218654640101755029546678345788130891489713853844589483568815373586545549420915583424874993170067431110630791270613435241789036357044388934717669242930662943638096011519260993591088812069010382511230364115841892752583592616749239123636845551640040082926424752480367661217830974383428984718370313035190368612419922331993654827630534747571421797260137296113338521489175040223398065728399823561896247443657898870501469057115770691380497888327471679566156854949227425967095583180076227776815598975423065294295186097605478587603026537267817464020684375127240527290827130576599499258143557304418713429531213746968760722239495245693672571668752403500100710911275723561235639882818920388177057094737957653245551787679588670174021679486304867613008223494142179742775902755298045133122539198851524955335375640149155382751566963979343273790739491624320097581251352940599674595381156241769923299443830123636145482206400152214049700136795535547029448010347494684206618033406547862951883386394180042453552497440100918102319481717501043108639665252861612563113857921913391862590519246201533794376669601944799888866135042699667157408227684903092365070795995265011645728799916023019954494077362565467080737968910307380554392984617220663227430453036337954918913022223311813883284156083441829434138877049966324741181879964150155977166007956707330130538160102769692759167207359510286739792263273664482245086279885377601702779183830574927086280663639381577364068333299408996037875520791723261700609749064935646090843088691816798882458451523813146751138972066097927370665982424573369402126198345509221654094036029898281131671887635521814973895802592707624883137106991850940563784577369384633462409581237433702280772146553243600237053634525580688230128702730282496960513627437693447293238199414598931580632426618282091349074234622149158841083265499771785013665021066816353662076111267845702054393787121554768200365333463666604451701223716011142147392183613835774632799981836774382437918933462061723201926984908708491267827589373419232954864372880822776586283553750318375613266701134778722080692775882526857551849732793293965488535549606306366785241549954996646810632635825185007485585771126776854368817390820428572414006602683918385690966550263892046523828610933416267190798436442712333897524362219856830276056525239515692194462388228637300362036761722285346497669064314667378156095363051838049441616496953755400822926576476099169797297451053768926472848357612623983576588056587044312339550377551309012395229817136971768139989848618432280952161655932226691714710780591973562461473059737490568757713392990135363482253124412050129624492660982708432419408263123875394415477503041055228687321933972931852390082054586133799227002858422802319938859014203980112534695393744408836119156827382151875362498587625508128284424909388145235224881747642255106277986520376062276446703326947273164446804334545771361716833885574400685574212991737193756405418686650172106776310732326)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85075865770822369042751486915555171357,85080896392752877563080789304779512909,2535609513881102575485661977766,5709682305018045371774806403559969778489826480,2060180080992452322431118810421,696982703574187846202461666431055875579193,691534862065506381993547226121776928300347,1743228743095197694121862143293,37488324114002409987398,3109858921414614328486222699847,37191734672094975073608,8544958629915200590586838401605793383417202436139712464495089782592055935526513128673800671403337,127329805939121497068200779657582127595276986313218423577769546813559086617526840916385100,127329805939126020196713575559744924066067002172796916382086647358855601342305771317042514,37488252056408372059475,24340129601038615233457584094715221,3109912127876279968501304204631,3773395998924552176819246734680,15543189197030561928920440243626702382270228224120417733509605353806287306062876843353,1897361962085961158666718856937770834078876228020488110960027170392114420022779226,696982698705854903083654755735878830333275,35420847241015636303196,307104350925728376260304227,307092543171918399801236837,37340497948865331535206,3783299521305050677263940296039,2228539926335264037618376449384,249914336579042632531460572692985716073,29517817299764519411050,10304702164991035156725125017771371,127330109584900097392423312515030946003564566984667304246557060349240786335122235512003951,1897366488086328376431435586971546227767842261264576037524232865792280338354871665,15543233678382153204803962731396728223997146567231924445428909776268663411586502696306,2505874764828293120124231490937,70000301039217870291297558462659264606405703204115110483856630567629108277640595278093045311762013562,1897361962085961158666718856937770834078876228020488110960027170392114420022779259,430393531643407235837730173,15543226270403202059726320328470906697874163804280736208523938967049946034652332957055,305894244640800547561446785,19797890041790804217986280237178244,265991427046897935565856134,17850550900179861893186884204633480,20528215242634677046888889232301450,17201266186720526109506817352965515,2505892903733876423708277284236,127329805953955552121679753842917357413106629853830704196543035089269189480507466088127886,296213834703536110908841360,374785747035486605189782930,461828554846755158048349588,8544958634888736437410851747585435181496886203265680111649023544686286883356209701168015268060567,475121129304775871720660376,2525695107773648283055474548121,2525695110135119790055116447130,127329805783471599171988419012375178092303415994064864962636181676366486212218896750943644,309522645611314299606605213,3783299521305050719057461845407,37340209683300512243105,127330109584885621614044117629600317784953092632622561018982778462851456814198213997174186,2505855422014891020492617424299,2535609513438380704520614157740,2505855422014873001692840205741,1897366487754855860132395945156617993907428346472749067898629200368543717953314223,8544987155382062427444664531979702745581808745784310069788558983098321100835660127201733873966512,285340734711847580704873905,299849025319003227543575986,1043085770617563374905819845427813035961108761550824789463750915136852625251194750529327537589,308308849382854663074553270,309522645611292308568743351,3763492480381246611295070231992,3763488851832612105955277446585,217632032502421442363268538,379621450331966117467987387,2436525943521749829174854393276,276871169560024181851692477,2505885649293406934004113481150,24339485790008722218605243905121727,2535609513880958484486842883520,305892916078840100493893058,1285062420282774250598464612253345570299335,309522350283243135798517192,160191284663678515975019082391260437961,127329805790889530330519682098155397046936970942014709127501622735619165712209568242539980,270826097595949486737202638,2386996251363792715004487605711,1862070986719092312114951921104,2387033729982698209564119113169,309522645737434879845342674,1897366487754882841470622340972091208937114739348979269818617994177563045095480787,15543226267688110449589313529058851782370608883977827184940961805120357732352091168213,15543226267687779206224334440928940047787600300634885370874604938546115566898728869335,33650104048291151486424,15543189163555104066571099859453700890543570945877398978040841591853076141911231634905,275666374730057602871631322,16771401888260292465008200579203912894803910112,682521274089744609681354678340092832557003278161812961,32322569069099636366818,31288920806856328879587,37488252021223999970792,2387033729982662174168150744554,1043086765749829428280403887693572613318493953395182453294287318861712745223659773897898663407,36602538098514863562225,22433835080338885352947,35421784130494945861109,3179155757435102593695609921015,191032712487444641209064952,163512407106055497606972960848680132089,307100806844889060970700282,696967412583903371714232239643079863737854,1897366487754855860132395945156617993907412005607165485897192100171070163582393855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4219178370771339884314894121883759064417554991276369323601025042410228702729848152521087484931140269070761346854764488058568595880334262356929671916005026521998643290224825161276649453896221326644343554622195744512265508173828914897434813092618829694355800442087066701219493264162762242267222168521879681277697639878752851327625035715286135248211267172308044463685772587963068048258006520261701436803268116904134694717462300742017693028988280594718992851506950863682480839564727328984521872111198944381086569007384243656140444691946881491878740789882688552199813047549541095807224899822662363769499935767696008032942559717750620515343662945838220242148268961175630510147411491760989288368575771694017812961055888975605472778464213156001794280671333066291758359227350857818830791899004299490140269959107276592182748978191136368501862045420063273535823100331567892200009061355951650071658972473314751198589728422796202873504498207895083172998401857116859104995140352359578619622901449433916475785632229075030031853714911898522247339696941131373318164248208032063127898355492786707111002270203787821222356099128202659023241793114340121754874058058832975618783541077008382456818770633172370970799975857754175748405091866272757307184811321762240630967406694414069973768955454909660671025515449103625202484351824355825705683796347713134044883026972194694785285489608385970196664314016441308991338663200761826680489413053463285880210487512594334931299214900336224948407463666523875772472636052974804050835149720180020672046841388680168505400065199699546488724338184138261421775212909505818692960764275122070977747546724016885501021604608675845575399252083321193577935285462105279274691715781444846971850051533194092151804450026902368201134543554353580958800105561342815035613626215928286580217857572691571037557192714273325551472465092516429592917069578546009368031608776083693685742700534938177778177821733108847947639842857780285189093789758909365397627510919705339460655294687611988080786194855574532864193574017019564869802658845805713966038396770119694763479164518005774377123627059618385507728784073816234660074114824454460147652569273889167871667949940003306319758727876866777555178564316736384022654830904078461689414147751627281131836908805693880666931359050450241221170399598464326983785238124718446343084420961892630056915397278387744376621708108735159294750841206354541312468123757748724863136772714567089464792241004438736540647124153284270380561784942612522520511542273903148885737713810638397550972086851440640929496247064678183173276929025104205010181351397388201074050238446681823031834223111394572048204010042791421766377695934110625388494750773949933130249604636324531164808699484321306959504545558064957808534975060074615809703145903958512178827479275800234319152973580646681947712553102325004809359576494812945389428557688215737001931509325405135048334292537286774880499597219138953269200147418898240682960413752252536546300121051475716650842741897430502196339804415463233282406106430169474455326469635712115303183834421956762854143531778384709691304131581765876415250198873036273327746502645834219518501653179168988776460333057176820209973499299615035875151091383525371182412931206168203841184104574532048207447923109072779968208263979206832)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [308312981777786339131891200,116070898748993955215154690,8544958633397131126827133926486788259607017120063243640547366510250099533987586448991653353954827,291385954105731089848114702,2971186667866800910915966475793,85080734143406172115689785660422921748,15543226267685459828506256859568779884596747032004394454707101626096830300340330896917,2505817944576991548189960871446,275661800874408003436158529,20528056748832210384516832245718596,309522350085040771729628742,15543226267687116247629486594877764226003693518105003457900490804314419211245114564197,483584496656866072398339686,2416716485631804297076852039282,2535607095586705494845100039795,297423793973217179340611188,2525699947904541684425098731125,272041074794409176534130294,3842681952546502449131768651383,94229995128,2079960525695456534581293457246,309522645521213707139391384,3723878398533368230394339827617,309522350535468914121023395,305895130102515090966093733,691534194205847541662525761989232958840789,3451281297096620918412290781458497551117739031398530437647631548522482,459410260377623521054334964,309522350427345129734840310,8544979007238399886027619083744776342472936485296104303790787447833211655321390422845934088953855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 170130419905541756518761480826147572284503182950153725045147222611177404177365068125115395596239734305058926476621431200668583413285580623382239018165636600313601929856260519785389922852358001327013398777824341776499832371389960264090016113514506728109673588146054611528991853361857458063381437377063442026717777278146275563474241145981787078582220201971224055492646193517862926859761505260328374279904415739917766210118945808382014305544153690891133904931076317972155066694682313260445424320743457344837529655216407910386253094498262746118907023889690966872534904700358796569047623550018693386670841173634962720407424953738899749828508115167883867835139216096661231240057706325437998139638029373193711205407958538550823352200178603382997022512018357768612604322096987032388977946047262018409989780576203640139586102777560644781654768769106670782585008125046492031188676605346203007435880862578375322815822464595945357975183393355454703645391315106665436690876402387183053247132303547755016690120398781825437082631672081238403161524449450737925066184897574064478662421158514298842968970104379420449111307192852159451769571767764034084232108737382180214161503497041678271623138198133007342775016333964898516948667984156691606066196877015248906574304963407818191665153196515367031439306793897014347608007308339977257773807223146803742513787597290252593559482561144279855184123301680746074401535707610399637187452737783955558348263409322280961738009292981582788286132925739049830860505855802379099557206066429317903844238439917256144970374832222061972162540905881832606938177645045143141714172640352990579240538049094235174584433253259318303424757710206629336061177827791557355410407227273998665675351530174168885272569604316737001878841782200099103519983552231466039457709430649629440837817251498701577557301324576816208556933806853603433913964812878189216367435563263727029192880807391712418088739867571681154060374459481801664467025308725979635470397096442319915751276227004715499518390914094908976423779269590309857813066622695243600900092744242032503203061305923819418743143560967748189948881920020941615864701753004650184934880737781198557151464121120684393096889643225373776240739491646313259927095034878858483937112094787425698774137136660224265880363140186480993737331197593769827008209577389711926015186328533317884700982155289016968347380295472144095311059115330892869027978256813860749911553994544685428513853345252434973851007982005095898277956047235286912980360020729668454647996927680572720649253801765364071694309079297118861496975773491864916810602377240859922248852990905159617304359319355763375168418583006084910906004841185069650372758816171961758243820125332415168675384560804574458566124577253984927491638176697363815799073413917298248742711343808981379435454047313637170614474827704709244298418274172537681983376668388586456337293492833737649646577948290244347764079159188587408513248994721395097659558770257791573726140693633518)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [127330109584904621404305697874581487471578854309755221160455524817288682938294475764473865,309522350283199155333406730,2525699946428766116524559081485,2179001770811017847712174940174,1043086765749829428281397847050081045114866063195438361276650376226539521924173277086230716431,2387020430027470696815352225808,291384329783294536016404498,15543226267687779206239143981944830902167218068848823898172928017275716618471462608916,164844150140446770134434710692234764315,166838235523039387763835508649670713373,15543218856994068071935694244161639583812162341498603076014800336857580061919982592031,2693850619857224027070871642145,17850382531872038398223483368841252,25962752060549764298607201159258149,2505855422015125207673240854566,127329805627843412513350459922475653262303805739354844911484518099723355782626552667119658,307093872184388361979371565,217627899927345770741669934,1881861102090981854325932236871,36602664190497865638009,1897366488086328356684577381046104529909758911933692188072230352363379864445591718,17850679645947489401656219202363561,295011698492852656839762090,284129004662733820374687915,29856974723799454220641849069543597,3723878398533872686337485447344,3644650234838854613822638235827,309522645737417289002295476,8544958634889100798988547751852909126603976586177297532565312411884090546346951524602298816733367,309522645611314286985978041,1812555803146926324958976483514,3783299521305122741461758976188,2198811232685460106325825200318,295010370147117773816504512,307088411101245885639860417,2198841455831238706829390717126,8544958633397009643315173326241938319978359719804981653393540257344889517848219629432375478264007,15543226267688000237327338217243371183612933147727632301153701134916172994373447786705,15543226267687779206239143981944830902166995023277901525657134048879610798449498202322,1897366487754855860132395945156617993907412005607165723581679642964082944214245588,1897366487754882772358627415410470073396216446756091988087554108173072503250297085,3723878398533530359980925165822,1043085770617563374905819845427813035961108763378058664392085276450201263566926069735296540927,30505942506474107692912768907485440,127329805939128736945120281632039791442073756904541630448532375921161106111958738621374724,229721881895328937477906693,127330109584903716447365146615858404986082192890342563960590809885814802634740916074520838,13203337079074303982707580187319912801902928135,1043088257719486772832917227678074399328099147962915163121166012283179768620113417142310740232,2436495720228649482054496198922,284124281611710407660216588,1897366487754882843116126898293297251092094810942071244832184687798580725026857231,8544958609025378183654333536612833719564940841841133424059252972379731847608110558888043131052304,23860299694605676937394017898139644808062967379614409379261457272214665403143611883793,24345966917662109205123883374845524534723569089377444259574410374649391474444914008338,24770925737836487439387515666963169295551595808665937299008301194082806606626127028499,24042424903251839037792717451904349705560693244021384978538871540430717499674173841684,24345966917662109205123883374845524534723569312623281778734467229452421294237487669525,23617466083077460803529085159786704944732666747978729458265037575800332187285534482711,23860299694605676937394017898139644808062967602860246898421514127017695222936185544984,24831634140718541472853748851551404261384170799140479139887363477084117545746216132889,24103133306133893071258950636492584671393268234495926819417933823432028438794262946074,8544958609025378183654333536612833719565038933528370432366906200759040749293398836400154321494299,1043085767703293235309366886793558803657859633296727007722286645280045076147920417371563434268,127329805627843412513350450048041846149641068517579741491925329222266905327945351791845661,6459065545093220089973147066862996014961867948395040842154945026504364824255549010213091631801255839651799326,8544958609025378183654333536612833719565038969450619622408863029955595437688290593265233388839199,8544958609025378183654333536612833719564940838849805215499285419936378619954488510410334912258336,70000300925135898080496300331932333830680615887270010951754874650733338529987165745633784983372112161,1862070986719092312114951921955,127330109584900093306158086447452764851545361494139556792155502647652355510414088910872869,35420342837857370808615,302264220284781502168408360,295009779797226828402893100,2337458098053444064111866978605,70000300925135898080496300331932333830681017670785013680934699195490605287018619764094015933687996722,1043088257719538657641323854828365801970707908085055251898577365708189896316952071155821257083,20528056748832210384516818016149884,315254081723497204744731903135845693739268948825728684928694092008940085855577102755711167247053281675059325674922495]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 422037174823857413741128156443522019637948053550665237043360619649728770343113699707773395358524383374443991970174213126300230892364637860801936726333986496794864582186280467157085206596495120309031404256381589799306136368031495311016194925215843097683464666477435189407801913813409151981097890283692714374604880925008639642449694144526840489373040656817522382282751229013861636199833473455331258578092220990780067534199000012847180473931120891732372710283143872970545299974812662962653161623628117825423009320348390012730762102332396030822321565371632771218872914168700897142390400285795788558170150303740067234750314553457157813209689238407119809296119999207857190182686545689743916808293598400249183290126511737291789793606449391687981406830315436724859098955206222905139559608952206170117922016272033163032837410903371638211334102904676992133723891581840233546980376044632835831780171289491770032815093810831473993790803482263785088526946690056643201540203887084355380006377178673660187723052668369119776153149627441478873967787763299351275662424380843287833179586562684938174318271937654088632731781214467126291634732245721434162199234375188845709359591041025550438891112218947278136541436685060451870460082033847638290908059362717765793395468895929646430966166156519174626845287886640627761821126376810108216877366220182086844145252785934509156205291847650679567509394053763020715365329864098986515880539259095355945295732723439982988280455469857851919831520807385734544195345585308605886647070178967891901358136159791363849967890996687190425795830539905517226526067138837155057061197945665919527496362961724342246045432810858163958213137149292215265085707828168305600088844191812360012306092877886963053240883365577471233958840304369860860694458801981029127995827063555137181824955874155249526970342920848421704536128817459964639342518212201949705238449583962117498334118253920500693333858264730727628959941337565045827614781595005721989500919525532332361009438818434224569822439321813364182153334030266388441554453591133512980592380534152788942299951105327812344700545694201264788878606195066846476073313693106324783176319887944265204658841298981865544863495267548999037762090785989686648068421321174380285868809020882222331196146912680855565622845860398066310770005090261736900849050920366619280058314409080481381746146926190776504292617051609421583639536652920426906446325752904304714464842888322824478411814309564217331892286418188508192976218102110204545226776702365699623149021340742273994252460660854203622197140358686645033018110822986900884170802072975690019054837470092919186047214739718877177316833222600826517776348245615160748701945146490418401243564252377515673776417839194707849854645119253317928661704069547543434957511645067596813704233660063307725414379678534867104183840355340466032345864540981083613182384792862289435840802986081708082271935505043301969790781169896916088721385885292108352056367706670250635156125753773916018575478936932871928033404351887492230601358372138134534037165934178239249485608462723512086379302163220630507259434425960464868686060209196864920674193971044356753214565518374009113413568)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3723877189607782855722345996908,70000301104397053412315760153807204327885458787532011769027745738905438972990359813214555416734671471,290168910709783553533026929,1043085770253075800940063831330399901625135686344023532855720402211693321988845475698821309042,299840317266700586930938484,24015492194255641885658020816921205,2436495720228595412470688490104,212686864880023668691468349528762786426,9817805463238320359483404221981310,8544958609025378183654333536612833719564940841841133111816151091559976595396806460354840064369356,231612120087265963422684010670223174613029732962890183333339681525617384170212,308312981921908126154990309,2109703727635435256167126377192,2228553225847157128277437031146,2179001770811053883106263671531,31732093114755835896556,1043088257841007345498526810890211623364878856005835593886139501224804363108693104983289045741,2535609513881012426525422101230,950852806093569372071737762545,309522645737393088470426354,2535607091896906265157354627827,2535592584787124941610959250164,6238889677958173224858508260913995668645397691332126061302435811095094580580485365276676242952020876876522231,15543189193408193811797760876034218672774154098055463700129650487750157361184586081016,309522350427382523064328954,11374665113670900190182015269214943805320667900,25475914804108372118465889325884158,56520026352544266815098262968410085028616670641868493279144254125874175702380386298728807442831784420621636805376,2525669716493504679048043242242,1043085770374766824987790927244210831018680646809710946547028604257220897823525947882905477891,2198811229291259196762193765124,308310915688428876219196165,302264663042668083249226502,257528946742000473761555207,2416735828444918131146063749896,1043085767703293235309477422596289698680644342964832157568359456518808520043982779088072811279,1862080660191720613992047616784,227305210955793597484278545,2337507670653596743769121792786,29856974723800044570495393638949652,696981374102545643634264981916586035651349,696981374102753636903678039636835883819798,85080733578840224238141605506566136601,3179184781838457049551477842715,1043089252365959596023820553057512620131403906596014205966257402214405520910456309270646301472,10705381384963567911665409075490271447892140834,297428959638095574791594787,2337507670653596706383847400228,37635645818847963882277,1881890116753464543982989550375,70000300925135898080496300331932333830679812663459140616572335766387640837348469059790667410273674024,3179136414621700494063994938153,2228560480287986919146734953259,25962752060549764262578406019605296,2228560484125450226187356775218,37193103907133142901566,573444380892273528935843086708417707295341508231341356835561112022657947170732049714963118413093513667397,270820635972375050818724678,33059303885337755951944,1812555802999316328176967263051,1881890116605854540605524747084,22717774497895048345574445624795981,1128509459002616310584573051652843380636621525213258581,102317246523476110492938757676778194543122105967448,164843419934068822053845279882271531884,14318428809432926833010116161545804322234442612,3763492480381408787072150283125,70000534776891845123545953555440388707408843699796806897063622804270788146713137718407093992161223655,22717170333583424789534391629161449,257527913670236370182448106,162181069650534072436592214287120606189,70000301137011514048700569406790560937217607513715700433022027006063586087792358946863734567243555828,2942277014908922494050164872618723714769686063781241066823479725796294217141724150,70000534776891845123279164963113927195777007609979874036982227088202933018158835703011540146865513469,51227280855356624391753422785709195491252820041523410610299903]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 184047709257902956453257696259809934911408296639337767156897346729802981023512498696541049302361158783509462668875644656293233527848602385588396235609123370979655530076722596784312034401788844363855566006886510925504824532517830107928267335444604347347494465940866952960054826997585266013259645867758973198329767528709439264013277803128549467035756048509109348663934801463508768505304450212888957835210620182287629659022204913644567065531690606024677654024002040360341383016914610579663170195779347577517011928646072633428748521808277589826303586306571839158585698073836726926256549643291760103834165678403942691456460346489323940854981489163573114050854098327068279277986664854285022413011046566320441215210459794476858564856159301378426612495423243042107008338250060107938298768443819152016530511314327893292653483945551032839957374762930217641146934784334935894022032726208124968216648973796287177131477424443158637934222908663035994643751754647492004620776723887446272893300325649308771124858195511913890201374708780228871947909308556961607112367398220147117402070858293335471227534251494456881967525653886422121235447786693496801307491318584245334377115362236719708731746206677468290953214561176077142395130885674761991929042418933952334192848132978030839845136318780784433119325637943079388490287530964882342743599325522110565361105373063193644019784244053996334903038440643801583456708047735329587132354378711344763341210617879977570161445538955435885366410326474971166202169679671329004669868611156211228545139384903682508714089212931654878356038509230798596463978915822077110598153166961169270404793038337306109996333033204518671046283979395263599934320810635141192018490496324804719014746325789853173554018668899682906983415467101045246836638113405445258578703947044461590042229148780557270176365362085348419942935558569293321887833726850070426159660586497169430780723265131771381145196229667292884719874030490224147090038945324889318468465714317666153024765717366994695569244374853433905371592918143138538664510482198953924271923118902160119122077768427611811840448613407662581399549699444316568478373492496958472316879575288508035887324677701580551938653547960156901377809966533616375909709468878024683534609611154154975010741431112420445434039064138666374271739555606543090067787559818040583497100655621284992100037487730072777087983815104840268340349226685579021917052936550416173859973995480355868195286623105879064105001628779691902100405387562069213070196222754974982972589253838027157435216711815643583204742295063595229188908161408749604501797928717931784327394910992904014050810701591775874252777774739212980487408237021863895548469193122618981898824302353313667861718446957329714236044216990852876756698781301162000876324940825781060833762865429162066942757096378137875042116899166793655688890154348369477241212851915365402515475636214680152493175589780291037023927919442399600131157703699078031758946535125382071007333076549225469220792691563967023971628734576018438923488868769408429200014982672985055565414242676012797149299843045564829364649186487783488671942964642607477979692382772774107183250548241883350128)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5709671416650406949516481134643069220587447315,736385646614257417030006212522837657974158294275630113,127329805909483248112982728746361333751200002936823236879152372924123237380361480804705454,696967412583883564673603673563082477544623,24096770406034376672878052190069973,909319564822233763094545066502397210272983,8544958609025499615284199827665649105577533387081148689399766615772433995337769485081932221850840,102283650265,2416744297419774144190507033818,473913090099949039000691931,227305063381841007807866077,24015492136224988880823779756385503,85080734143402544896157597950016791776,3525793483219698919139366249698,1043085770374789071545365398341534234380303955801116903155078623439577192624179540748806333670,3424301603571190787403653639093770963322505335560273835295243400389894,164844068971183393200086307922794784012,20122260003954167528436735651095832,30506011848044368562140501685609753,3424327943697540915531035351860162276633969289349262703306427822548272,1812555802999316328176967263538,31436548934595548849486,3424327943697540900562335582317054588392007494825823291135323016570202,70000300925135898080496300331932333830681218930464177743406286224223319955212682370854465242687022444,1897361963742973407305551517377217594187079797489924134783829571320299764839294330,30992789678531565876379096182629755,270825949499359412725261692,15543189163555104066571099859380132125115948470603355661587797223937281491720651875709,307089590593983898610050430,24015472387221949565587707439228288,958351466736085329887724785577024953984388,33059159596418252711301,1043088755042411900008673232156091286675343717733344703812294868281117101482628431636104947080,31436548886215157982602,2337507670653596726175056700811,304670559425987830271485324,1862084288445315304944275400086,252573441568105699873661650736127026584,84416120135548530826572844014368662937,1043085770678360728730480318618728591493641009068403408873049827619566982787389361073307985306,272039745962226158515561885,3783299521305122723869572933023,127329805953917554529317858675871668028085171573527503034213174550624116909378799571772832,164841553952394958687476948480529540515,57424068480934038069262224054984472641988281764138567866961036628734520481693372825415655732980063024564526851499,22716853391916786698027702912460204,6899417279363313820202424678760996707594808427963266150120039968245693644323913274663409720136511179905508786,151549273994545798777558998181557708213,386670668874528330275494330043187164807085770399065273265702923524374515379370708906748312474055973157949647012177334,257528946742000471879361975,3486222926243858164775181657531,127330231001714909082664589013167290378122575544286537789279757095546896723680125204243905,249905167870109046894199469206601999810,76533563285883895321944695128009082426757829631265377486054867,257528356446190115055904216,1043085770010486745923040594274162705289800898799404396520185366263602423275029651708821054937,297423793973223808626894298,20122586822542685313593388487681500,20609364653030325403781316658079198,4697640674744019165801887271478801848245784948558745985600965046662405868646870290855082788008403485665994209,4697640674744019165801887271478801848245784948558745985600965046662405868646870290855082788008388089549989346,291385805829104797376521700,1043088755042775056567709188802443773732159036034955912532675338591779271330083774381234791917,70000301096261840882503386869714136960941122472173181074461551745535123041140580923131138484282009071,3343402017515050989596057187803814095112376108840393546294199608714742,127329805953917554529317858674666415440064555924244912887865062955415964837345568204793338,11062367537364868563433127172637467987903522303]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2957240777022397421666814177238336677333601533607885311320895809118543323133829255262318140431306894778225880144024446029660653202451411839112118580729562162046090920645034080290739417636793157554700063821292974689621213424510427615089552095386279027821520494473605103943910596390463922375658993503014930433666096077330993526540971724570697538767071427799544362405916238638283554630434841079174825828432102180650942384064163279877083592748431414282058509726690989695076378964384202028296950100640605100243754678317214931452825383541828869237713108432795830624903325724365189076883033162562312113482267166155703250563202781804287933875284065202097384246942524242711714682789824320491589999315095986735086320687701285183923328783423860531527571067160846600713117569527326562723254204586504680052256815653051649941209674859574928173798109023743042275267468651274758985955139419971310538328629210648617234774640238519548859886784243040262124467189171855976708727360497014974670100421894861271915357219235938503097714240199610369284180102745213220466815581093515367068274459958179843191195674742570362683252492013720739107519449418981426557497944767264221622616420537205543274445440901041120103864741304698164916139517939260295933999165308483810551401299971470350512872244774008774320418500930982111566445599288403043816352679612623862556117634460165919996052673562957147775543226484645671629442551601714657058120667703984541807872745347308859834973109081513134379946063155896923128571140871726143804480248606980965148484809857026360028174438206820861331031946148420851971274007167398532733308485560936793529403823722811104812442238204930622830041965688418969952544240799627792310880219670032194780685071250652608517560504608761240546791788573721088272816071162948832203433887476760679051115587283225156869305494719001288185654062001986654072567020303348391890918666672363448459088152791226198985562821081659410141612534122976555118623521295835947364499567907331589058297785423410130962377557974480140471323101453735557525703292122914320913966879276631433165138647092796150788044916167253834668172280102570644157399997058502510986098958884638588825130461528899639616465236185494401968529658520770275195229263638789852064672906417373738584698182679556925716513953246153349127380218009536157624506431053091014410140802723715049133092063802397904689339353777499785959521835078387867180156301570466187138241225027402300792204783577712847393574167052751880638027006971949692482971735172323659190734938334162873604980106617483799896376409983036650243992313785218173473431032051781321468742955028925026818765130958833058756644583961647836097185436296403557164184097099473215405150898124741085925455218372153812216810681841775541372509551798946424172315171715056320232664732313479647016434937571815560266767491015379174439711946510604934903332323673706570578070063640435097988747458544343828435494392923087572519089131967951894225183136025605319647877435333242738448774208747547498130650259240143897890874066019646174810914754289981106974360509)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [573442465178713277075425692319189678740940545478362547070429411419839063264020144198471955814300144051737,8544958609025378183654333536612833719565578482722677991843641231753247158530460629729345566352933,15543189203359076480629621420247365166023505361846303086363758383534072410933046486654,1897361963300668515701858083526289693118103681865192300174497948466603220603447264,1043085770374492606704171898272741307136895149024543969098279346078091358045417616031410497513,8544987157372083999913759549633880761656811046327314090841191786457299298810984981083591652878319,618760336711456043132020362068581539177750814436921906890747455478,205413925193876996577362306165088270367235902154107790683657123003608530805318982789015551]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 413009317080270560591692606651124692916485655653303534720108783459318299532593935787317735755943816210327598624580452083113612099699489997622476183252313133957842511063798669465538572222373891259626138726121241541106950162783635488572788407643899487043412865847037986348329945041045264666620216322108020611981370823153079986264888768099452019844765407517877754783621575165432606412644104667573834460568083285281469553933527564010412089563691669492148801714728474449622294884403036551054446661630273622433033553266561930740289730229838823572943860573400243272856793595860134098433409276705890241161032210315656990705204097676422659816771324677295693522830366000846649623860481848544510571529404278116800021599531791546107480408668565942823993909917548498003932064094876818631947679399327520459756953654087698412032563970667275807329663511777619527748674371746766910703798786772269688384340674423638910810774353128131773973997095328052257567507030307849482451565871650526467100319957805977049742608580466914892424713129412842198332088574668260001143907989295688681744743485895102723274611544622167851216768141415989449117816954843346371777923616657593338168106457532479335900589054668953239389400195369021420604777947050031618853863071770666610564945064778434521252140505026435075755457087581985317371133841887849647348611610124291865784350505401072011987075374825346808386303949730086191771423182606647935881966490949124201241218618847661966452851517346595640304928019873504980454309595983605062049049373348772375131866771256510946275964662345886006598736881029718291588294240525635006030753399711690690117950912795105217345882177997063781686030425845219082787496013607599651762662406079431933854238929157559679862140277278704149123951235721610138958800191967477631533906747006360478627854365792724228325086241626227990467160477891535453105742373623140248789564377974416267095670136148651950410887758796620236369059647036806412337473728883137739228381669795935985021687567231528519919408910986800099988709189975499988689030370197505655773859507089875485246949779085163662737630339635964821792139535936432062802062464965028431160913850766065198993220703839954276158408090817116658750912558633420072217450695910180706774772815646325052329633006054668811832610334432667548006661614615061962323785230576159817711336003009852858545061523275177267286587815049524445954684349628506807109997550100454365190901610540211590427924988742750649777280881739800224549687837463767289041194883104247057056982294838078902515463896881936627223514498608151865061381704634393506311760467861679715720018090969205990395987928183206772896680498333151580467248309519797433982486379343641379168885034844901710167919784853486446337168398293526340219925021992792933950273334303548100282101537841351951196623573604174928971619050210125611875010517994447891498418028777798966113747922584220)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9817716331555491848132410383050773,231611567785726137170636973086705284804456015852684534418460094454644035495987,2228552017807249618943146272820,37783526016212301490230,2337507665930563710560560654392,140910500516138316243015288225541138489,2179001773910124906287098079291,2387033736033464457321937741886,37635303532075701676097,2248670961509706490331322045985120718825543,309522645521220304209160264,31436512846421143693385,20771683421107681580627747781257291,231612120087214952781407053282916370568370455097235718521505040549853577291855,231612120087274190945470616700433949458942519715415097012667849424934127216720,231612120087254444890782762227928089828751831509355304182280246466573943908433,231612120087264317918126689464181019643847175612385200597474047945754035562578,1897366487754640132838623059652316243294156395756989095444623890273449603809355859,305885979562621032960141396,1897361963080257526027423745650554777318066197561309984695160087851806039502432341,309522645737428272843040854,33208012896797813876823,34831578539479455082584,1238086334215693915647080966233,308307963849053923833489498,308310325320560923475388507,305890997725591199973976156,247859458268092163785140317,305890112173789270858410078,259946208121448173377923167,2535609513881066546688106080352,285340291827831633759873121,425564321925098646422988898,127329805909473296788305530139063122002166529827739736249116274329667692308110524860541027,127329805991012641278729211560970288627800812066777743536161859921467669105463059675031652,1257898213499882300444222695525,24015571433298488598595866087041126,10304662518261697237137446837463143,2535607094258377719380438394984,15543189201552917122583102985544693309970290630927381274779631715885434766361533294697,3723869934872273547237672101994,3169263123504034425896656480363,3723877190198438989235613902956,127330170293263171387777494159076338709949466271801800741874424867296871764299264167979117,10385802025136883935279261779667054,10385792179652536075982462998849647,80427462483646074331505243783383099504,10142413177600879592782470374500465,10142413177599551355144972179089522,10304702164991035048625535794325619,10142403264405468647333385704089717,10142413171556249846133802480871542,1043085767703293235309366886793558803657829692607560194313495006293942455492774226117534197879,10385831735697826784416854743263352,84416120105873029470470410794578520185,85080895838114635157125884663571359866,1043085767703293235309366886793558803657898547969136637025454526060254923996022452548574324861,761583212641378567487610871693602986895190145055525045270835845288276819522860694159671353658490155640958,12489898257260267394153936120323303738756769919,7009773984489018319001736334836971758055210176286245282964221540995436414496719485299118576635037771115735168,37635591797640520968321,116070899181343917489236098,15543218856994730194691563274581911142737772688380128523331551565968337695713541269636,1043085770253268493451228542174609556212143934848415768121039777051121798923582180362445334662,8544958609025378183654333536612833719565553956806251483157399276942429438616657232261935652612231,309519988901836724865345704,127329805983601041505930082499152951895639219059214304571819008376735907559112390938142929,127330231001710385512022144451857668244558996757320843654884376669863309214046930236025044,15543189163555104066571100863888073234997017984852701389930251925104544812668319377646,307090920453117391762630907,1383072382911067249377235550958798469638553,70000301124788302998052721275996335190276939910723521756805111243217890518643553858024277011929704858,127329805939121499939542949369825818255508886721000143206293042620137065232039738583493019,2347382170106660546207715633564,573442465178713277075425692319189678740915858691226329600698051454468653053220984465579732742351955896733,2047307551474239027591173102341378832378270,1531978384373826844377329496847960143186410776723713630910314495348643269143396832440814086561,127330170293307498488677385344521061808184442086542956149392403660545304337213226358876588,298637885547795384210631090,10884005153190320713434165346983912170620529077,127329805983589279163308086600074833488352398264919367536775798147011538502509927353756087,15543233678376851976047057392465388346744835397108819628877785802475596584645731232185,76734430544409790058003468433990717315016251138179983305025979,4468072241212074429,15543189207882204966462285303980606767925599780709005736498976304855500920571200219586,15543189204266573358199604017743440360751099066497130997036915619405296743908090259911,6991157225918630265376080173544762665280680568552604647578395045928777266845885140872700971530770397935905254,309522645413041554175535592,957902893807093658378844578335134820460116841235524075,18175218016317213327553280978233837,34791782735845127615855831016568826756712195182019148745749373341645680116387775908116984034931974010149305359361149882018303]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 142859022355416902021354420596336266478251667951722975546807475134984006412344804154164134108650710385604149469893943591918854842836588681953036865693447136687613305244608413098640298962884770934262824537245334089877840809411330166805304622563413736519657951680585281928682135608520157093719168185809456013701669689033459248573934475197194987837661312795344871740211290811057159108724100969896162548711045106035191872078990683130083511114682432004653868516630889164270211640212203027930448955727881964090451849467714486172843548166451681101840741399918893010937609674428159773360519268112898163826863112030413327061103642060604640894105664619246306922247348912926416761019046180508245345297621155708938128077495750861171423395861786556537798107873868625021575922247458620907333746677311785679445096325973185837517987532233458385777666506371982069889818213496633515136468684828801048870227981709378778251606019364719983904320334362875039673283211355660442288601144379727114938975377914242816453064851288457262860477903903776187448381789823007267813476244318115280303942349700541204022230619476846820670227047256230920152567778631449579020106616891793304311331642570432362046709739069324968380319899852429513351842039167067075993092545800904437644593790753409669787571671155137446336480720109928532921969011964599985702892969290771752498195087723584801779008718822928785987477455459372780061863531648197110872969735178069313947759680585070777925779143416482417232820719794059285937206470914861208691836894967166433531377209242583323236686940186554205753534684668900120369810146433095840124896623816180179943598430744792164452848489503623382720179239962174089752915347585785674019068917120996948832489887259020615073053706091508895864209441329733155914755990278806080976397144542957490562334136331850070050106666094374388584146671463178445419915533153079114140135674823904568565015427930846891676613342618700555009186528456594112438490583771234724137714391047004792361248375916959922070946489653149934231561474999507042060657866531037843223974327520135736161980636583188394460039721030324391700909877263979993052880828287694649088136048458774168815788568470574037607273476659662506500586061729142448780321749352899489202341624596971569594774667339751325319592581025573754254923503415411101420375791053942703095876730584898333724824711762166403720582632534157841162682887065561932318220466215157374035299649413363978050493963049107587391919209658208814793621893938484153431646384777208638155786860614275583164000690811712884401254580142695662243949012256639037351123974306457681973526512462477093965399494251986348860804332393573772227737591516143067652625241824635029534142673715580781007211872924018927354448128672831705489831941918865583614203309893463330132558891181794774802648046793202245264671503536777539722005118651862751404985083983779726189829783050515894148522769689635359722820904891381914880205181296321586792475377245409659922957947393270456329139659944209266905714045342185281378609735949022869920832950902737964502837483384852148540485706718077490583384373258058469857477302632085472097426450952128397622319002149850380394736808109102093538334229940)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29856974733472189105285962174605887,286550102550648480237824629,2476177510334555939558418131574,309519988901836724861184631,308312391463996776758848120,35420342837857370811002,264781763735840319162919559,231611567192600728073285517983179401557969347991824143991576771159650122804076,15543189207887174628241048549117110759577475876857031244521143515932185008405815962478,19797979183146072394007623774645103,70000300925135898080496300331932333830678205406643839062585211359188067930328868507578040744849648499,1328613910220363751044945446242529485597556,10385831787687245000189298854505336,1043088257719486768309457269268227003814087025075451019435880239214263981189646428543183170431,309522350427358332196891521,1897365583128592480416753317322010847912556548733278813903345720981009767385213831,15543218856994840622633111923602510099196944541019103858512797297052236536315319888831,1043087760396294827205339386967973148441212159538036297411544853107771602451451451902532725759]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1033778773571028134076539338546220631651825043456497665989638450754521790450229459089500514885925174181430947446208010815242548854794128916700837440696235432217534458440715721567102595975934173637598513833500324911661909811742010937482804726702720782084620592995566108164913422244729518656421305793960072948778491518454762602634986660473497744028723925034430167495530371496471559429770599180149321653716776036605518957110314615809736312824088196003298037176999161711249061526903130155407550768855837283539801148917403803379874546418356807516344708314695236997604693563321749790172702395117497569032527388427024146101237336330687284579856617399969661400532631722801070367789500547537011355359069479192704655715727367080088996154580630027533428362574470391199056098359890914689734809606181036215927206243758641270113380920121896968470335039973308296982757845397303821180578078951544818381903998804169569454902352931250988112583699985198747593511800091416731209060799582136121742681983247587703147921918531774903880108238638318765684911617268505169385573456996476200536493206698671260983495254798013935592054007807400205674078343962091472351045017678007655919285381144525191395887894929648091243867135569284736982180057164458926849259427452744992346378528259243096927350075348883807203712137775439641858147925760164066151521016186314996194169919820594949300498732741742343755906466817632786384972651621324133877260708621143871958058724857782137744870669360983231842071118248223251337529285630450873057519122379252417978154046814322723270515973514573553653043432655424091006053828027814776459885144370984843424909842086132889227886826356312462407837323975778642517223446999364241836030845103018051065439675274200650520799148438399698233918735096756211407052750529804332737879684744510506228682688633184022796681157724363950413431322006928333174948895858054896075309540521762275713840174123445605148043652832194327922886428989410629356365630456727313615729530538645645017571788959158554340464458928448846200075070618677485982784902007591249944226530795692984996499914736425634476758906193900738691289236595041259493143928736810568447276889741956777640679071109027750583305707641442872902130845434988118928279249436258816161583647034123520795543301203201137167898718407198556176303135690027353285792881677196687254835042733139609439789641839284188002322263994804589307864208253055658298487531800220238741774452422381190150217334817670012463167832336107415440930151765146691169285405967287400782136373708841538703820183313718872825683924813561164291221903189798169498337726486652848938166057541264820078254428891090519347818202197360245889843303404865678369463135449720072707915897164687029493399772019703430737507109755706931259179364493772819197072410941198692006482691639654346108387960726013505589299626261481255964084004645564612576464696126364905449701381769453)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [84415795448678549124482317057082797121,3109852884902137712962876288066,291384920349360462299770013,28272896385815518563633486081931079291744305174710684267422128540084022476,127330231001709480555202919535556801017759188412541236865970577265205691592215376956435661,20771683421097941411460480946449616,20446778557612594255219891671805138,249913362983719222503246424401524436181,1709766039860482061696417324677295856561367,3723878398533872721526152506585,303474179122051077823409370,295011107998866309462502619,2436553755900015493231129636061,307100955878227854523051231,276871759909884330202279137,3525793483662492838916586089700,167502200929530090801243688399400021222,70455412472758985807693058785398697191,24502408619624691962260516243975402,24339485793635942417332289520446700,229721734231295559160278253,8544958609025378183654333536612833719564646578751313284307167425622529219356825439141691589274864,2525695110135119783458046684401,2386991415660009813745762217202,1143500081296681268200734430683144867527111684697959669,76738991535514013483660504173482779030890542286363689079385335,127329805902042698551000203126111866741199833769617798457593864424611552516501520117607673,3783299521305122776650426035454,24339961177118580614634365438307583,33507798548936882687172607150042374,127330109584901002570381529588118776022626008301615159177711723168023616618716127275461896,15543189163555104066571099859380123143822521035588793424364338470425692448155790486797,20121408169417104126361673997266191,1043085770860315457947262803963341987155744276172221333201888049160573925477768480311865191706,8544983081309380983407861274405616028332941906452788194671052693485313059161016276178071192546587,1043088755042649045826154940723341800333611072564993009037714329222924179311865109101782445340,222469359995293901565766941,2297888753102746234881818406174,252573441607618231214372233678394141983,70000300925135898080496300331932333830681218930464177742692733158596663832745290472912963882772802848,696981372398872730349841765408486441135395,2228553225847589487036609441060,127330170330367304836128440844602039343767479919285773314230273064247877637819819736640806,25475964284228668315058909844974887,37192959791947214531881,304675872952972190299073834,276876482852898320895094059,493710830157302621888780393824128642845766540707684021523776154931,2416744297419774144186211937588,2386991415807835992105169661237,463012055880042633749284970237215416554427765898240625065615612866688755750637979203356947407167453773231063725976887,56520026352544266815098262968410085028616670641875076301783370411562350943205127346762519808661178805533880298809,19798008898543603658979932391255355,3723878398533872699523302993212,309522350157098365767036221,309522350373271147880820031,10304702164991035066639934303808832,20528274684314352480884928457846082,29856974723799011120373950611500355,168167626293144642125350187736642235717,170160981320802880477821166983538060618,276877220794718876200480075,297423793991242609478184268,1043088257719323724903308511396563381456699676080755790536610497720468772707318710310982856018,15543241093599875668766137676109084021496747591987951577229935883245545004693894147422,1043089252366004026712176107888057777477699033221350043697220723956334584402174560444563271011,11419293828650995014308597899972223746239147368,3249065250483891680105950136432078808610593005989191456576831518190955,2525689059306906772081513803185,1393966069733825599658112365022727877471673,15543241089070563164283564501155554462466449920128190893778079953375352924831197638140,295005647204108173386591741,20771713123203782509239070798851582,2436495720228595432262971633151]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2102367197722064186825700424472176551336640592300073977709161707490532557089503681965450937404329603173072722503251311278901714614806585567156626291655283736888650198200465134336138591556755205225023089503780628079230280296941978212683006075837642404930599903367086430711086348282857758399541279911413546669037658822385069573724596763018113035368958165904906841879704762083915113505974755655294560680574727284484519308651849398389934284997786180378369529908107145691439649014667288243312083415196977031873734281778741783620665248438255651132481351955830194561199151131184838947354753215085490549436260568635180291703480999371350165625568626861237839958813445172276412292826976821692300983749171887695699083685197993086122439056155883629987063370556539384717363141434219687340432370281182251898428747330376620829395918863621663636644352371925602236981273131225106669106616161066598513132991801264448867576752366282152641785985668187582279394435449037404520340864055406392973354604555120843127867327434630490546381659407424026862590748220726433313040255869773641207387605017094397567212679751041464487524250473413310562642201398293053196819755941023406235412200802042060766753090127463956723619823754618561496760943630283205190223992019098691550675010311072758384318035110573948371987864840471252290386158099003080761064796127014806534199052076802834965829927215476486697132125327300490908204917538855626087731750763999293086348594458567647250735172471185625472036604635958041094341139237779744778691190400047873215046609628028784046041587328444194890046661861971163513313151409609848465312912248947288659575265104384251366662831189257232134246336561464080541035980604997538490858989302998999199833302371097651496024843984350932828882590012154656319659122881458557578536824073998368528689943863812296548204284807854673919089410977437404243282469406505440778945560452953669339299015566729505578550355090347672083434308035201373258033653450290128731030711919222024123544494374676759970407246230508283670105385229358100117036619581114571660601034464244276323384707148090171831527179275039013917631290912874851310342089570881943979662329172907422545620377853216430500887433513084660978217119133604355274580839214359856787552843242208324845870787293145592242872692279525198929171757459676864037136915938038601178315062202931649330944314619872072805758366557357688622677797132017097949449966805988586006424314146085994050216031311053185619135192198232106857850546637042203894253653095212507002845264670110780985221691640960136085569430784156772723692600435005640357936319317330012718715771811275204642614591808163895692047060301198221956210535795648680386275717324695860964355969025206865359126402964811472321172116577484358598991441097559998715427240468574214988560106775750667531940965377276110060540755565970545343012811474419760312357263741260759264935220068398853610277322919368168009534405800878649006162025222356023466495744870611900557767053866302251368638942453035630306859148928585726708518726077824935668093301417496905397614792749163048929171985830720950171324168794460650909244164060897180837314785872660079488216645030925347942037624298)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [207956492793932798521290325,1043089252365937363942687055754440382416246379529055273272743603921316672819558432186896952922,30506011840789042324550737940229723,425574947808184233476796007,15543241089074096912336306215881467473343583347834596163140496149356571243834405498542,309522645683385077314596588,2535609513880724191750686420778,309522645467177119419150172,379619974628471217819823965,231612340943076657716685004549556292012400292472807437975774587552945165774758,15543241089075863759401084600211050770844326309916538095278335887858014506414437773302,8544987155382669600371049792811195982024339825367354999709688535831133536802952066516120981417983]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 85009430881808231046783503181708817991899370107612905467535437433825888262450848635964477275642778188242373907016828361381431878459570850265424421287850422968207936490544527138221883674980568213548895013330196479354327661848271511664377522932394942728940426415098001824585651635711331380606193280241999802802464655300295129223053911885295914987114846457517171780214528461438929103787293443480342715426512415867206951725908305693007025405761726680669482406802087247856796858951673905627124970964020563725508001785936029391900769148331277332335080789251716641251544175520288614230517210124549150189534269787522503659338043725002666155032488452543311424876599029155329846370404695215218889171189913967718277519077653134264623597174973866412656263330227325557960007275369608705950814704032327747406437921393788273215720633474753973155286434470445457044093779590443812382939118034071536871392697217713426561893741944871757972244628422606046028302069562497938218708921693720933522033429070953330380794627098812700999976585671194277847146299073419184822262868833666838581151656259348778693683250335506343556333198563799797869554376079456530730335630808750001952084073838477292674115045566434368620083332299249316839758838280021373248000378531057126209142620928693056283278935231764266593747293351941228903933280548614309765749493845845573525007797143137253022118659176748372532728174290385655498911312041388969788538949267096347761438217167393418493264240506845581792694811104350204079480755814342579906476353996466918036041975302849088387874629108667666369045830265574040325129995636031529801511326763261426091426470762966618591333811687577488182813366308236213055809305790500146968284545092387897442818984381960513262180214319098094936685801878072265368862151445237760290770639100433487582124814190338522801853103871859565348864829861102793770813625209613071090052189453883100814819578302354558710833245217694173263388899208035317362006366947839504837217199789118073996207572746059596225740665254682278356662331742334028236975203030921313777777498174497684488591091109432559493531537865135390464314134787961022467257646736912486155332612067740939641425238276268714571135509410522564206170416759498442692754155297606221589364773557706622443262314302757348408276473215858131911266855085910153491535336203088532409772272371956612720508092547834898605045774963020258102791621064650962476542433916483076564786153126084261742713993963298708560461810960330363381144654700459523619427293360591196869364189299056398463770492715992279132246322216374377534262620571380562364836194141383558047616039752427873133051057526922263168198479425036401413401776170483776922553959754010923080690521102170660316921903693690693725654902225702444767219354572191818487800582559858013876526169608618259164588131136033689944947093681954561541571621367175058679061881101684332252253570728330)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1897368297006344505290848785306597867057876306001583862055858957533463770882322443,231612340943076657716685004549556292012400293365996038854645592076692384329742,159525858289834770615742976080982880272,1897368297006344559593302694977364258096300573206869636228954946677953128863576116,11240925972041542411127310253633458757111689275,152214456206952561939174475619861999680,24014927625896258540359340074905666,3964521552159047291668873282650443822588803705060327738411344055775012403516476128368359750977750995886169634023726592069,266054868217115424448867716636719706572681195650194014075481449010161394521832941843101550318942987313543501191249617081057095751,1897368297006344505290848785306597867057876306666522378501975320712150457043071077,64939404745810304398508561964710351129590465920645191051489856665946504884243511202838361085908606437446299889769,10385831803403870842890248682516645,308310325320554328553402721,1897368297006344505290848785306597867057876306000691267673452941223092705544843716,37189807122657830154693,1419779519150192592219684868990443572500601428734737789222724750465401576533510661874786908250268929631927303453211687821013328802303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1399068818469930085570593393747654949790560488992882235771819704233200593079882717026152690746261337531173955410725388006986230479302492973785157383631392042895017726287101894078214741892438226439685862901819755644235113286049601096326406839369037827504645529434498056424166406582740338294373004224455475756120103990721617036489279420940857732913806421141304086895765408074446458100718237138008131481968244500577193562275491680028657310734201985279865204982950064841231174656035547419186597439824362270129468916303787470001325275775732966676389960563828990096811933408123871575469395222532577705286834637362015684671856171509369509530175095707840378698626418570825613896214220597353989189310188416230931193888581381092165164716453426513418254963505145062831499208542261643965717062507362097622995120843180724831470377297564810583394253147641312797888196202510415202927544411584070564169374098643171990099174426104055437826979514494247570691076318254904969967459531073462691293324194249538927175058085913251393704846010990541619881469936967000473639906728462796719209614088325238588928165127669221007966386245126477994961189909333158503714849000857285087724103590108646902200050402774326388658091325413780141337660213711908386187253895115421582578148370920079593480716776972531547880570441583162194712095310583541938554345359184864334464912114612676799906177907788545966052243216087819505112993803291778477655029488067902869984170588208309103043872804967799907291768860703288078080126781948299235491819562364379924611091443817191811838298500070194344291482869906401677039828365871297384610417579368963435391938767177043404049901057029752092210708136153324659095107182527450985257956392088423439867132763356645035436221909544220379580988585047335476178637997681998586642614335222586174823667353663446370283048131226961317029542199071123008833951283045985792177950207503401873038014246886866296430863358410228323617698607081084735445345502708302200359328874266300214066382671705298606629263453910573466470893836769430036842522812604416373339166879382238957062180781188675868608924411545342993786510753876745800676045677396984631412233752389088733556332280690851855935008768812789955710534825515723835268267322904397550658773310440872919976022467851793359598501808859882789724944167684182494305617379076626104900803092887545751693884391035765134715195363496125850056276035268369410451664917987527243737021206936945827676695786266714528504581416952299602378421877780875641370565106961727647546736631962934181583492305776772398180105810081351077517995920186689933387814337458830881829251534123380463326618005172931270221866842979089308169910208215342864796841488310356337073873842879038778343207824839694153878450872493027417544845012781109829164772661043997248858060363195892778477732717100201491040680392050511057330914416)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [231612340943157288243511814612621809943588416259849935724484873843863943328269,37783526051396674105871,127330048876495405645297241804571373286885311377429900398306841434373844115953584545149466,15543241092695249971599604899362435701116194856922030741013662904755569083048090612308,5709649629272704921242667169936237985821766243,19797969280834093634738913020621456,8544987157869406836098136318863610419308022453725226871402884335512067776578942967391117422408372,15543241093599875668766137676109084021496569137025702495629664858773420341027201102615,21156363475811847760201003009338378292060015053888363173327235007051241433490118021679301525630513528368589222766301032526672,8544987155379390953843223654754516559201463798295962271066306442653032723859196784319988513944561,9880080907118792762113891236473451785899423045568910988644895961372653950340429486354780440540156,1043089252669605360146047355699778062675149513279680085386180045310925523997388636562150863870,8544979008233532174323931082861660058429260888478082784435700012578415594326991353708337624462335]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7596334342209836170956195523672742728391663485360563310550483863816273872570886656595572860379537816903526490572383538680590131822340126361503119972983864516966149179089347856421985510338099480289965490743953827947698573565631716040952108374711010903735792786767503799196248018676545954728993303450469083649298628668438676860845705533066855406771559613232602373711263718731968301968882784695450553209089810929757902381599767905270433308800418405540260470381232911300283503681554099743738827866645950612508748676878615096742702083878629508427668734049441814261859693512439476334507063756088462522762287947746607177713186600600143887527353654034013681015283193416834188931894274806364069669847819250468652745539972836559431609675200889094236638066479763665489885011807918188154700848421507730045007735737688958152223362541061638821010369582616739029721243360723608012838385472062323633763940242790764489115450164038044662329870302201611964426943965331706167084965925263739493605488011167463494117365609804628161352147273022410542014512572688745130784787389828856812812759447973747078590767690890212461225298190431466381574237460331071334442836802210000049639828560283000092309026453493272871868440530998589991306299068770555144665758410094047264227767890374239989785147929968455436500662634537739788081220461704440266776246906161030115412580683090465747321233448827025693999323431237780241817736459033653499106961840979809613958142308673283221198790200864547541120703438361560409879449246122635919830226487582913063760274827365486887406569900891489265706884598337955892572501947582478108265226743362988859569702919592270143174553017963013252242997946700510466867811514245795807217474921035154159552947695572272104983900375949776028257097965750330882923433960774050966661729618671192333995056685640333232780253326723844085400377410472511241492188380689397052316644325711715948793191762479577937846071628255007685187483870617919576750380743338003551847746680031134541267991790081962047868904750374878402218383634399117601525662817867912215256958226406833844332595993773636393461117046661064835569106065145699963512733314166704770885282896711296043610629669601790789066964844831828351569588201640846787344904222462206542803045689985920205189066745940905183252022867787893522866543718913221508419466511568212564456277442036510290717915126399447195715127512573982346308819674532025731995812703369369383306423136525939773352159741698674935363726756065678019667375571126747174362845828636260207546793154076795563873457926842398631367673706554118968987752004436817042502252549061185785637930406705311664866838451463751543113842603071532360717265589966517503277964898265114764986821197815740082180990816814737917481497014253553766498683938069574788907991103969394128759120022605099880176243981405917168)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1065671462589152694146249770620076824240786870096934164,29856974723799454148540266781783319,197400175209253154515704488907918062880,231612340943076657716685004549556292012400292473391752928314998663427853858098,85080734143412216007620714575462937996,1043087760396294826302922302555598298173271416515617129328547493787612477501110159993167721873,231612340943076657716685004549556292012401622918510377428945222666908685252059,231612340943076657716685004549556292012400292472807437975774587546345143023069,315254382336945557041771398968043126740421244113630915745280016030063357908056387431381402666905988073708683023824363,70000534793192111762924499986028649276062542276773519698657822344579441226113535130605205234018891263]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 53708668204420432543429734237651244510937749144878931976527031622081799069554932484096483807783981849685753406926694151164379125027647758357453895266166264592721320644347017262126944289016435527349519860045983209325253750715812541931692406130400988937449246944139584832750654022553733271525122688067378832343007489262525028275135326210342745380248554988213989976433307199365275880242448775650528778063859709498378768399073561490799067141884250026994514883867635126067113882141113853728311504039745744604989167075620866000196271444785078613277300965060281808295614097959851154035207539779511502391401314974855428706793254740427648580208302567645102571166641220652153628691142521021886867944290300550966523334183775899045932152801762623181158250497309817926864675843902468658095475878794359277706777479546205913311519634403397270466521458976479875910884436737620931710102676147700775122557243998893312808911445201559690385352374864575260621203146565302775694259615989281483766842626789057842780017424857121738574433451034785894385104400426909635008744036287227792845768776890264631369866387035461665376633859043961696553684150311049630266196214444537039489051027559051656121301043493982650562542137897420782160732293479324739391361911432472245919216708203734354329100107681277928013986071295895887213640873792537617385145395519313551478868785874551185875677315778152601784854491209251113488835182335254586016638342185265431808579459475771918289112922282802397153707764697777145319924122573497600165701346296744823200616944972736207010934449345997780509659783367129348137520036949870108303694673134853134336549332635722494657626241592243765187479996800866456329574708816526312263709056668745735388710014481728262379272404602140469687992349179954876156162593214031446401512408322746771220053684968642941633460583198263920903564594764197608088835222944235251712093295925452596151812321303344736964743021108610579910308250777868080117544546487931077355973305536116151148279505141698182115846582571837281237021280280074951043838910393158906790742128922163181537473760671016911454064938818071020109531539800444190876539302651099415716860103255891131849105344067021185080631551357009631574214064027490990180364411534484452825602862122133709981892677783293694849011685133309174633074311240269624474773116678877844303921972343916766035565372135292310635959846568778904786378501375357526594440532810775573516051232732446912301190856276420093162936359043164712470270508184943093198989846845773410957299753555428567775239771490985527157681661496408381929815433264586081381110123429526267235455441155950507615092378850982990089394317397039453097655216840546633203772531604696489383013708857011605958849236763131579234717369878620996105996945922111222612379998465734862384644466514223169587342777169523444055233026732850294303975284752425854042409716638105296596624)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1742394604990721202857968245368276875425326,28272990837777912318931274969428258302294957577247001706027171331340973636,2139352630262322930508833764935,299846662568260596524955209,8544958609025378183654333536612833719565504875040384056859147572406410149666560382738741150561870,1897361964405608520647026957708845513176496995305811829858598108874524225327543887,1897361958441785164376354963303236226953238457772034971320597745403462349579302486,696982703249649497591336151901919766656599,3723878399419406447471489758808,253901431413351854534932079,309518217960358054099695286,2505867516734332337680407639741,2535607091896960275367265744575,766335836433808616182557345210467535183934344572712660,84415795537810231953065727845861963477,87771980290527378843630306196631170118515488993072871689531151628727513099690479584684397984457111263,127330170293292119851825554287316393306664802299531958566953557198823516576970869463529349,3723869934872201469844639758292,28272896385815518563633486081886477800016798225488159660241717853552588757,127330231038770186558702799994982861760777851909052408028191091093138678745017205644015579,15543226267688110597911804120395792979327219514490928626090035361010395971932933535709,1611746120192013065076491837621997260290015,127330109584893760926277920718015538313300871506434086713941158300604842770655314677315583]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 19050662455067847825705215645636292378910255939784306609134039204979331563513415019202597730766512639456261478330717503378072097325251469161798295142991089061681600800583357247273956260336875700284461842080552734021377949473012048410637315959256008312693235362946384575885604711060105030884031553259124526339170969665475293497321792734476905346922639827802896928669167191339523688645406012658326496590974352679503004196066916853908993124043174641664156239081782227020313270381850711123919606165908336626505920349298063839717481277941265704199042627673131519248731485037901396131386381112930572758710601603765060544974872398011315310850157322915145735901892480973476706800805465227846699790121063300910147437995541437012946144426591319345438055066333743771718105515977146227254645127830733916258212244049073021214571213845598946929538689057852101452232807447420723979582136217720005310691716567585801115666835798141816085873382007471887857644893669131217104125760770838564888025610300711647787052273716128439210236299887503743892714784070373877318675792989344316350229797957688677892144417417705996372525501581728612252455536616360245585954028827785909712240001638755865499969095633353613919028076725301950325481928405714198831130345901928777816740695969695072430286881027244574880006180721067612953338570727636876747169375981044919166635887943074060911297502358540330621530175090197978893853660918912927981983150370869185601436063133151038664596834745252568051339602254317155650042740276995693557315224773327393027663343619829888268589875259402764914969298014264230752685381456157607384139145705489060126620518903873136422850890493410952789646354582360099299630636553608487844409839554839604256694308046966592847850468154373016456387697135589581872586120050968416790474710363809799740767478023941285980941243018367252216845646945268856238899914229750766142519379829260985053743916377584149726834166994138290394643801170688137693089770237611135130382032214099668943198435181155396516285793363863265051333902185769998402995038109076770945167751898409725002871655395878740945025017909442203527797751269354510145402109130613602504307415585973548118467641452684567243783432300919427572515423096866950102799542408050608025544079935124089990255461054061785364618899442742929481182507394637967563317125946765895707123314662671232427024666638362877569688047309674285987724873611948805677914378781834253747673151060150614098305898839482375280340434318931731735770313346255397580857862937664780296154961055817860121525182785742838336097060854127758564108265504898760296915045970979993407681325584723877994288583069366054966498015068081401133700933242628193919725448832652315956987042268616353452426480062774323875310737542467872118674353339260443001923267747197073616456905640703938868633919249594426685957509618502514233203054288262042158949567591792272764128976999022702490773359151202767457924142258113004422226820761)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8544958633397191798143072298041000347652407955217051168389159043694845356889041088504593547999284,25962682755250377431154673724078199,1043085767703293235309366886793558803657907529629233147819489238272287249859025327294551898233,212686865177167964631703080961911339130,212686865038518680231740483573186869371,28272896385815518563633486081708022837767716625217135188117060786882295932,3451281297096620918412290781458497551117739031398530437647631548397693,1897366487754289646949530063955362893178937443048763842413537455951694072709593218,3451281297096620918412290781458497551117877687936928111865750575069320,1897361962527672924861314939351556699413450298808237892232268327443603202459515017,1897361958441785164376355110443763891662331621886316801889229904712673485378238602,33650104151658129176715,275659882268902548737276044,290170534095326230542203021,1897361958441785164376355110443763891662364298963481347114322895588801988275419278,1897361963853414889712006252251663773223368626478679467991713010122423798330243215,231611567853126003838513572574103662543650007672668864580872122646713531840656,231612120087214952781407053282916370541140553771876669869836369709577339353233,231612120087274190945470616700433949431712618390056048360999178584657889278098,231611567192600728073285517981352033818678132188377964592575352654988007389331,231612120087264317918126689464181019616617274287026151945805377105477797623956,2912634240064169548021730700456499610359248947706837082429377108424641772844628122,2971919789753675440078599044780947819180123179855645051217579391436693295220275355,3031205339443181332135467389105396028000997412004453020005781674448744817595922588,307085753671212168977496225,15543218856994730194691563274581911141275780352949205249861458572475179203251059603618,160191284663678515975019023016824060067,1897361963300668515701858083526287866062640159637189521477372386827208898494019749,359164674671499327886983016677090297213096443332671028664975552465367946377382,15543189203363162368390106380223383551288589615227719225786197526699532489511175927975,1897361963853306989040865510736892353207672960116678538901189440869024169748019370,35418919665189675907243,696969406425897053925368457537443566368943,19797454239743702809986264134236337,24339485793635942417332294083852467,676484942584834843560889721219520619406771403582556187644797677419000574933065831009266802102413791443136,1897367392379986813482306810621644763791303099582484954102343301007090431604766958,127329805627843412513350450048041846149637413648351145675184648292998538436706839646320879,2905223546352981311514622157415943584256639693281144667061033573085529383302543600,2942277014908922494050164872618723714769686088374149647553659999968061584787323121,2882991465219416601993296528294275505948811856225341678765457716956010062411675890,3001562564598428386107033216943171923590560320522957616341862282980113107162970355,2971919789753675440078599044780947819180123204448553631947761141474087345975146741,3023794645731993095628358846064840001898388160237541154375009568776198501407078646,2934866321197734257543056329578167688667076812014329201192706144258121217843607799,2971919789753675440078599044780947819180123207107334181685332571140653419328387320,2912634240064169548021730700456499610359248974958526212897130288128601896952740090,127329805627843412513350450048041846149638875328416216237830777171778656875789020792240379,1043085767703293235309366886793558803657841666689894994356840661890448804404439315979256117500,3023794645731993095628358846064840001898388174196787830016568570903181718727899390,96247576849061550050573752326711952909259020513222230108901039160853100055680874438066073480742254848,127329805627843412513350450048041846149638875863710338211029340851160391321394091475810561,15543189163555104066571099859380108172564186870591887328695179836343921844742983203074,1897361958441785164376354963303235860908725106635667564012773040387931758715025668,127329805627843412513350450048041846149637413648313030062162087287718727486499499167496453,855685300840944619018766642436153779059473898472442051143093449828544484191365328403996646322153622288646,1043085767703293235309366886793558803657904530626312102091990030288282261216606567139470424328,1043085767703293235309366886793558803657859633296727007719627864769921585975386020094982174985,127329805627843412513350450048041846149638874213286393525403127379884356292194179817584906,842214023359779519067678793794066980907569388179109637465825236015950901963313927316064152498584175982862,8544958609025378183654333536612833719565578482722677947106037887923625490073674241475310848522511,127329805627843412513350450048041846149633028697386133382795013407343244826674503757216016,1043085767703293235309366886793558803657862624625024781563657691466614800477098366127385295121,10714353062808517925247840111893453383607847777474715782413470656748936489058231517771597429553426,127330109584903716778756853832396077764455430590707120988257959760790935683484859973450004,1897365583128592480416753317325004003042742884926759639042872940336073865205594391,249913362270612562563849539568848877848,30830530399284500837718460707813657,252573928623278292400632431446867753243,147223221166460401182059716551318348783899376918714676729510832487169918222291303954069790,1897367392379986813482306810621644763791303092270432298948679124151817494883744031,1043085767703293235309366886793558803657841668883396460882977886127782874514388645085166057760,24339961217017412576773608484190497,127329805627843412513350450048041846149646549594859873551787919074817650619837937408227643,2601385104194263614723171892753146514049659253518503827021496872648765331127351612,127329805627843412513350450048041846149637414094491290174364622498953938359760649540548925,1043085767703293235309366886793558803657907529629054605744953981483231789876794935030018128224,1897361962086230764715810400715340182836482100350574202501294405959360498793134474,24042424903251839037792717451904349705560693282145638713090651146946614965850537408908,3109834742898240070094595471758,10385792149422749001145461331376532,8544958609025378183654333536612833719565553944824858964021383908109789233227253357145966351530412,231611567462206777164829295550700880692867464768905572776067972521191701166537,842214023359779519067678793794066980907569388179109637468383176140721399407206612214077146784148554201546,245252951054120384636087392799660194252,1043085769645991772119523496676296984747306347098409402012254924107870196006380325594970667486,231611567192600728073285517981352123086993139786729273217990881678547347257829,1897367392932881467199124307847929849609216743348529200966183720413719771158100465,15543233678376851976047057392465373377679378174339283510408635785465854535516145269234,37340443892466804996596,25962752021863400093065534578932213,44495488342197388930871589239190111097757036243544161327164388745861579330208536893212583156470312167765919447551]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 877004296152069637230515463085400792512394373193332009894711694384115332326341245020073139803925249345999203837916455998970025520424698652171220420948176202516224270994488397127660852167502918675362048612748902455967871799914552963694003749483326832753337488691719328691754747125077484225164571708205165078524534791191037007633239269208367008773695121700875789052280863973114756857403769483138764140678083462413655719247275686471751820188756346267204138971523340995715553769920829375510353435840052776445380019474838109198430285377701426123499145473529646786203527562938489808365935455044806310518069806652964437281517459584377309392554815997968500832416380684460594328642086654578788518097502504989381812375063161293422010927851689886271531500161112340074521365635928392461832651941533158913569008434048415648185318087397602376623644491301000458052796274397581955952796823419380109343606708691196276227791409196318671777266944143703689640693088951739154229518074986064561852855288664871862717926202755501762931622491122327694624701223253412953059999364164016695229250022993797989056022505015801473145204693997808103533360946069137546814711681597658681864647541557531537332322186908807193076801408172255966840245435796302462215612422320472262281527937013861710571793521608207370548362771401216406667894074227650121730467452174085005375795120879689947823128735746522319716096197264436349666788216969212685689298467968889470375868034775387361871057028752055153513989311055976368816384605018300835523070972953914489133072659908980341627277833931974408046663499501986867236498813149533612436672827233249760758729246672313491711942673203097632388392126338532250074450491014148040666322428738372666538977428011234206402591975720533652042398729043644598936947896831965372884998284289452233313890102972204340873097901926330147862153245050652016237067802199501178008249777955569495973842399491576659090435707496246252508393694649458857554826827697480059559216370484336163136719337079918864352536062497463079756058362466824586471718454065536046680407974587761996384772196795716422456774093212245381477602524396605407779108609261663069125528071961877768227042991557424141023855067017503421922968660401015167317097186611901473051793387874220471424668206707830658041455836549922613839357064257309798499117259036333544537086081932064138824599806171157529950289538299577232396176832270952085814825270632800261033039476574599030169958817948266685943906799968478272249564632975454569885093528512575462249292354066611512352019720642991292244012477106871563558185727525916189173576351809666960161307752946870847217809564038377171783820849307664397367609874164452931682226517220509060163651472834768991094581350585396510815374553562354877942676871165815543401056780561596738337179651993741557417700815456007567417288299316226379684358343868897446848105880940027304746607177220324748233809498395087775073933774442130834490858014193163652605961608419735061864347848639889367721860160854419414233436723046633948697856346566637563495113280052466450368345200882032322274786600890428909375702819468390463095803648779217948237802247133793320309378657371907385926035885270129033246001569923601715535567885438929511501354136976432976209213632624648551124537531976045039133)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1897367392379986813482306810603683273642502214557887346730579550436499304431434246,1043088755346368916885493625729031216567140608485856947794391300457930141090325190422454647323,309522350427393520863951395,15543233682906165141054906332794080098193358809957736148899245387479462653542169262631,1897367392379986813482306810603683273553217555361717950005095974031209662237325865,4576211408288332331,2386991415660262039515493251628,663034443985555182223083411348591438657837747797417119072650581820832920270168431307468304817885398645296,3783299521305050683868794796593,15543226267688883755278779712017036500407434755284960696840796167833004467327777847860,1897361962638397445570562630990532848295005126931779227999916887370819819501730357,1897361962638397445570562630990532848295005126931373490676161025414961081739065910,1897361962638397445570562630990532848295005130920274511738810572899198890394204727,1897361962638397445570562630990532848295005126931373361930396939735412492230146618,15543189197933751874114049073074445093232681999828458505764781431024015479008754678331,304675871025422751275334210,231611567853190186751953710978061495627210396433918280829888353076779039013443,231612009659252011769623207679082337999748780176932128727658187837276421044805,276876482852898336198146630,280504588657459513487669831,4090307440055771812398194145865,1897367392932881491881692667666020481933754481708786805417782647766544318966217291,19489294687097786527825228607786727268117552329348410240121256008233771542723462773327,127329805991012640947094904316939370311285330518759550838233783296597220880914777042270800,24096701071719736882810317157218897,127329805627843412513350450048041846149646549773309370679721470656134098012509172310948434,1043085767703293235309366886793558803657904535742950533390326284663389759457235417912983894611,85079273245348761317871070309357369940,8544958609025378183654333536612833719565553956806617260148927624220245246696303880873914265451094,967672537949834829546638756464575992965556173334199056796578417210965231621937382154690829427222736845400,7009505212930837252759744081735496880753043547443745403126355863529225286390724477159716194709575630542813787,1897361958441785164376354963303236592328647798473456658970974276722709477085624928,104453905810800522736086307375344044682431820869724184237133251117368563897045666405236064582192020087,56522081345237462745175920413280067889912029743304200832933722601583844932183409009517199054103636256173138590376,25962128096456822802569694965971650,127329805627843412513350450048041846149646549773309391282998794237573948066621369250429698,2525666087502454565110855187346,10304583255039596334212659381975961,10142323978210235342823097411910579,2773053392567967126222205533108,30505942512520507894598563736075189,1043088257719501597838731897442893511839080008739962447980121235617798383198513469719359470520,15543189188885065325965096992300977071237658085093759259774185549259438748115995147193,12549966921803050027306061890632912232094546976374233327296748951203906883632395018090795420826555,10304662511008142319449672326233020,231611567192600728073285517981352256891466990481214316296133168523488361659325,2337507671391592660293560712127,10304702164991035156711926851222464,127330109584893764570737001030804403904776689109748008697657823319738166786296252273212356,13203641920893782702312004390577990345501227977,15543226267688110597911804120395792979327442560061850998477083565320822243365389024202,609280570173287881169704796614948775982918252046768143885670294537187782199911592919137147811147609816015,5431578165129668052771499305767661065485006810208377065903430813634370019126304468336643464980162802194987986,212686865157380271538707378892490718163,8544987155382305231382657868715766488098509049244516325387483546992428973910440136650744067472374,8544983081309381131625354221841855346178582915157711266737000305901570392847366270982494612110329,231611567192600728073285535942842271915103412518086085819452222946211368221691,1043085770374766827703987113365991491243716914207083450103395835014508574671461450361693223935]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5297814770781543356115986042044293224795584329743599354058410385341087618348956527007322286278301220969430212204748063990495554788895760259898920808323938582719395436491527314293354214544592901644737212537153665936558394413870396490877464372789931396939152327864925250093102288408728148327621144766645859290946483029332096429311089491858971251777909583102667945760428135923097045276097820178887243659784028438696261575912141182024871405816963648688410203693019996822835197286511497022558882329818712621481767786082124244186771552626191350599313514536013645064820261804249368473584610266303995322845860599051058847950319370861733186813706734634518651229275267432474443824086717552995068323366664222182115338898204062685049786613073736326175442868861486291780655399824442879791201076503858967934397007277601574699105490024163517371538703895755488318585458647579211930776778889606342302444021641853199377671353205758254392997257328328668751757441006080696821807731089699058918472168311281645155312003573581481955715412367333394681913607508597008336705214314918747296875991821898541061428438366343964859498071435874924737898117803394794024219674111706407182858298177776567913584170200892475207628425880365853815521038321239012632345030967333338110765131877618435979495724191645956795870301693504997969505605936434840430474443295255882920013275395250441471016109128108509067232541987652794866023491503002528775103098813249203022209376216904013432777230219178794630875713505648324187775079149104552477659727976623289035570040732744351161148817158497994308330942844610065378399022201874253559035671167310583174466058427851549416559158154545143205190932132930923811047224578815430299216435160580125151480287417860796778627740284821368945986298577650920554878617066645235229305753349480716933178591728657260838276367534674874812380838910076604315101208783229299714738769476841947825067868103077947735334616953639917957215994192198233448166918481758948887625024921524925871694852477719904493231382558897529373773056308113096430908146887376986136478427636429090737867883530022001487445167917699401665193175937827789973211617794888350736708452875610224620368955650096430617124062742792183149892464395756942541211066827267310443198000130853018620141702772548173704137628961278321753650231894083957485218981931466368658963816428932314301773203816468553716587471560920461844007224747001805322106937813009189193810991053129124024986916944945596454227180552256582183397746368072760281249341221257686939380280475163876099834249129385682526181930492645721103007131089321612870809882207146678553780707986266604111882536540162647630597246938374452214136019290445265829316675471386958276765395330842160860525498758838049115932243575913852564996837518433609363083744769350690522121411247862811956590706534392981659986637202370288302521567098607597236997860393538079938419643997018035893221827861196066347968360433880714452518502481602310540021843569946771620664641980333263496168869807910269137537709143230775934815606337839842811454127880255376398431271996000956704770576815646187901512138251888580)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8544983083300131167880087577207473754212220018649384577249583803460979708415798847972936931621888,280504588423245939216595970,231611567704882500680000321165836529332886368033614845853213581110408228322313,127329806035460517632809876298991048828266949114838193406092106420306984350862698154507283,19428586284215732494358995423198492303016397038321858616898610942782984650054823787546,1043085767703293235309366886793559205760259428724936249536424577478075182274975728795657387037,5504970120841350341143045574417327847590496881635042842391774457591243318486812883785665435517779400830041119,1897361962527672924861314939351556699413450298808563173364244951676256426642062369,28272896385815518563633486081708022837767716625219553482550223000484920503,2535607095143641321729660599484,127329805627843412513350450048041895234406668500884845824565185651150808881151635574701293,127329806035465039436039084036664319641656342838508003132079758663567437093237147606924551,7009505212930837252759744081735496880753043547443745403102412082249434585637818096927053705807058061814086983,28272896476320679770500748605334851805381073680885670208534363105611693459,1897367392932881406314652168892337097653836478431490110267826904443148352065846677,231611567934005843839965491957373644726610007969614711422437235679252255292857,8544979007238824881909404090933452384682503871672232697947695640710337921568831390599431809088968,70000301120711743518434842902975483685611913344094366244290505861578697296339964523751920937607151065,85858135906342243409804366747903251427125488207795708190746628481047293578304375850593355790960868841,127330048876495405203477601266907466515586190655478848919148028579326134532858037870214634,15543189193408193811797760876034218672774154098055463700129650487750301500563528629740,315253330061407908115125161486039156002653300441181402172626945012502398817596392611560863803871359458159200651984372,1043085771042648199491249870897434589813815862291045471273931467257512882885609023408576609790,5890277888327682355093663484828078453644319832729624288302184951064312784231230560814341413381721086877285887]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 68951732653959237354497552808563664335620312599268932178076699098038651497359509463431650856354147171592364886724371000955420197272666600410771422787744832432529289564216793060986724266684265712844926330612920201802075097009454035788533811041239915260670347086540361224126410741820389238350894289618017651832470607777108146296100120432249595120265760658631816531067276378814752825314238992160914912097319114664554783806899327646536792113764850070323397976378144128063724446434178144766182496303600543553820521200472850135773136954245215544160000932099654722939408587456154655826123854758264086674637477057600387578705574784210253555845155211696565983377372242078079478177274846103674075990656089896832785202616453290525712208066368938147631104405282643985803877334993924956304372924864040761330653177692097515065278410274533388454798798291238872674779577030360991933787761122410376420633824296214399878271898545305907357498394935162769723021592026642849318290259279207912387783658953098487591023136781354819459196294177570740753970249533145388000894463302835225179846201459658859179697302336880044315850063860011492668617770358398389379413874094861627466105011795027774366027588242381297663323412941686736727842099800723406518341147097254392947628136014359739682291031793969741058162703047214641200599741216127135620981314616043538380746746300214015876180541581951594787790140424455994072359475275455340622727672947661270658009582142022644500609420623799276958242918200017786698781143093247532738100135113569595530567718274699050784152997644988458519323203696694374812863995171316560534186471507041079767835993204637702485928375432163549759719172653577597809147268325751738929470770005156381810898625763028145993056357223067163577542820427963086732675780982445409238587132610977510659623478680892683827453511662592150253116480367011199916182425861995799529649055602622115068289215524887323296963268098717377203786085974388798882177749920641184525662165204047491819951512070797962009720797126612613959639028280698263746393055882589370466058102856271226272220697591785759263498768851966074191111650477687641730884818189036878559198474185797984302902416057031673301007622879421621774711160412934095404324081340103257146351232125400221262064379853064948857450274594928871955617899818515445958976857330216269763365589036252503057887527980508775104957204193378315360253878030451926026679169738332673718330799031808013440170192378826573408374892372895847356317175109815542752934193449595367609548807838517716801985297192681670471017542046152345656764455798791041087221487917114347017229905556187789155807673778243041733051924917929445073614073533466252405060368067419831956797999739266864226619475785551000513226021301220282893431404605295221419999173359275600041755386199562201813875216654272015204091814052662967314679373915607027527447264235264716111798764940678377844280448861072538440354129607128862273824502520311056958)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [104453772075310622438814287406757053107845934872124273821178410513680679412140648781683678701828390513,109625200910156179237421476558472503722410695114354,231612230515135109067664405591269930853664252362906603428151846745845189590643,127329805627843412513350450048041846149633028206737069913730273018009162958800798905155193,1897366487754950246279026536264739743941707225610157249870530434636628149538864774,943036439411241374736469077629436664716900749449333358518896750089133833613011162211010702615024652729993,24339961197672090489566136931368612,2931576218994883743416842469034,24015472386006087626070777938886315,32808594631026967679640055713871790968682891245424149874096718601048775968379753148076111466084025821377399445283044376231714,28272896476319072734370787592452837491041260738420329003094963137983496138,127330109599732341096228754882921806731258809712840805112590721677390570577266741682847691,2386991415660280036321011318732,15543189210596082057961883634367677287300554475134328891273802400494897964305211146189,8544958609025378183654333536612833719565186115966787379679261710608782584173252142229982502928336,842214023359779519067678793794066980907569388179109637468383176091712761498894357273373464860043141660625,231611567758808976835999907708834317154636904953490366902858757283465260908498,1897361958441785164376355110443763891662331624545502960204793110655549706985226200,1897366487754990692782451562297982529575313702116368242795314635649229202079563738,3169280050826692269940902641638,1897366487754774932571958812851291770711250471057801978012885453901160428610732020,231611567192600728073285517981352033856789751117630938909108367631984861396988,1897361958441785164376355110443763891305492476119661860163435275564740669751443454,15543189197934966810666837005171061248925781608498930283099571481197211198586719518719]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 51937133911148962436710462544880806139433755556599484269888128925993232899557629441922786216319060379978279644946526618690588213148862297759521730407486819580913195263148538545617397535521208811145915665696814360384720673068392797132042655568995083420234860741845111223475883423861257878358152746610901024846750922535239120426711708494890004640610170334078860316817588470445818564676357888675209872585230826745584225765337372035618378605807657693058523734756702922443685124316846637108488704566096767642508509574693170146104588069639874118395186173105278815693467756226593253238943057713298346824261440142028126736589809085770270357706176721921760046135332316199532436065900327544462201709693532196586996594872677545451587329595549956395740890926827709344677637712307075214915950334550613944970111187127465801962007178427713104002996193332651774963316264244292832499589025891495876235535715737226714893708966865156436187256866091808941464181783317022073037104460679904450117590437768689455437385525418324958919466044857578043848060600934950897577978009330673788203459015008626996978606283331399290290193830370282134997518004283514457635680911934016688898108009092968883188811998879450199422421711385776265368937397415104199660610326548503762314456275947509861980017559858365155070912152754554992054176199665469779235027015218082668910170251392649900724841999229281565932775327681119960636444918796229304672012598588125937438010170071088354438625444976966244441287529121582507552056225122532099565661961018649956957114727336429796685163655711430112088448431948815410094975816329782413166175827339886214259904614529079890709339452848823100162986768845954835900554701504964708392692077719210449033547573869476669761603241495721984776376016748988754583327975947597627603959532141928332505368431411830104133337042178305060366107505636591305684867079051730795395839232049395770691794430507916505057705884824738643767540539718355988885157367927981808789309040712875898828929803526024438848073908643375278696580208346041133635275604172450885145408777434813201841625571361596671251673476057324643135253833483251905747548071702860501247515553586296886555698449071794878171192255941053097351212194108375590323612584739565402135324456148666437813162990890452338218070291954725392953517735873986097084232474474070904553074613126365755567882287459936409037079428235231216557169887464845495370623191655699654271221560080492511828149688543384053804662437861176833294699591114350775508567401392220179169454343179382278817362226415354444976564982622582357325622797936680341237761934430528714704200781849459742653717254957292131294251695563472574120623355776751663123518254435685395518631172416043794845263989813141684093608244916644519932720609049810424807550778695445616362865753667170539246024398183140705475539617990285367076885808377381097970326222237113252763050032238576)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6973078006633177174815963200512138367002465136459753725802733437454869825042877302229895003117771466401071104,10714353062808517925247840111893453384009950129373811485591409515403206125434478528635439097528325,1897366488086328399470909894620521325957196113783911581313792579010975883831754759,29856974723799011426673701659525228,7009505212930837252759744081735496880753043547443745403117380417045019885798977047718076524287322074083442797,127330109584900097392328932954837712838843726915438363357788844549646922881052496144318584,24339654167988837840328397263388824,1043085767703293235309366886793559205760259428359427106514563053713160409221880860573717971122,231612120087279137301736187106898458506131683948674739289262496974992363700405,1897366487754896313221655776415502072671779725890005935719798428423027035529494710,231611567192600728073285517981352123086999786980799278714387568599823912026295,309522645683363088961093816,231611567192600728073285517981352123086999786980799278714387568599823912026297,231612120087279127459142580318560414339260290441570996568596079324247935107261,231612120087254450113429491771669091785252308210257515999944386151512733073599,1043085770860441473215590091349790367475746664853570437692138315858642110989385891744085655746,3644650234838872595242509942982,5761940516790013903565447402179313260496741577120910174962403692697025468889329735754566338277177037805240522,2357317123672881240273871913163,1383075042016571299130354170140893646209230,1897361958441785164376354963303236592328647799803658685793094513104505699923083597,15543189163555104066571099859380114164356282781436089825168000773963703812374486008284,5504970120841350341143045574417327847811555020279901589189958931307958933405321551152101221508117094493405668,127330109584901906643790685633917288660410660718151388307106225166238905754246937939231205,299849024255924980822983143,2535592586705838546647901323752,37193104151229019242986,1897361963853414889717228898981207514225352356856705729252182342932949013357347308,1897361962638545753255027744421788105592229842445349440864252301315385522601804269,1897361960760825860082930609750297708655491817658539580339411197329775370431316463,2912634240064344794257487216994787624653334953066142368217393294363597358834336240,2719956203573275398836908581402042931691407717816119764597901438672868375878648305,28272896385815518563633487543521919602110900831565321740836075754753049075,127330109607143034034354040179950533211431587723256580121940794199620801932683758978155000,1897361963742380281896454165940073731174163212326159614082139064531374715704394233,8544958632897136379759722759271820842732789476508186992984953531426513318116766487595419750580731,8544979007238399648881801602049698939927258147892888335110640971730211491245443560760698328793599]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2378669706880726389862470940208778195527216700465475027783057485451315739449422685873849944828007379138022271830558612671797210698722027264209936288020741585197156251036954783889463775789703621335645262668889109799003721138696873181536561362837105449458705876607829911628730222117018645811324336982382070579953189636224943871121817985614055495311679841816945293075675857006797435676106011870665375499826886931354818042261112904886972448871154219482251724187497079885395982441131513713597986330213778636538401466922689176196000996096117761543588813690360860207720851965237494364782182653371106461608241962049202786721736381993491916126175510988854279748058654177795707925406994295981776751065423296783712971121912751713158156976975927331955252506858101468813476849577524313340096299846510418160922289249190708269037722620826769256370798352993082444286570637142742511868770868190984041546883649376532448531641550107426345651613435297768012434555542524531596606721418291994941923056518569719600765540022967650964949567761987748937546533900292164471075221063590396943594222078221173783067179552070774753039375885072271489488381446969357166602664252807202522586854303726291051606510674036517197896131572297471314802607592256950608008112832246187234941418143369327451567641789931803363011602153567925430546549802623634957085452357407366789262369986996815478312866908023043597028585845418889052483888418450983689892118882785530479003351409044958896302073334261433556360049918018525238107362538109293895544151249601545476464181766687414742594690074691134048360246980895449582360221071638745102173583571603501156955270364952620475545032883039197620695015485431824853198086604473331236836163102730588404541587264317986089445296005948039953202708794981914365681903994950950560419126657347730479134927396010653529913460159508540500557384579152092774492700178367255035097393602978303576690100189323200364407350185732642621466703574509735172724616293548932395685861774844070378797710953473421761113718716438659646227083613974314521667540421984245035534812079704697080798292912846227987149229681077211384436039181282630271065968494492640277729947781505482665335790417319660381335573012667718793500481884651002357374669353224148308373672664602022783209110918686545696853734666748888102881054197683966290344330835291840395777527799220854596374542690016826733316073377780785312386923364381042030167240293313101674850582169781256756515405961412717196067421691467193990860365534435997149057256633869143871575501887768734691283504972682311973298439804648111470342829666677241339868513658914487411285048781776052868581998669177256928526077891245963828222280757700186309723558942071874437130809819537872617003958376868268543808056113582754813319473149278449118497104098829422353661091701550546352481602579030255450983974039015807698189214926775567729703334979088604229027078489569358704351595100984227285774547533269806011239871268143227688139608800233398)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [24015403015424706445376279420256858,671993422954266399065313180470865215770324325969338318890248620967243858122380923814801631485497720029806,1043085767703293235309366886793558803657901537471672559368098600821445227242125594992854385331,1897367392379986813482306810621644763791313991276682415703005874802142368748225338,231612230515135109067664405591269930853664252363500821901006540905127093420859,3763492480381408793662777606985,231612120127725631888602976925237576631816682283273350201347043770684310242122,1897361960760825860082930609768259198670515449427710460357623571618580867490726731,28272896385815518563633486081708011945408905165724014677870098719575917388,855652491812846344331023447477477646576299261162566577528977101641051285973036678112034636942158179812173,2198811229143649199980993266510,127329806013236578461965249898606105177117846904531960122521716457166450129117138346001232,15543241089076526771896078922357562780601311742317077506526197775023034567561009120096,15543241092695249971599604899362432707960841603232854259282810549267533710615531799399,1897368297448150631298779894941701384231695073870276733031875861877942116995089256,147223221166460401182059716551318348783899376918649323905870071313362729644365558385001322,12750720924169985685557410568279302329398415633511252958634430068038144865440900197085081754354605,10714353062808517925247840111893453383607847777474715782413471321362914573266170790045343779079093,851205811356589010597651757875016890503230607477997280981778984064315161918124963762433113634300249457590,28272896385815518563633486081708017393249846484420192628817494560471991268,36602538098514862851045,231612340943153997234397172200537232358161982124998665050406691229798725796838,1897366487754896313216433129685958331669795995511980139932037864627105912874550248,1897361962969883471462017879907067174452424178436429296932317900046064201854043113,231611567192600728073285523970220858873116141303645575123679071351410011358186,127329805968776936672741020383169816063174529951754965502287147403026653001483312299983851,231612341010568673443289662541584164798354074963636370729548824651327888901100,15543189171697177079800974234114658982913885284570622963259176038019355307414173729773,231611567718387154974899329192789479399818873369828227016861311139071487067118,231612120087214952781407053282916370541140553772342142578605384313669711512559,15543241089076526906695812659894321658381039801535996610057482525209644423284259767280,15543189171697177079800974234114658983645171381013859535557792902312366065661235905521,15543189205168327901925925252803876026198784767350524868168505859399123987780804232178,299840168900000091882537971,231612120087279127459142580318560414339260290442036469277365093928340307264500,1897361963411595265630191436763394266272629910868258855857732355347323429103551477,8544979007238642727076983316107377281217910335387095780848116335963956649411807578514215626818550,15543226269498576699605201044877050092945040753273396258267550467855748520986264159224,20771713131660064852207792983950332,1897368297006128825717511580188238338372464719160659565484666017590335953829839870,15543189200649285573469668648654493575979318209349583189580104985494875078703077868543]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 154015102596100464083070217329367280085123956656341145931299953036156382252493860244332410629290702953819740344886847562719317849789654411907160753001688729963281712214063303443478477029406759399799474176046434063962782710110901521243112271026149348231618497723907468595889723098517713296926478510692078513925791055158197276333239099640040934497106469243757078632710287451838444428250467203067623564707869018973174505777981682414141494001956798277250837452111449947178779735924090855547741772616328429226554979626337079843981753689601868690951410201793851348908139709044603612367393366265585933098857826437164077075395887700808907857262570226856158260123890268377880086116276737965781515417075763875486994233460941701307422451474772772310102869422597912844791770872311913440326829179588418986588781358401669545009489406252610659854050129510767361702359754694939256518087848834129979187080503290648261587655106747069391974612766822420953376830024701420006193756577707108576542076513943608366752171149225657637303553187589782714412101549194823153507840075313259535552409064671194696860412701806952879838571388282311738016501436485345862188446432285881648661547915059353924640008726348848733087716950464204686803284824116410184387864539856539608717169837333754158673946715146360957613819096450477065383315145253216464785441536825473631518072970487740365351315122325824685804833915278946875236553810726208086234241199880911481981649936317578263434817123278504457146993757313252656421490262848388269079144882446555691260753583445831661811004997158080129127943808977597278262097142516859851914482803868911796852167351844430224748023478229062822613238310354519023639403767268983448113753773042038880969342349475361958375005882832994686418758117200557976324915719236953828763093436688908965302569848018529952608077227333429023786197250789977908802336333884430095616407594961908391994001675384377709790746927472998931870178509884569845057192001046932638400628025098758669819448321739130865777316010161731187990779576959785350290640267250227289723640258055183372753601882143560761456721803996715244342577736419299109820940068943327914419758000451826175636066871394349652117103859281637458835552675750746257805564351895767587892669800482001602376276491684020902166274770775697402943733755634968025757484222349703821129526692422468326925206233864913508268400960961092510968228967677104175864997222479732103288861112773934247585880469601262046015787137817868710977767520558646480865775628438969366194305090511655758304640910167613888183934268579044322544596548590856208616274063725913374568287801303700532603473926803681217988118570294769079196926590355029250306828032089401040360618217242455101890852460783773846638806759987031063989891646891384132375123934056531736423714630655536972203705287904622361532829732202076492871901574156526713075256054229860049314266922424022659084439731835207759542805144058940440919729422720190903804059833986281088756950078924898280062465889911270660969014554658353012821806039088)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1897361962969883492853577125082745722467023551681985861707884153282602425385960448,1043085769949711665795609011595365670137776457589008007035036683198206113529193419534253376712,28272990837777912318931274969160611242305968973408543760732226863967978723,15543189204263702177796154196993998516607225465816999309702359873114527790559233262821,231612120087193560418643806637368699147585814037785801232173836956262376359142,1043087760395939080435388921386657073021141062647460288179747417382000129051729668560502342943,10385851542738455350479259406714147,3109858921414632362676747093284,880301714123015026721616968751249048715841143831963783962609490214286821900754257865623491912480017958182,663034443985555182223083411348591438657837747797417119072650581820832920270168428889469055607240353858855,3486193909219849949115162051881,719028062540000287487019468362802545637863517878929526135598292059462621797737928106128050559484603352453,28272950397857911592971582968637980712195344519799452013421601678412432774,15543189197934966810630630883081471864934070995968302702216815449910163259108306666887,1897366487754734492651958086891599770188619941611791809498340757250662549792179593,28272977357804578743611377635653067731160187056018872488788067229717448075,231611567677886350502034413908037001389024510158161184481421081045207671063948,231611567192600728073285517981352033856789753713818982257779314066030603486605,28272896385815518563633487908897328934836630303258367405642493075192235469,28272896385815518563633486081708011946073519708317343897600950535654950353,84415795567535300005750229993537193428,231611567677886350502034413908037001389024509914940629082943847675226936526293,8544958609025378183654333536612833719565406768382620089669621816737241311526997765968385851311575,1897365583128592480416753317307042512893942007213890643640089582686058524720448987,231611567192600728073285517981352123086993137108856987063115691558228273677820,1043085769949533786529793664009108412245796394897098440605238434807948054996636228118331213311]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 74181162923310458330138902706798275763198090795157521018017311365713556934716570301355411859960903069985664979279750811335587096672682182861831995940112702170325623395605010196439171092743517061046242477376364318058715542955049286483581591569483239024511753018310603338669086250338870291408291977261634783080626940368063481180213799968912545497258582630308126778716738751201998313146012397104163719378607450228020123411739867367910637700352231806266416818479477725980798936669131706718601050902185211669257340247548873805318995878333160694073419551952072719954248760270183088001744834146857244315126779745177357187421951262211128546472559702195690682834847041488668316225787841319359507739880909721012534810790832265721538932488178284934724942623290654522534274335925808648941187652178146301042595634338344022066417351908644018904682726597186340553081542511568848171705551864444835858800390806949812589190515783966949726773923122701761301211710761987164720965859249489033709324363810175634131865251010777195483906608077254538168017308010196108786481764986750668902890645033804917669989607254868838065420303321062967827060001713316930327541410701927463553559448345002101188126961014083218738409856490190701471401734737949503438243485538499694494923265798843320345648133329519746046839102205616536710838090374831809866854259988898456382641061665082220013128227806071849435224107902292507473308734581979413153867572189163158003691207109208893735341218657274072467351300537886143163239390306990017835662271585692712747550248568554647454916475734224222027260689807801981396951992265490383793672124924074674568589916635133674539652757661094717798377337864516283518242570152127770245888569570707039514649347331144042918313996101019364030691604658133622648722309143272904856762304649905789740798206521126181250762268071931457929761496212914622594921725104366778083482282220139076620490493436413223772889322520653496949980878447462842991377091779418203078505629450966310044367425087800365600391256604872686823702622996063660677167633763220537705101643959164823072308787313736480925838250548963802522235543529434682181121523252285942821145563937596898649312570321001436955713124716860246270237474812558418440021828070145853863458955422110541454193300497012850042392535162077484502193519860318441905089972775524691241314936864921235512271634738571375080168186966403763741945157284052369156880665753077047421560091548988115360654411118188446697988212875831838718892560990167358067265509303245087843409250965144632561394329164620623312462045246952835965780673009939608933337349337329448272871693623345312722704105226582218269133678503986657089528123575359142791916982965289431491666158883196433798632867049706438655045917258728979423570521528316543066962274001412981470495158877859744792437086040604556698669264360819305250381157948038904844845232233087590670105312057173108908396278401925895531234173602409240227793809852957035757822087076)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1897361958441785164376355110443763891394722686815433784673474101316065184371918358,28272896385815518563633486081708022837767716625217135188117054186859546147,28272896385815518563633486081708022837767716625217135188117067383952066258,8544958609025378183654333536612837013588045240112850343954191914523223163236940470666144896567027,1043085767703293235309366886793559205760259428724713176752218664390438025622878350057931589418,1897361958441785164376354963303236592328647795150305846886653728267418345594111848,142172290926398487025764587521032148867061629662803909598281032361177856985432532733633837511002867278908900889061199858164871771033357305787,573442465178721426214159687583637483257479470202180795815465172663390214526051628858954401870108200749055]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 4206372025656264644217048846286389445870715335671486823975520423223779876968166737152160748475480688622019889935170350733456555582557807068011996389653531847999278163524666331090587728276046718341288618461835253189340268139139051515541576034750599956895185707746745924099913439841886100219719893831854617427471026517646383307421032992277199624992686749820919912322190567392749096890019568397668166424976725197172294846614928447100946991897847116900731601185470814771370885303438970278291646775374777818019257173224486652087090876933722142649123529018235745607196844223711576760644467104502389264243455772293604506263526146029083684985015941162641972991286530158347996261786324943694733874851897854600245781193351811952647740132468098078425746359315435590697694907147581267043244163387748542644293119357305374228503531594513049209920347643237059688805762054165040256089868196459059808525341387239889438913783468132351886730641501631902299730147278683965824736591592632131879173684480115135144364787357955030403492914713539000432518028902245599794853605266595405917261050398046562087875987651378595951444969015881171528957052496994038047745674208094619223919226593695163768649993431524969293792237337499559207804195226898628100266786028307171074478220260828351491387526593013816886509945681324818194476746464291094880010055585823639515485705155311691824783354240670909353110998836155001734547918293586395978563732118899362707697871329852343927163451398002753170745115496429127899793167896269663645917032154802947500333273493749685959965749795741560975887530812456246979053631426146119148023542032985767231812475006106052449879187784876865832732215303346473782937911891693313226732225716962223266433164952147304439799775940091229940263678123813365590031602801580482746503055227890580582536297224825948140499370093072345862771789591741563274188373806446799183049556573766151018267820520653511277472769554573462370068269262131157316190628577811053500075417330857156486831751828276599609944870412260804411298409093233977459056932425868217655361463126042593726223722462462858597615871553747590949932026514645274821173793885271710697347798677631290443898353844702781741731060645527352228026773922810604894421927959935225413279680190529596374648574047586014148657936260136614646270430242594355216331960733638326126531699323161236650030302253767141674649629727008258797712559563529707466679432581531875892155421821986939135816860540373374417256403343100482987736480132434703892613619562161526421485367865802064926686680173804664996129657161778352497357983228514962406230725486886927305377433174773611658674982195599918597894092740732890861950410581062592426303817928558918627045374880330185593271258403223821699798922569531332145)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28272896385815518563633486081708022837767717090689843957131664879254456417,28272896385815518563633486081708022837767717140207445528546875875219425488,231611567192600728073285517981352123086993137027727348648509009862439268632833,28272896385815518563633486081708022837767717150110965842829918074412419549,231612230515135109067664405591269930864563258612419235761733519869237957052927]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 11402689783457805995770656016406988248670229815575558844521468278778155506903578272287414882413005035954915081917899428252810655600329838292703828556696553672031400477217299060687309391199078177479163347992282546484070539546164449158879691298155171171498233267247516377498150607826488599873411283154762733277211074392556105065341570386962722300086712747472095218017544751409835511957115517025866972515806989724153105393674204951125716174234523132166599835293590559318769442295486755935980655756090278504104848682126062726410989423953875679136303545029645510405882129064787064161564968520225195194667718206627172584372767888688962209250019805834156237870461526795842444603312646444441479393849674535650895874922847161003394097668955334805406701775196255670842653092092824713760446778351686395234319674408277201463800969500699282174806473880683896747462380095876331018447656539725693778515077558931082677315008491138979532496941424569848378206640110690330676043386646839630521449997701090384534916829218913974021098408125289669749735861282577266697006428917498079597074130665994938568222404680218071215341788341616861261726945886567992706651701454363876037429044637831392787450205634308788122027802695301931775935479933372247983160992330780976115853894325263104654109922717849569861677654105053959932828049136570839595259788928684905416322423641582864699440674708126055482104072592562644724426949903942188965232170940912774954606276942503137028567339807565834721528294851762236960505888286152304028370682371609903889147455687586553097059531536582173587737175684560574788138442520584976887989920260440462639456828711358169055231520195258917974486083610337032314495828429975092420689466071401105100913299051612301878433056323350057123730632808420411807614780440683095668157493441048032152658937831710145082166818538773644421509221573879768147360139207251616992508372968869115601320998089238183030990532042905241497438430688074797716113764626138265947878404766891412994515939792774572772913644807248340210948465834604664518839094298614805614192087132137970970099309151745131214940361228077366696835424689873198694656235832085729815179731123343875420548569398058233607302117252277675674616966763696645136048185338275453003348957889724157527630014639548195413929976129137571361514112821746583972327785429453009052354158918529857946803855602785338458165904446773190523822002487304240197458472907937261481506178648952287581480835985233062288834845759558240288260276483951414931643229338383160118255804673799432203707630746564114480108204886301641738361446369936775787496124567031310326023513273379059378450078460321424898766305960770759485182410634383424038752201871919342586564381007465684496003702177)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [421298986461989858204625339533508001845427127856265922564408166989]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 78 s29 18944 (Replay.Compact.unpack 78 18944 39691109272118695393758362170021231102185442235319124107478720604870276575461967872034384784677028638701922411017511172258707927431668663047944337843035776901080841516796056185212539530817035482677247098220421075555975112735985176777853519904941381273472256164665088223824154087413717163092498923462866758585647340547367813549919514958249822050845074528192267998357156749800138511233345605694840021851133987063409874749217934736949577212810886452108)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481551798289781047272851931653108241341448454144 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19021
  rw [show get s30 19021 = 116244402085899461818724117706481551798289781047272851931653108241341448454144 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have bit13 : assign z 71 = false := by
    have eq : assign z 71 = true ↔ Seen z 6 1 := cell (x:=6) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have bit14 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h14.mp (eq.mp u))
  have bit15 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h15.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818724117706481551798289781047272851931653108241341448454144 : Nat).testBit i → i=30 ∨ i=41 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=142 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481551798289781047272851931653108241341448454144 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481551798289781047272851931653108241341448454144 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481551798289781047272851931653108241341448454144 : Nat).testBit i.val → i.val=30 ∨ i.val=41 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=142 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
