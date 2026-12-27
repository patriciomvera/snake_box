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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545476112387))) (.fork (.fork (leaf 11545744547843) (leaf 20342374440963)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552966797) (leaf 81605370723245044522893318)) (.fork (leaf 18143082815497) (leaf 44532435656713)))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 45631141994499) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 116008611373187) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 7822230218758660702340)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 1253401))) (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 48930482233353) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715631349911)) (.fork (leaf 119309428007063) (leaf 119309428007049))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (.fork (leaf 120407060603027) (leaf 120407194820755)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (.fork (leaf 51129237069845) (leaf 51129505521685)) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (leaf 121506572181645))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 122606352326811)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342732825)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 87046200935750735069642768)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 8265006124671624741008) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 94019452690563) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 55528894275619)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)))))) (.fork (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 56627600613411) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 57727649128485)))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 129204361732267) (leaf 129204227498147)) (.fork (leaf 129204361715875) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 97318390243469)))))) (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 97318524510375)) (.fork (leaf 105015240155307) (leaf 131403519221931))) (.fork (.fork (leaf 131403519221927) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 62126769446959) (leaf 35737416605737)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878437923)))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (.fork (leaf 1499191) (leaf 101717107957911)) (.fork (leaf 105015777091751) (leaf 135802505339063))) (.fork (.fork (leaf 101717107859607) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))))) (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 101717107974297))) (.fork (.fork (leaf 9150449853405299277976) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 35738222026805))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860085) (leaf 33539064438813)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268019740704)))))) (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 5167996939)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7181393995) (leaf 6107521035)) (.fork (leaf 817072465783336024931681452042) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921869)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (.fork (leaf 123709085556937) (leaf 132505178579145)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))) (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51132995624981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 51132995510293)))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 9150593986187843240136)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 1794139)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1826911)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018337))) (.fork (.fork (leaf 53332555800609) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 133606166798563) (leaf 133606435234019)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132933) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))) (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 66527500509225) (leaf 132506789404901)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 9150666052579048063144)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459)))))) (.fork (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348)) (.fork (leaf 132507057873125) (leaf 139104396091627)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 132507192090799)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211529) (leaf 3326217))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (.fork (leaf 3424531) (leaf 3178773)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195157) (leaf 3227925)) (.fork (leaf 3277077) (leaf 3227927))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3162395) (leaf 3244315)))) (.fork (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3178785) (leaf 3211559))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))))) (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3522875)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (leaf 3244369)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3490135) (leaf 3178841)) (.fork (leaf 3211609) (.fork (leaf 3277145) (leaf 3178845)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244381) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3293535))) (.fork (.fork (leaf 3318163) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3260781) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703)))))) (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3391859) (leaf 3424627)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495)))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 647175)))) (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 1695755) (leaf 1695883)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 9664323600)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 10201194520) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936)))))) (.fork (.fork (.fork (.fork (leaf 139648178307096) (leaf 94568603549726)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 15033172047))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),(m.upC 7 0 [3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 8 2 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 2 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 15 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 45 2 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 4 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 53 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 1 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,9395408898,5100507139,9395474436,5100638213,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,46181904453648,46182978195473,81369497767954,327691245096979,362875617185812,433244361363477,362876690927638,362878838411287,433247582588952,433251877556249,59379265671196,182524567982109,59379802542110,332092513292319,340888606314528,464033908625441,464034445496354,464035519238179,94567933251620,217713235562533,94568470122534,376077810765863,27651248168,19596021801,23354118186,55572729900,57720213549,62015180846,53959954479,57720410160,62015377457,62015639602,57718050867,62013018164,195732667797558,230917039886391,195734815412280,230919187501113,230921334984762,195732665831483,459649822396476,477242008440893,512426380529726,442056560644159,477244156055616,512428528144449,459649820430402,512430675628099,477242006474820,512426378563653,24430153798,20669894727,28725579848,24427991113,398961164933269543421546571,55033827404,63089512525,63086891086,34536232497912903700560,178141553659985,239718501879890,459650896138323,486040249208916,521224621297749,486039175204950,521223547293783,521227842523224,521223545458777,21745864795,25503961181,29798928479,21206896737,56109797475,59867893861,64162861159,32174977212080062009448,208931102888041,208930563919978,477245766996075,490440443531372,477245765029997,472846644777070,490439904563311,208932176760944,204533591281777,208931637792882,490441517404275,486042931925108,490440980271221,490440978436214,552013629591671,34536448719079703908472,244119770468473,244119231500410,525629111111803,543221297156220,512434432610429,525628574109822,543222907768959,244120844341377,239722258862210,244120305373315,525630184984708,521231599505541,525629647851654,525629646016647,552017925083272,31947657353,33021399178,31410196619,31408623756,33021464717,31947067534,31946543247,31945494672,33020809361,33020285074,33019236499,26576785556,22281818261,3664450022650534889795930886294,66311590039,67385331864,65774129305,65773605018,65772556443,67385397404,66311000221,66310475934,66309427359,67384742048,67384217761,67383169186,60941766819,60940718244,56645750949,302267762492004626020765862,274910391472295,266113224183976,266113223659689,266113222611114,274909317206187,274909316681900,274909315633325,257312835670190,257312834621615,257308539654320,556418657849521,556418657325234,556418656276659,538822176313524,538822175264949,538817880297654,279308438048951,266113761120440,266113760596153,279307900653754,279307900129467,560817241297084,560817240772797,560817239724222,543220758712511,543216463745216,279309511921857,274910928015554,274910927491267,274910926442692,279308974002373,279308972953798,270508584964295,560818852565192,556420268658889,556420268134602,560818315169995,560818314645708,4107749085576597710,30507002302834934255472677865918671,379611858025047785011482833,3723878398533908715133967536339,35421856170492501987541,290175846307156131593326807,33946116849130403926234,35421892403824187412701,295012731564574974149791967,2416686261896018120986900336864,25962752021863400147132925538177249,394127675786517427570020581,295005647204103767823323368,3367337155829698736959615799529,30506011840789485172599468301488362,311907879299243541086212332,23909610725211147210989,2416152815,4026765553,6174249202,10469216499,36780085493,40538181879,44833149177,3490025723,4026896637,7248122111,11543089409,37853958403,41612054789,45907022087,129756600832264,116561923903753,116561923379466,129756063437067,129756062912780,402469848453389,398071264547086,398071264022799,402469311058192,402469310533905,391704363136410020340699410,391706724319651455163306259,31289353326164871090452,33650536567599693697301,394124871286943072905269526,33945864629959086248215,191337842970904,200133935993113,186939257491738,472847183614235,481643276636444,468448598135069,481643813507358,472846644646175,481642737668384,508035851194657,516831944216866,503637265715491,516831405248805,25962752079892577304348280902127911,25962752079897299832976133247766825,2337514919485463383937099796780,101210296622,696978714916347683765328088780951430402355,2476167837747515523381427867956,2525699946428766109927489311029,110874169654,86178107703,37635807919851809476921,2079954478262363281442927644988,111947714877,86177911103,110337102144,111947911489,110876397890,139587144321126226558567657786004550357399794487620,295010370093067964573847877,3733767402735228284338795843910,114094936391,29856974723800339790458176694391112,461828554846805744978694474,473913975381508598435877195,494455678061052546466845005,2367220645020199975997378335054,113021456720,82956423505,3050424500902124420003460845908,116243075413,291385511383846930658562393,295010370147117758516138331,85080409585223917500413821525277938012,278084965896596592349352286,3268312835528038054057002471776,291386101679666085457367394,3060342529211794655077981491555,85080896343200216257398988732896514407,110339330408,102286266730,113023684971,102284235116,2436495720376259463441191375213,297423793991242605182685550,2476152119350389037211321176431,2436538037502888989452999004528,28042366043830084112754,229723062631056051436032371,250273620558500082613752181,102284431734,3773395991840173693419877044599,696981374102783336584288512231770890441080,2525669716493522697844599230841,110337495418,3119763651097492908273139454331,696979375635865440794415236090395668844924,478750269027835068952154493,484784271504135513069195647,267197991683150166724317569,3819501137640591747,37783490022612003590534,2535609512110016986025940717962,308304126367774272855937419,162185370026511246986551563982979010956,113022505357,27747218134252147839375,2535609513438380717716632736144,3783299521305122794240196153745,2198802769024149202000746844564,470287788290532664729211286,105505984919,470277161668759962972721560,67797605706495997883648211980384342428,309522645683378482124132765,299846663739403247293075870,24015571433298488652639064568369567,302266581756288517379789216,105505788321,3723877189608053071708579172771,461828407236833154376339876,3763492480381354750471275680165,111948763558,2060125676083438264403349377447,309522645611327497235796394,3050424501049752422387882791340,37783526058004213338542,102286004656,106577957297,111950074290,4129922732009881355041239863731,3793203041324257920268678074804,102284038581,3773381483992414502928971338166,309522645737421677652578744,82956292537,3525797111177821447951515521466,5397352080218443683328783474561547331010957755,4169529558678970041954773569981,299846219936483630902153663,3723878399419406515654096589248,10385831768338971542009828030419394,2109671086638305654581802668485,696982703330274003277621201394617241899464,297430878405763610013012425,3050428136091370625695795515850,2535609513438380695724521132492,3169281252668854067275066937805,2525699946428766116524558979535,2436495720376259463441191571920,308303240906033336071000530,114094805459,2535609513438380711117683921364,309522645683349892941976021,23762234693481031799258,696981374102783336584288512231770889916892,26043228021892487421968038046601699,3763492480381408740881655828964,302266581756288516842918373,3050406367162458202950262493671,309522645611314291016176104,37193104116044647141869,3525793483219698919142050632174,2476152119350389026202514788847,36602664210315653419505,24339961175909654795021939850646003,101212262900,30830530399284500837764638853992949,2050222154145751607933358608887,5709671416649757704383247672157579768784785912,24989077542822864908519858592584185,313127431740630872017408508,70456386216624323759461067773664432637,111946928638,3050356800613450095404656497151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1867084179371277820088089996681010537574554901298290864543825723653520382817432346724122236943750304918193467711863905062717631088271155649202249236921564536973408588616856980685880079920085732951666177438771783824985419266595299230385473928379260670345562311531847117760661021693973635889286240033136656662367505122618907169753337028853820071567405454989959655480015124167748031346109025939715945279323142404881315140458371199952900414132722986456354612581892904570882524225872624208072111663614206634377602046198462013925548791387487722539397617669708374898796780778168185863019088449045347706852136451628866619170422861827591862247248413071130431897948961147629356874123947727269129558890731224813141382242347446056293359397966093801407253819251439327717244094938597034005119108432133515046326094899025560631274251170150522974771303378086363005095138559554640412875279235525810248044870902912015839271145896951294405545558086853516405148607763296395234186683980952053439908876971383660181391836480303228293122331160424199404216876092457075544049229062465121216050181300466131112604086233317953076443065488800909584234427692327715863860519299543848607921545846001062594229217240518910516095884506786129340645288158651314880470785831323498061521977512158452601814658768201558785873140123121864529864336432652449613816119662017292690420848464641791569514921708526520884885672310170566633567287773943061711179216107260896495501738079559389762221393872546998261025348951525009217695513820958726301300355359416185867623432256436012065917878900277574907002738571811913609713346201956421284290045720011857883632816576885590819170953913432890496794953349424230146876505623577609791443774876655974833925960679669175680335951186545778985827552445923624866608341891209385169820861111637242781552796694972523013446229371014312001528286987998966681018150802094000122793966364226663851607047857498327616021702629260967167299484279297214596330118338709685981393306900681002113225374055947503631598407950054862632443140029887197477692393106607505364934974800250466897543756795466702248519700014938475071428132286035427957873599973520040013769440464270270414386640881136074692824974794481223284821830841772673418697693664661478081886772493880856078699433409595209967241831753224641808498683814421841381357615097800486535900888080067212775370015083853733430572579552154496891711224038253125915519141473794259559618988865600849688971770092096505366873535891264828729762837941432276725362291936638478099346107387173320550260851608782026691313600144504067294740206783506650279806497790049245790229413563320512649594822123793115374206021727007811304805995131586251232350174679422555119116175983950068318801797208995044129346761700017059125461125718068385656230101348409087224457334671067978471871182063760357061137351242863422556011836016706311128017416148640681333822258955788839164058151709260188232737302678968089667382457102990311104046168874083992620980985702875579447627781973592586316542902014978990630317743199532710825329338296917881584971689107872815407717482548651625518236596091036824587997675928691866793701479752802100128546501467755035632557001116178923187320381072826769694170400479557440324700008941119263927364065937867248132976029015797113670970852848833463939225337945045632540726779523798175246688544718952273193436142895671710450697108273862852762811546608000167758381845558693039625484958748061747495106705971164803283797501815703069145809558788309886306821714747945213271431867983441065280116719882215798247321694410363228776394475244927845262346419603628172049075360420569035398514498124902261735187436783376808854891817208336701125954348516256132021949311753136387486123774862665225702440370924946691345730580151722750418886229903644442165342887803431955766228352766947364442261557584237459564686628699926022456559655310114538127753213192947844484552119007757372536694656969397213679700040684778586519677320590582715646950821276684470964721303554819701799612860959223512868699510295465463624367593285111917832615971338222991486351589111806601349975411907221875479402187245793874551511548867727767072695217059047417991014696429705413127182852681793744684764751317450282518843015362716247468541384080053972620986714187875771565893400279732786898656015708149165610025889397984341206035612489511164710586552217466431961522392091745914392172549361117166010748877867581442)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [372358007887384040822149632,43204940494870398008804077117526118914,2198811232685478125122112393731,115170382340,461828554846790351815905801,59818018515166774244110451217749119501,3783298311641415349487571767828,3783299521305122794244491121173,3109892780192018727675566035478,30506011840789780536677421982454296,479948568225676996370371098,3733781910583041524623105069600,70452816175774495827795735522111001125,101210690086,479958604479581744309408313,70457359891139638563532955323616924221,696975387951878086046353748768250269405758,3060266366442401038075685769791,3733781910583005487027845075521,30830520495764186410572067213316677,116242682438,3773381483992360453135567295047,3119763659362643182769737044552,1938453072505124126963317885607733932200521,696982703574227489305465605738508566008395,30830530399284500837764636974944845,308312981777792938081489486,30506011848043778176258150432543311,114097164881,37635771961429442105939,253228318989209752806616308309103350362,696978715322273227601225813210044405650011,2535607095586705468456820970078,3723878398533908723922275439201,3723878398533908688737902826084,116242879077,3763492480676610742045980365415,2436495720376259463445486867048,115169989225,3773381488715303467134850044523,84567298668,696981374102783336583550534367036677165677,5709671416650001142840271284790201343992959599,3109852876785534289533020738165,25962752060549764298616001279070880,253892933046530587658666959617190630052,102821302949,696979375635865440794415236090395400508071,2080014525801965732134944946546010033033897,3763492480381408725488492253866,31289353326164871647915,3723878398829110705295390937772,2292419178002394448254877134422637060821681,213351479155282403686396023352931914419,3763492480381300654491941311157,3763492480381300689674971222710,30506011840789780536712618435154615,111947453112,162184964378319173067663356096038965945,113021063866,3763492480381408776077034001083,257528946742000473762337476,4209121870120538982411681272517,3050424501787622185336264856262,33650104151658132509384,658865758646026166106214382461635667301069,305885979562621034839184078,114094019279,113020539600,10304662483201962970547870919430866,25962752060549764298607203038302931,295005647186089369313841876,2931607651213767676365062214357,20528274693986792055417305246896854,696982702843971547809695795325185538790129,109799772992,461828554846790343225611073,30506011840789780320504639868670786,24015571418791378817272311907095366,24015403004543193405155310282773319,3723878399419406482655862362952,3179184781248341435964895007561,2436488466673677744486849549130,372366714822651027402134352,3733781910583041515824864039767,116241765208,30506011840787714231125196656087897,5397335743342004957008384139956039195459457882,6277844113555383487283520811789460596654631808061200601972,356648170878889568489378679,305895129976429694563029881,1897361964405608532165961500783535518371785494582531644401393544819933362426680188,34831632655246777521022,3050424501049698372594478257024,111949288321,3624823851101936661010415195010,297428516934256594264888196,83086648750900355681845256572353123208,287123632921345234632269049637967238027,489630011036498777707058061,3466348180898822679941262185358,3723878399124258614864468775825,361484464525216039005655956,70456386216624325530816945786311742357,9317956058027188911068416241286539404453251273538647954329,32470161148251430589339,9220223581589710578770566136371729792775702976441353769889,99063206818,2047375332365407684828060050160025454384036,84415795448678549124518348053125010341,454574999821002989960434599,379620269776376397172642729,37192743583977506771883,37192743713720954688430,304674690433802035743036335,3179184781838709303918712460208,696981374102783361978372380764608531010482,299849025120563342383289277,3763492480381354750475570647999,2069166696128345225446328200138586936742849,114096772034,3733767409819642805337719968708,696981374021653712682104382239156814877642,5709649632596505552877699659038353708949836749,696981374021574484519590694426090201551824,23909826915584906826706,33649779844097590301654,85080409535713575534448343484636206039,35420667275173707650009,36601258895891119215579,20284846164662158320711406885868510,23909718829193849738208,305885979580635431469421539,34684040540910610682853,33059484033738884518887,4540129834176254953,23909772878986988360682,32321614270791040504812,25962752021863695295038104890938349,3763492480381300700669818606574,25962752079892577412450068075025391,295009337021325854984934384,37191554706249824998386,37486702611429177889780,470287197922664710911759350,3763492480381246595901639005175,459410703171527897864082425,3723878398533872701722326569978,25962752021863695295038104085500923,680637185043761743939122031412482794525692,2047355393945470920759011452398554105189375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16225830488834814308197984246335944241168840762290686071450771969190566478832946713453908482962126665375791035797594427898304744158713905771446514978855577035961783065213859147116687319275910274559177596443373526843083866807630548231864990381776371375919670520282805026448233221730218926535602206441313006343967168800274517655029079503533928925563386287280026639153387836347565636560933000074868463572925503224412617805878121956623258929726011088958768392646247990952603932304686578430613128419430792501858942370070565748014419106392889277774328071592924419610971143190678769139372185597536108831258940142041655586182545702157574552874530051793218610785127594319271667203665537163107599036830124159514368565308731385951709435746746151968921965015095962345953944725189962421121594750342380051488888057039341353447556404186405207789729993620580556552247266752378047858139076985044881703211282449429457069666975993774517348249633784085057343199628748359917374855065747970610418647356243852420851930709996266154724370129710529402865260791628352688217498872239527257976909210260575797357927329599783071114475299265258841219796904361799115738900430761094050878049839018074797213753397559353866893824128967359309247314703836440486764724508492594502526331552361599457448197521474446086674001568856421372847680331883553907448554982282721738859770175434119706980848000537878712227891467089441434949459652290181450469918912927586561124595127369055796811168389080508360507169672523775432431783207862472066628875530010671070495419242026398587647077128160319501826763817691948736850232990607016999346968919105181213936252612233676963900266990779515412291793010425226662825110112883288441392588583639186595008756737547270860879647463270837686199794567119617200587667484329843654533897625135437469622248739124691434159472248923224748828454708031871334239407221565673015963938449454556274106152263708278653761162504216516222439419353566807428176439005404938168856092648350248357631782300645037925227318516921152463861417551873047934314395342914538063516148430160640111457245538027183424837603753662145238180217152055890824596565049303990344302383949035929124020344745278999016190442404885946340168321024162426019350289327725505053795278749683721848290296552957616602556236594425738046482662084272308829053707429003769329485690532172375314160418994982865942254182381467344767213027403120477361821998060700190442776932967945000365668665997218482447836075033997936514781670685273399474402690102177007241381180759003793582020468672247680535028927145792271444215301888595874220124320417745241041132946848348656050586747267517550305364821622275070352019431660051161942901671874696659740860534695087133801163528426704757354326621312541813423636175315351611590231483728005844276987154400588046327182474836082410570617092872654465248577570903917539468081666251378583683869821409690212146207672664413239157054336143076215224162057533542932479417702993707292540302114791123186346959369292731676564191924352814224546660292800196815595510359156241365940287409968520760123928505246384287309884718230039356797427392838769056705615703648514696429127218901119131926717330522843103469000886275631331934194856538943489587669744482099593283891886796906124203201168935107215814778476643737427481914956222025386533055012874054220374080789016486015305137756033747840622177595508834056571612280745272113417100427693389869610569058630175843942413314932409211670492978027542502641598742715424748173569182666633)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011840789780536690616122512384,1125473186451626877995780006771354576774523099680019467,10385831803405642649062245852812307,696981374021653709050014098948264025003028,25962752094399687247816819125556246,28272977357810806364214551015722444842312118167202859046741102459207226392,28272977357814221622536981554051944697599918405386372311814644225698370585,3451292826878535194364097373567147279522646872391582572214449744057370,3451281304730214188693496979496241463071160774316615706887609482417179,28272896464806969100271765997729303584991517172979431421195909859344585756,28272896438478695536586222002957923402043685136183930649817742428009862173,28272896466454281953321263649833266028537315930901169885287236141533041694,28272977357811007354081708780174704683243025970364398872309699139727201311,28272896438475883051687863441071069046975949285244770573927535486341944352,28272896448350517554302796877491420847111162343716481727291734860160242721,3763492480381408751883483223075,85080409446555291025279223808734008357,85080734133499024581226028607584113711,32174472690159508329520,34535655962384952005681,29517817271173190390834,29517817253581004346419,406215605132538870822868020,360275537912893099765470261,340930363327552033328272438,442485446296811935570007095,442483380261475680100226104,336094070185633119124132921,319167042135229309839873082,355439244482743809409619003,423142632912737698654917692,423142632894712303955416125,423138205676134613663028286,2505817944724565500779637281855,406213243949297436000261184,372364058473490014717514817,297422908529495076428682306,231611567853191832257075059386446173349782677559895210197733374424558886392910,1267801729533547841065361478735,3763491271455336935668464653392,30506011840789780194313689543513169,3763492480381408787059264885842,30911660032861337989466484223644755,35049271596843900279592537636475988,696981374102595161235098419262847787504725,493256788495342665231176790,493257378863210619048629335,4248752881947676631531862561881,4129915477421837873158001595483,4169481191609535217681524429918,104430670943,105504937057,475112864947218479671546979,475123491568991181428036709,106578023526,107654583399,484794307758040261008233577,484794898125908214825686123,108727866476,489619974782594029768021102,489630601404366731524510832,109798790257,109798986866,3451281305533781302510228947168914150430830372529660426487075653489779,3451281305533781302510228947168914149781793265212806972920763612337268,3451281305533781302510228947168914149376055941456945017062025849672821,3451281305533781302510228947168918138277077004106492501299834504811638,3451281305533781302510228947168914149376135169619459281399619393623159,3451281305533781302510228947168923455189060143769984116528075626189944,3451281305533781302510228947168914149375382494821576076577349887562873,3451281305533781302510228947168914149376075748497573583146424235660410,3451281305533781302510228947168914815207087541816810241782183803950203,28272896454934745446046012739897292061494260588847305970216989077214794876,28272896454932736626371117078927534206477519370708146560547129669456958589,28272977357813015903995475573818778147758444699482295534408984748570383486,28272896454932736430163795535207744713018608434945940912811184921804018815,28272896454933941977023883244759521080448089967931963611587928884025169024,28272896464808977993506443235533763628407619609537856587660311742248850561,3451281305533781302510228947168914149375927195692859337513436340753538,28272950397866348753355680906803691128127771042530832365270419246574146691,28272896454932736430163795535207826389426651432779125296591721038020023428,28272896454932736430163795535207744718335520418085604404426413162925659269,30255578934535570723974,34682797512225863111815,4863988760683451530,36602663928806581245067,231611788803449554239455139675585216727600068784778224528698158070185619035279,3723877189607998938343701517457,423138205676125802537522322,9817716331555491812103613364081813,276876482852898319552910486,19797969280834683930549271726265496,285340734711818984811041946,2505892906980809614469024879775,28272896418725609636473870970047703265797721746471020449752627619394688161,388084079742198385351595170,302264220284781501363098787,302264663006639271734514853,231612120087262679042998012350674533038345162374070690027551610264369362834598,3819512132756706474,25962752096817538851023880478266539,2416735833167861145145346495660,2525695107773648276458404779185,26043881732822558899625518589285556,308312981777792936201655477,3169321156518168458377012188342,3763492480381300689674971223223,15543189201551150221590201534072441150246888490095051778966681963843432506419290051768,1897361964184752645777252168995606863105591216189803139957867936080474870903674044,28272896466455085422355365766384051766289816825772278324953965475912422590,286545674791597047582168256,249913038346299138246847887147439756483,167502525477800362327216208234809529542,1897361963080217081173319803839476754158748354589306158319979073905436006389060807,295011698492852656843920585,460619628919076135833965770,696981374102832883205835612903788915725517,1377629194593401295419422526826369738511569,2416739461273719753907621893332,268409573888093161519682774,478748793378407555699512535,35569592490168375710937,231611567785795254388503503396158561557002869585370020017756134385464996992219,2179039251643550627919248626908,28272896379232495728318855392512694220715733297232858982532812648978781408,3451292827481161492862493994131873503627593499375822808688152193996002,1897368297006425470706729900566148625063386514234122076836289392377194665634370787,268405146651490075722093796,2436525944407211570107343934693,28272896448349914854456485140721205669081165045111637815190344716528850150,3733781919438559667073521161447,15543204035608081514846995802722686757485366160724974865658219735747718375867656639721,2456291877425353621063954339050,2179001772729533281170834887915,290175256011325970941252845,696981374102783355927101626065837685740782,19797929666752836502499743209002225,16950613574683404086865992612748328347095569650,696981374021505136901748923785648957854979,3763492480381300689674970961156,2535592586705838537851002164485,83315049540807017343475764127626766108254620751114,373576969906822835255121163,625367261009063525255533205211560501327004936663739599424392992012,383169562540050763921715201009101655413551813586261269,696981374021505136901748923785648958379298,83315049540807017343475755662341385107510759036221,85080409565402373451361176314947867980,3060342538067312729345789695309,696978715322273223973710376501422668944720,443691420259010822885676369,102285612370,212794558696989165732795731,2535573241531253212169137591636,691536856150918693633862235484001953682774,3723878398533656513547049145688,277153449228916991009379161167478527322,16770857370669050256152377948602193532389823837,2416720116099134432634810799458,2416720116099134432646621959523,137392350042975216408001975741663647837767165318512,24015571418791378763220315990955378,730407740523206884756173353980178480680405109604226429,2416730997464582686614689027454,77831563905430719480449824596855048864452083586439,3842681951956134581177951196552,305336926041173167380352613650516002301246059873179019,5709682307679990462751960078178052320597382541,307092543226093552830649742,3763492480381300674281539540369,29856974723800044570495395517994386,24989077562165678022353925388539283,10385831797359241744817104956593557,4159633292952730481638818846102,2436545287220307378776486647191,2387020430027524740010880669080,279289906678997778231399834,3451281301515994785254670996361631942777390457244007964794836166317467,36601637270827585770909,37191933081186291553695,3060313513663706087305293993377,36306615475246240863655,33649959783549092664745,3451281306136775438849452973357605672077207963476602558711849385137579,37783490024808610928045,299847992139194520522986926,4090308651047897095818109195695,658865095573719212305854200108931993081267,305890702469599640033039796,9898816217095866442381053704082871,3060328028448395935792596391353,2337458098201018016701543388602,1897366487754882841477251769568291431719560810917364672453076009649510173224408508,307100218566825491315856830,3109858921414632362678089487807,37191734672094974875073,2047343430893508856518516177117276456228290,26043881727984345999176293940336071,19148892559436573398894741836928456,317309547632615659758158690172641915485339541842367949,55830334508000149408110771583764796879,2268127411667122595333709862352,593522905270037535316515603550956085777873,470287197976725500236961235,696981374021624002115110838920198847862238,26043881727981984815934859117729252,605605136940769452713223637410405281765065699351088590949413098986,2387036148129485344003431273963,15543189205173187108793318547021255202980945376505444369499228925764424438954863367666,4282227697371994104678583400641466611057956344,5397335738024849575049956514012681388129654265,6277844127807031779697785627354494780854417861277373437439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 191506338444978128432384900281509123487850706427258513461949550601610084193984428325142264761704331968547960591769932436867234312457468526795605836224016614955766113173466477917858257526140500990957148037554674305579905298379111378160959331652968079073770860277290364490041516293566147573576294189194100215656299560039810260559555402268441359296873159961326105720854804043302755480358791636904185496279340708776952435909816506257563990967840363914795855100291936600727141314580277192200587835697003028763223078596008898566355910739037296455915915175448516267417893825795018918151561683852467451226835249375798481344913424343766705496829380435450873077300081451386281090917992011710767763241699426986306974471248793121926128128939157043245536704008247464339242616489402131916482421694299240923626948248837701210737779642717387460165024151357660014854179282174098245092720590191156218405477589393606872843805277173077478006012652338436869557408263212418882184861102183502911378315598114362396999997691131300375440236445157852657091157987360677867469875269781895766667285858441610747038608993493169469591679104183318668450231216320158958664299397642090237642552656162793897370791990276671690794954247270638582134547753576281320845401764027951784419589254172342157417023671923005008072488021650887625224154854622140665437782407957402476705673574100435476987438079460815886520834853299539636895864356196572142695674549726956619967531236500446413019976662556291598389951561340593071311370732707564909879564703548902851864818235724048470335402993125517330315983690861957641854182683859576131641371206251264533961434400293180516832516729464462172947044812287142045769679474400984955928194897568083598363588637881974561475597043502231054833964031019708406952084803327965035544657319107307802905683911296315068799779060110778775540521150385870567966472420753916396059478833871180641721918529367860474483934644876191053934039449301233547465306639481006990115344560439351082039074541733734169826639490057340490126897573043139119331989958735274789956731579037989101232428594317772374432453143136112494436514970087005417353590890971076818363634587097366338622394806307840865293224757870356893198386582175576610009374589102533782609372843526898717702993923145897789671655827611972891414802541044249999420685415261057276607042119448838527705516588977563444010525558142810486550514070703709089892924196738818427781362870392466428618206488832259595521000222688675976256135741355092315085482259318660564706545028212575103004104301171015548688257293132596632632189990130934386926425212414907082914257068042417665460684964340400406041690043176056670729291681910985040727795286453491609764513400745113101389074190206754164230294155352585318816089644595111601049750933707267765861054981039161325396322713531206947242130582149729543779128742600949006927041098216283815740332832691794033806746092005719964406740577000214066515384364121965614128427086494959135765015644291551750271956653646849784504789603967641314830231218364593994827473910780629708388600059546084019038972050327215441994730037863518470845499049996269101737457302380795392944988281048386066497472696850845400831933142048130466857117224517532586495871652396305307429792830359006787637038836978339871696024149690561134262693448584097243395599210969938849589228520792301620009357099622661263372317970872858584856540536104619736612430003356093913784209433832807896787872370445445986251984931101782051821722548786843540762509345309927616873076289475616306971282061740384902515021602508171203848196634079164361978977357829975594262952258738376459047753432303992100618268203615743747813224204903763467531591478)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [22392978635996709780170508754621956,15543189207887285298883006093712036190259844433726595313276188688486882243155988518413,4040787420632753455921579234838,1125473186273193690495435806302118689965776031868655130,2228552013379490587304383485474,4129908216044473785048301180452,83086567542033778560863185592665511464,83086567542033778560899223189804324396,84415795537766710180801705832625772080,13738631220989491523634074472511866071485290036,309522645611320897482626614,231612009659332651336212120547086786109455097480936748065848759009051000378936,618735427528740226835340080152481718873680600147093658484227577413,231611567853200058172261499270912391129380271680771870965216695890243333592650,5069075544815488546660674383044441702711709098806769410639150473942608,658856453806637001160085835856969646347857,960849642022673975948665483648829238637248178561422947,31878856388623303710310,11419266602074200938909577917991763968499258984,231611567704900604645070357910788920156501167754769928958777380980922348672617,295011108088942715088803436,2535609513438380746313332135533,85080896432399607344587011642351162991,45677323562231731524274072920384882694458347558512,1897365583129199154918611993702211918427929992252944460708010696987268063280698993,37045314008291889780339,295012731672674566862411380,263883642161099218228120454721857394295,168831104168998273441974265222735894137,2069121502376488532262019579972065099388538,114321883712410851132480703173998286460,85080734133499017202366262940108363389,2337507670653596706381431477887,696981374102783328122250460749541778822791,691530869837734347137565324262945791809161,1897368297006304137781284237051480169449994632997943200850843214736576407107737230,1725642299276078537164300143813098487054235093021504174570319514900123,15543189210600278656779560357355129366450545697963784084271239026451190123058804233884,85080409585200949090504828480282990245,297428516934256610371114662,2297893588806168727225953851047,309522645467177110828193449,1393956766192847474210855611192478591293203,2535592586705838493862751409940,383169562540012664923231360273902194951126705563965230,11062509097488693951017125307846798991126665008,127330231001707671524502703304275732374256851866591164190837180964294809709432751971571539,46773628239744313527061567220150364520458511914837,93547479476071523639147325544778769335245566056303,3138925056693471414399344230843254623861750394786042287985,4697656369363597546028227162078135921147368240087914277085462790431107375418978488086257455316270073242392464,1388516896887678726222996641882120607733649,20365995605281247586097345128961942,173312929573676829077785811538892586491458213106193950226060710296156189660139288280649378570277292122319098106053758537316636595,631633201055779883844005971854961755232181,4697656369363597546028227162078135921147368240087914277085462790431107375422872740440719518886794543068289000,8544987155382183896124377231685478094304443365595697351208268905851420631482372257122945707481082,303472260534549017392715772,50423468332723342449409234024162553123956804475394555781257215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 43940729261178025512555294405423376650457134657750473310527752596907967921088990630097956218640886861295415620670801315983922105341783652403487936549839712789820580978791195420170019485872975316123553760291222692008577674486048766749550178897406034187529320633732742081445875726413485732596187773465242895658103745654408155309057718385539851561579654450292584681062285308765573915064654473105283996741591914769041660052611638243021701138438575341339537219349996024800857776403024500073267627896921990320268750024524324859369290446968214195514571622960453289897784526637041904392814551598623508114671824907543687832743376015722457421861870558172642437320248777858341504255083699914794398881723713471038862455071094065713554391654614657382560778525003741395392095392665103949093032744589937628727681764916618931752163563990763549018599962048618726893648855951824480373496673116143853441081632327796663823033267621502703009839434678005823192900455610542102595015450740212895829079510434033588509654269098126611813949994125276298706334768990476805875454974570044985983056173935030328294189137194818578988320237237501002607629177725376557892616696753758375800401419114518956402858039035779826526635358201628676992980517267921644624825891560738980728224861436037366565397022295792148454055565043387457770429368961984741772670377346414416432912322648826887071456451582870689517032931580827987669174177970025896214899599899885919635499031513155135999143786783407218875099002420764915277980377450336433765523069724797400635730310043902704829184340092451703845918842709358513571754784535171462214960449132878806984068288495175760656045634920022335698741874637261934714594294759078970815031655565662202922339295206124051322846701947372153237913123152860520226658280362357257495138944033941406366517569236865947316935881120091790380182327159709123740499603820153941858132370346130856965136982115877404666374699246691578907370396027132925251705535927391754662760860803144124703673897771147505926598894518660993284666485419918157312468137940866584355705313352508399099349340247816882884960949398173773784570739970178504116878719960912337334166900337269022783282574295070738796955539206385851789561470218694706636196894667322560141316280924067422124816096184345241240878674713211544033385472123709701963758530205275824345306284496067336290020033374021240973071075050061054218156554789069025175747527744364292053558828769518729473925226785437681058534517347090435259578314419435384270080628431956685004287917638468203716713082530236343485108995971219437155699428563672198003365555488884480031191597580019664175430142029546226951541761507845656078206144556420397489324070061395620556701062063972591588370990337725315955596339313388156232705883765663427772011077458544715501084113495558802125155508411889227953577256535892948732062824454603862598125556436606132943983758621065134466661898384228925903636570905043291443857207660183706280101896207246165883994629658925350905915127374010062960526753452530356333)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [718411366051138061748511401053657867053705145410164749,127329805991009021782089107696938855556580086295565057847670817134097155144603674803640335,573444381025829778567898823495866201311934599620106723277034032035047287038449520053467707294268028557406,5709682307679990442941291343284903423822796906,1350403942564537833399225782042702287706219,1747775317402372344328459111946112991107186,5709682307680071592390374684877676746204813428,3451291179365035472884675029336055176402210321205916891368195336640649,383170293469302626177140858710095449991747571704699042,6228780282137381445522970502033270752124913022263361018055,604413935096909969432821738572785043839221,8544983081310231227118732991751373930938367719494734244705991815475728856647587544118940958398754,37487080986365644446002,231611567934078254276094141708957772432319267716420895748954197806689316444468,85080734133499023252970383310096472378,20122596786517113258000764537805119,680639844067660772995213827211660831627584,1897361961313127327505575818618904788507002916920364915064998593187983629529061697,38483145924898094236300906616864982725297061938744053472016812758090294499981304258220085586473814223683673070039,1350403944430539332438731522341208832809434,1897361962638599678084875619570311153614894844904248146416217781842925553800124892,4697649649035411894079700514754026211584114006194543552798655183158545261810408217220524321666863805093583327,24096770406033785638477357816879588,760344771921482473096573500121287231568264078715820518,170161630585710501911094837106392898030,6394109366156343307095660597359885825683226339235846183756360567299951089660736198119290457447571192034184615241729954367820523704632804416607427071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1364902164682951212878822240296602542263094196234377402236078851462558052333243729629532018637616408883319800882085154682741117589978150986224199003676604733150759188688017943940145148702745880908054048013052611993197923305223332735621030194363937891352568810603139351575395188445191333538076107059648841520162307635210370593967343535828402182556469005369565061911183997885571675693929395935134985018546794099617742804200201332440745431543717008050062539956655849110475655867720967142091077898525668417374702798518225058467585337174384634199992506665297393756241170634768349949459850314465705216622487110204615008464401068248537814443386795211788507938534394786205580112310444361703739094660539496800331798346130121304510782078959045634041547972564077463112211606494772446471317023737391783455320814025494402157457747853165327142293452651565602116824008526232552396512116374811886642412516825972512251923182872410063247871958633147550087360665612899311462751260496311033139433222775331321517967544736290897670368354972549626191376110919532428168605969669374058525795123151150783039710839535687950405571648752208066619029639277555124655344539884343693071292392788109907688749240270831901636782678923270122198304437496628244934946886710258735656918343509913647306222162099395873540149634094665318130239625935717016136956515719867715576286628192794562168726191509062647987316587058762630136818386969463811969216519189792019757429801794461562708374645635871610211411146231939638131881596195710484629718467121806049128354764809429794223871818246331336973704879723458128425324048776774118378373458979106598724130721266358283056229864461073298283629014273826131682459311170518528864778691786472549537353273134952186473870214007884229886221437361268304166979410604547543689554887345881599555914878641189171015932169666416398822378425103870994045677994858136541995746939620701083931691888865221061934896953582981309667617590597588371013988718502926793689000003991446137341838197065316703439367817346060129488022231510722996737536155145998087365586094253669728204253642050593479604141638976520960566754227709385720091750977614197716384093292120731517212373051985963989175215631262141980335260979911420622614211997344763125249904792897485743126072064778756925815468422525248937323001636867454382620958030268804290998804750344633655377972560941428795651285653114063932389718333318803014480997794820277117352272198963743572675499343134873895311874900901465500088731492309990988608868833310343619756210397625112184608500081767840118623831175066803877366184962600495120058934630903350950334960365288086650420169842408983992416774053629487926819391431008846048535341460647397101188867618468915176008727128963189731420782927561423249850555002961665942311423379979975927936111299686674767577464253801373321429385879998464565300331959432)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696978714185903634628921937929201616296622,696978714186309683797953633063040772676271,193450712655572156818430646,20122378881261805460403184486062775,20771574470294229302108401752349370,682521274089744608352207861758344638988058292668111549,421298987810621852761597397817110647597369042254928213050980768447,34831632655242214120129,76332696027358731559641257202510552594109107528916596548770553,1043087760396280015768799679321882359147391829122662457695236052733614599318845503324671646647,277154422952952319775224271699652516811,287752387290192786959342541,230931840732585301810027473,297428959638095568348847060,696982703574217583366856150860193460919253,25962752021863400093072131648691158,231612340943167170110020308334439717169097305934814334225055619103866351459287,46773628212527706754082531005969578700744889146329,29518339723916216671194,24989077512599129068293971209984987,15543189205173297132327438058640720266786035644718174121607929598334722523469825645548,70000301112567579656197374395584219305385835297710263304386919086782210470910504897921897472935795700,231611567799275229931961913150757657074978178110141910920102254613204229364726,278652987623747027974397846472690486098320327253635473135267532000768646126583,67798417111835799748831868608667917305,15543218856994509945482967634349900759163886116249162547446457798953429673412156922877,87700268185538430659289409540056979928735483730942,16770857370669050256152377948602193535611214847]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 654596309352766711283366401992432537912644123519512020754987117780119727259464551930172962377145212898362895383958954941859159169412685986371671544629315654875602321969076817392317010644926832034891570008304415024372340159060787337818073219720524707740279463415992935825761086836228986310880407550496260368434713596985661948882272975526637619544213143939440225501103008019677281079627327147048693253016288198973154170345723679137472065786193216900687285286521816914113612852878646853240726219664420642038535202396586019486679242631901510327095303099284745877632222611751450709577873967516594721579511216635794323602685427279890297433462225499024409807940430065978847725102504325687948184728910864544373421734351799425717530938859049712844186880013143288038743188125170007859250617706106646555967915596860190929436675344097185089939112067969480256819689030752900170680739542941076248072056509838723601847451932895090492136686967381263488815395234349396333630830998659772188393399813517404895383357890212686054002686589709737497403545586527091685246110444548828606601645094088501343851867858680768057170465090265143783801583306695382886542514037958275269681566780608427365710415310786031818423267025372978027348855739752972880876209664837185843603035392457428357972874574036250089376583329992567880512625391098794450714816498872953025725426620264583535841830863922495073232408828010955259179533000123709800162968840042291365420721338225357934839349099375643880331482777661784630342963609648049350116839894480120931481733419012566073099165581177904559728866201622974743396288354669263218499091744024133707546639961362091072134375367143711591788209199699349671006583586590586301316742044733507324714382461176085900695835158135469435482664386826343136561770200991405222078358764088755332898924504344691842011652318079524619687907542013401174030405747040904327110016836762644886355097283893897428625948826827911812419822379106133776626545243276770130943450939092385213570329870781422716298802382926819459288645842846521349330795036833398308013233915613775854341149026980885833595972774798628676161351525486429688147658682175765691838978213193637493840087211271659845503062883542120064819902068556848554160783402611979382420564114174046965339845796305353259726255440234549303444840633120490747666067146223075742250724469440326393270482525923326829546702824627504353541908714146131336237285969727309403705121902468003043229581143470197672327887105883760962448965244174003713515426283095306682674880054244612055456208800040424651401426059715550540520559452301840816030093363140601998759325762355927622549073902332160878472433900298935201789361950065796072652069773876598729786913955126763220395458397201305515305861397651609306651842144085417871350730888264114688881256420771618863528417044845334611194532622246615530651581275332771618648845383716730533847988284177575577162393127715828548615741611866633824243522656257726656)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [249913362330033684449547792764007029887,15543218856994841242792523428658939237999328443204987893749952742382803328049240546433,555397985947615214664174516283795818290306,85080409585228759254296400410623384756,295010370201167567220513985,309522645467170511610944714,309522645467163914541178059,25962752060549764262578406019341516,25962752060549764262578405214035149,516713542176878468666013457419403722997683510306693115406431952090,276876482834883922386099421,696981374102832883206426034821534257519838,696981374102832883207163850541287111138528,696978715322273238481558189741706977778914,13955308070362652726132898336480483,309522645683378491520425188,3109856503562993133419739552997,15543218856994509338808465373865386846005583786840165948347782980293416215816562482406,10225193418219527299371861103900852836386578946086748232954,2228552017806835285577062620411,4120019202840044132796371836156,3060342529211758617482721500413,379625582438669625524034814,28272896459871459985217270927260713851763277328463182236196786138518592767,290167581445112009000787200,25385314167316786224386,1383061748195031580614631116471180713729284,1862070986719092325309359889670,15543218856994509338808465373865386846005583786840165948347782980293416215816562482439,696981374102783355926363648201103472467208,85080734113695610434880810926968806666,85080734133492979066594167933251493136,231611567799275229931961913150757657074978179165124315919417607924437086051601,1897367392380431705264888995653057436745241212730524091620691354946056731759680788,2416720116099134423836301368597,2139403405589468602703200558358,3060342538067312797528396537111,85080734113695610434880810926969330969,259947093583189105867267355,276876482852898333780483356,24015403004543931401038843736169757,461828554846816746537983263,3060338901991577922423774584097,3050424501049752422387882269986,304684728399169200084917541,19311171596153290128352630305922344,297428516916237797708995881,10142403264401336522611082166312234,35421784130496021437740,28272977357811007354090688246234465750772469409976607715182465189271248173,1897367392380418215412903302837475606820480156749628011264771106299318258434514224,305895130084535885419650354,25962752060549764298607203038567731,3050424501049698372593137065269,168167626213903181131345639724951936312,4050661917871631396599383661882,3050424501049698372587767831867,18243686561005654557808087485114705637470838080,388084079850297963568536897,3773395991840137655824617053506,24989077562165678022353925388410179,37193104124837518548293,10142403264407387126731452154420550,3763488853161210035830299434312,28272896448352124590426770483183849744137713243938791681884821472746085705,1897361962638545761483956503721860520519584640838751065635674943906870000050183498,261155133526676654541413708,24340010752750362402902629859859790,74445774203715787254945616538280205647,5709671416650001251754816520731342320740638033,4327282089772413536474130110647077138121460557721512021107897733946709,5709671416650001301324402345093825744422083928,32617663014660034665817,2535592586410672580881959853402,3451292827481161492862493994131874169458625099735688033408310148275547,2535607095586705468456820972892,67798741600669224645452894423341997406,3451281305533952992894446932033766950253619512295485152904815783648608,231612120087265971860015986376425433919854553700368334585757133344390620585313,3723877189608053051911195860323,2227012519653604516969650643044061765901668,10142413177601617588666006243122536,36602664199287515422058,2357317124706043034587751718251,85080895838114635599865756829499792749,374183153098463745821511475211967241250153042697919857,80427462424200768616662332784906345843,1393961417436008766705761641601685162564990,3109856504005751019983640272255,2228539924121150308230227041664,37634781048553328582017,24339485793635942417332290862620096,3050435381382074904257051631041,3783433712218764044866279120322,3050464403865959064571037162947,28272896379233098526253864499138290389090870704623918167028347135218097658,28272977357811007354069726658777996255576646727383621861799159974849355259,28272963881133504222365696244927197122092505054183583945736109498712399358,499295514166896073307397631]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 121865906575048418862953971313952603868668089953378271616963161417804860177277167415253988429682107504223105745262983822353052141170789729556211639871522047642370446598970770353451218805060087818203941368558193976959414599002124305999542322294567007930039649201017690552680487914495340623774906074927513387999450772271866273305199987293360321993683374662056450460935698939611015863294143064930582810580966270273549432640791476241215898068691065149550451143278212703007232271286390856307899725202653616137069937353353781672992822249360229867494732762461323295302673872706880659361830037760533643899207480909194545026475471914284115651332278676754052827552634497086868995373294249244352745536679916158131864839610002831996643974139390083864563891575924363847296659162148255118866713640599088715216027381491723306119401955975161090756963888380381113973138736785262843684706757442094512206626009488653104319105160399958609398132604910379734869385112669075083116895923877207649899102330107690675006660632909620622820760111387708825327943952232491859896770385606224363126913090774629509162991794591652634473836355332321532558095426318151244750228121654287175857713211548547343527804107054065046684094191595310675482195801125283821000802520873093962983036835337182495122152130485871603136694686563815782240272173570153195724782300477195260851198167512679268701594503026274160709168548405359911764214565924356645912880740200931669062127882545840309933890514526270360984648263093727350783772534229208643472585979256033989143505750120001264523296234027121181173359207355789155956028456608398558560815658343367905754700493764898416924565650214609208808659101671379112502786518057182572894237418972024491597497386096972118517544696283089830931081618694676563300620695912747104122243763167674302196582400266577066751859720710254861706315566857292458137275746589947074726164449231509250069518675260419912827866333150419395689432860449124642204336946437218939063439499573446576381475655288696953600919743269528268915818505172452705433555357415476763557705123130060892798514264418744744491103401705148473944092450120748433179770138344524308829933850522756576048598272882434084260476344577181153552450640448127060324559418780501781282761279001813155601320430872038600327226281601198853044599855156630941212834590693045778758287718314525020156201802044776884531910183837039773600206851493628920326907418191280748466705747265859416896177646353845757283707705818128947787289177993891287864228143835938198099377668834408620968531935899552560109361394318526896713842466949689937484898312359224708860810096777362375019701205560008611850032248080167392334189335677629700033323172176088233594734145774174511069071316788565110523770713357490456549093340227149391916023229508703412812436421596547949231247580556640094930610401441823478989568976806325880780069961513175136641235354192722201154576434844208746456521025233228619360343288888323683579339176182450231845183598972773731309322429177215001981039798303421154576712666046841794858190662097964284561954550163488900648698263675386573243493693252173130849325430959044878953129727156169260289941622171664042862513754045)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28558900518836120726619945607929379,2228539924121366487609947463204,3060335274918953139165031374373,3451281296293102847443098693742467088512069105274102210980493170515509,28272896379232495728288922012013907684528314507506590005866718589315128887,44214974365898902536844484252674918008472383725114,5709649621959030277442704766348045897815596604,2387032521352044518912463150653,2416735833167915194939288624702,20528215254729396253992505972137535,44214974365894249751705042562472903095274088570434,2535609513438380717724418383427,1747775317402065267490605270938613531844170,4120019202840080170391631830603,3050406367162404153156858977868,24015403015424706445376282373135949,3050387024349290319090063023694,2535609512847994848568916418127,3050387024349290319090063154769,4129890081419255752868895301202,2386991415807853988910687592019,28558890586300848794977315641630292,2535592584787124941598610726486,1897361963080163144824939880293001356476305245994634824812518315924305580343107159,302264220284781517201022552,231612120087267616360065390420021687117725497084178438958413726690000858193498,327633951208138468296433243,231612230582627133834300975399917229395318758444440882714219285888197362392670,25962742176372263129407868882034272,2228552017807249618943145877089,37487819466748268158563,4090308651047897043032960769636,362686601186334227162308198,36602754042585672195688,85080490189924980418096507144166088297,2337443590648406740186889231978,30830500685096632955841576960925291,15543189197934966419696592056444866163291449291975074609406131602637513052904387190381,36158464879360094445167,36159653829664943251057,295005647204103770776641138,231611567543080034143445870370631830414479814151128528758812052265090361007733,696981373615926269470767868599715203161720,74445774203715786664649797383481400954,960849642111876933478133627627552865785847847724457623,383170293290662524400346080925110632539191517112377007,2505882018383210803498817298096,33797732162838648168117,76533195433056096878322602037990661079392422630375651071434439,357850307612056555664678601,85080734133502650030519299188020518602,3723878398533872664338930376396,37783490022612004642511,231612230515215748634253318459274378974269575916443664558847090294224547946193,459410703171492704633396947,28272963877841088865384853454978098444182544510053322340515726314297040597,231612230515209165009085989376115483555577254173261131093181562191978318208738,25962752021863400147132925269548771,291385954213784485354708752,3723878398533818623342425710409,3138925056326713173724117194342612265798562028425484377941,696981374021653723560518189300762537140055,231612230515166374457771570492873721482584679666619185481134325160510009319398,307100807313237028031864807,3723878398533602450560311926760,307104349142302925967630313,2386999878141017338725234253802,33832128924828120125821589575049195,24988770503469386293974805406064621,658861772179052696507550256243356770541553,1897361963080257527678753502428043277636782283710943604497916028660265549973889011,28189921964418323652596,196735561181581219042491285537764319222,3723878398533818590357076353016,3723878398533872664346716020730,3990246551113772360845441786482078061160872644795933817364693527961599]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 73554033046549251044630276012285826467879950258497982290860526586591838916515443658676172449061193522270254126262687398252392814798147587187073225064983836241726380080635165453204725007151507365529966910333316540658953703793153477547466496788692299018026669562280009068669904403891964710796358724348094143239784157048477083630689865023266991043817911500163328161325753656236926360959958624177310537088775855877235794235692221177683477482809531789254363073177331592326872690186635412213343356782377814744735307207586781786390756768380223103036993261135837061425395219653456527037308612309774299184376398318583356997652612181574499434447847450506916258710855059098943408633640135999802980217390434868615932440899040246300982613446750460384871984805585141307189967099811049727185191439813582363421366635836130505731390153485760515381179968408631429963016431391937277710689983908874717598280410615336788074871996907179661199711759881656017428311220660987404576452199345052037315043425025825825625509021236634397523066393104659856519668080707156707318811850496631297789555145009307650978483624942854083279588015965474462732855790093997757567799801834912586435530202423612940386864029588227786282819586669202988870057114121635116358323376035437551720764890511995243454709006699109784201517576380296438607459251345836775894453282817415381602108215597411840850940089910369857310686646639543044421188389623114865552033895205159750695786447613962758900108091685986296917435308622106742623068404148797485132047613459261786963818527379910043893092180861060934540596682480247714788961254871780109892729603054635382193423370341911418829230118252747337545789717809459691821746967898749680668065467769197133206576910174920620807828687274948520911560234286547168603061019949590325634860786714074857617434296396225287871289431648675121823215096919194226726690695277006370268461416939118167655110516182448161223141110138193707511117123991143664363333767290219164891754521898822344357905759954480293450829892020013372319710496178614179357253340108644543824964373911889815706175931033549587772537241995993710379321726951732385054443954962336618001418603511500209046301990291194198219675292950761266714456443800928152068561745680399668750138618749322847272920624554742558528465123795071281477833199356230567375607726964976182850019133718883863036123156433016698720838439603628750002301109289004785862319799397084830731894020669171438446904198004881724854258633593126603979800141389017447980821790239789962482187845581985518793848234859997058494269507460250549999114692429416076693595391582159960976948877287466632352552895512378461283573843110937190756209972974727959176331348709191183843778521069318834485535147085007909013638329977036735247279899350461517204791075632059622316033186118425258290379964229536888521188906144815662628603334873721365918860680549211720156753549535629122829825177963647853465998007071542390720733371448756028222911134003401753729084304743538135106210887096827750705826184005357247367314908122658522483966978679661251168614722718120704146797084261541008828268916590669100226)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3644784427818549221708359278597,5575845161403293275908102450942037030537994283,33797822254624552362029,276871759909884328860098606,162184396411408589521477366148541587504,2931567749578026543114636861494,1897365583129239558629276042882125741956583477766157368663394338464807990135136554,3109912127876189892110710284587,85080734083975374691255843334925361453,36602663981589582618927,924931777783629687219590047155542843048823326352023874,213351479155282402505389974711704527175,30506001937269170547213320898519368,299840317068524611945898313,307093871986212386994331979,15416473566350498960768513977295182,3882326258719940343936451813712,299846662153929443692814674,37488324131594596032854,28272977357813015903995475573818778147758444729192856477258111346149368152,307089591747032948176331098,307098446184188333862723931,307104349916928658944434524,3549205980934087005,3927605124642087262,3451281305333208325032721005684932985447784339157532238712077804314976,423138205676002656429777249,28272896466455085152546354086156132544085020629838891673121394775064256866,35421856282648058962275,37340443892473248227684,28272963877840285200203294729006553593267548042742094504923890464676847973,2446390774370756483965934051687,35569556421802632585576,28272896379232495728288922011612472492218666353004827484532268918901776745,231611567920606510274165222254115191888828367009924781034290413470366535983466,442483380261466868974723435,459410703171512495842435436,276876482798848542256013677,28272896476327911898937273157697894964575821276760872325333688427672969582,276871021877967608932835695,1238086335986419210539542815088,2535609513881102575493447623025,309522645521233511772430706,459410703171527889005486453,2525689057093207387048927240568,302264662988605082016063865,1990819170722482474805971329406,454574999820965605759787391,10385831803403870950976639739404672,1238086335987392001253194375553,1267801730861713414372449493378,10142403264408715382376749642064259,3050430545678850495533756326276,231612340943147421242823113398584534977213572334772401794057417756838034612616,2971128636475674098945734386057,231611567758820498984222839651860751664645610090652730290899346197441196007818,84416120135592052156078983861213897099,85080734133484513781933751926667387276,1897361963853428382856608242950208964484167903946127719847565613075072168760385933,10304702164991478743359784409112974,33832327020622881016240913838645647,1897365583129212565772517745818208770652713135446646758586770691835441005940646288,10385831800987052239343518724792721,9087618921352024811390322480587154,85080409585220290722954977637754511763,249923746626636680276808656936198349204,696978714916565619247322701264044680159637,83086648750910034172654521025814077846,84416120135610193864954839932163858839,80427868191265308566993721445680718232,85080734143412215417198796830121140633,169496691514600756586147933799960256922,1747775317402065271117677877687680408789403,59819560017913150879960194246011724190,10170294133399294109292869080947827729677722015,696981374102783355927101626057038639702432,5575817938813371564616359048522071755047772577,1137445807864647083870656279453923267145172274601894306,1248192555934793988723529972610682611881254232887861667,63075383566513484944581720876392056029989186905497731722256804,2476152119350389041610709868965,696981374102595161235098419262841076457899,9317956058758073430759218042018397655946250032988809208242,5709453598047630196519314090189965456724238771,2416744297419774144188359549364,5709671416650406791040807536877809832194744757,127329806013242912277408662342498755202877211675247503768414769068420493076256151296745913,2535607095586705494857716998586,696978714916070380360382073191302124806588,2060180084829140869595927847358,231611567637443139492193811803951767406723688353594126330191221818284229730802,127329805916893939063148866038419294944398923864969082649597047344333561800435866358718967,4340551229462546768693467871904442506749836546237262471679]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8286102437239368341264597195234934045955829976391702704665019644046199201254589919975641456922140011986850656898767580673707336757322199490968577124778736684174962649076074884856811194932711421015570093509991804353731878756487213807155636633676301337047091422240557810918578101828954496252547710056530106621966419516930959104292931154482871880493032796086522865937655072620884144574494179362348629710994278679219226499829945311826448837620110225640834747698970860929929397745919720227298579680672772441595482242454079118492968497988085935333519382421618743840891814986751504366844134248809831542143687310483034820273592000029574241479624320564405245093638742509488424098119564790686975676442296264528881021301841725225786937231953666800921161831402033139432334218685755839166853131739007764840788638325757908647896948373311388595732971188187659829425812287442678772977945544090396436256981464495919977354380653842133621270556860349448569353600127444429099133012746661785280431518127980308697446193463923567058401322557070145508988978854782951735089132831713755543186753259882752628424751763909527744221214584471577987019639036954780374619584642620969153339935126290923292104924230102677375973912583699335917001221891346755479619604935511931325393706235887598324827240410410127388393682271379744318395787056471644406076700213186301815365265087826659454738712139807456086330126013899168667618340421420602280954435832550009393812754406357768422486399781287451490464341311579390058044638366423482130896378453925650212080142646891796406647575718972944595090288225282020854915775746071710806000892844850100916058020906145480605891838116367133267038207943033309511869606061852327394792388414418645638823329693119378083347248402977717149044803008541848856860919504401107173793685149552020577000088013347409501295525280488440585285338178098813523480503376965724867286767233059844801357421171988120377597571918217430886790971889011406558377347525488182890872175038754079473918266763048660524453867954397326375636132239395995668792688101133596323211620985887497958872243311127816134347717948144374218067082283426367391687312097901872446210524657726101146720251911787662280776440406562719386060492395301588207841639590439396588420995867785930588836771974052130495832100318321068694870966607781561418484796146189658181063406837193123118306956616584122732651205543083045894734744074184833138028330343981143925257382768313093014054977814863465102308623039109618041441113280309351723408253729856590132134630565244883714062504195989607225592121268818282637137061228007437153564499962771888504463331342014761121313018204533721172728499450107124425406070266292010296195490073348672518129882431763623425861654777667771481604037888954935813249940373625992573292426308996196204733984375677826623949076072256639206474712126606256602211945410742854653888645845695552159948576968336102471367560167961163820709850487184381934541627442680416063185546791082830915148619489307545412265366098792316446475448837396317864613123987641411954884367182062292647017514156561990066612235402123930303102961786946831083321861021392206048624518886397563455897244753151109174833348761067095550662455966364222568)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [308312981777799533271425542,85075865770822369042751486915555172922,85080896392752877563080789304779514474,2535609513881102575485661979331,2060180080992452322431118811986,84415146312492507355898273542662562646,691534862065506381993547226121776928301912,279289906552890390252823385,11330128960806813820256470985088953085494338396,1743228743095197694121862144862,37488107697126567355234,37488324114002409988967,3109858921414614328486222701416,37191734672094975075177,231611567758820492555661484013484036548654206687413174083721578018268431459182,37488252056408372061039,461847149182795861154800497,3109912127876279968501304206195,28272896446707021694092762918508101711805831431558602510201976464786531188,1897361962085961158666718856937770834078876228020488110960027170410128818532262773,35420847241015636304758,251482546378121309394871159,3783299521305050677263940297592,29517817299764519412601,10304702164991035156725125017772922,3451289536472046850450409684193508388926662762066605805866019040732032,28272977357814221622545961020111705765129361844998581154687410275242419073,2505874764828293120124231492483,1897366487754788458622633918293331745940439051732645383713700892317631913292407685,1897361962085961158666718856937770834078876228020488110960027170410128818532262790,139587679539010991618061380283449617961382667723655,430393531643407235837731721,28272963882779007798889756132913220723416530472272965241239930830888379275,305894244640800547561448333,19797890041790804217986280237179792,25962752021863695295038106232693649,379621450422038109479052180,307102578525087812459996054,80390975988276670066457851955124010836098901418910,35130401162714250326662263813972895,17201266186720526109506817352967072,231611567785795254388503503396158606169388283914067366041448734251775853274018,15543189210600278670264473016743990335143500347450944736604948274387168193396041786277,3451281305332889479156888422543265383209282496226158771669897680200614,2079954478262417324638456095655,2525695107773648283055474549672,309522645611314299606606761,37340209683300512244651,231612120087239639567979228571009016077927587090125256373929512116970918454196,2505855422014891020492617425845,696982703249619783404944207696114732049337,2535609513438380704520614159290,2505855422014873001692840207291,3451289535869101855735775377073725640557061226864283533103506249425853,299849025319003227543577534,3773388737547332177506926928831,1897361963742811667371603227812184048340867570793875821006294200281172342849086402,308308849382854663074554819,309522645611292308568744900,2436525943521749829174854394821,2505885649293406934004113482694,305892916078840100493894600,309522350283243135798518729,85080409416844729344488270072202437580,160191284663678515975019082391260439501,231611567489179888270222055915760189854858877503322431394903473119797011489744,631635859755516942799583328910709858902993,231611567853200058775598878696349229942838803795546065071374900525568885728211,383169560621908991149091840032848311675872798493058005,2386996251363792715004487607254,1862070986719092312114951922647,3050424501787622185336264336345,3451289535869150934504102677815152401916835022996478448074964148888538,28272963877840284930394283048778634371064213121141854627944461420070904796,28272963877839682402235364201873899839143764887019315649330956085788353502,231611567138677543127071657978767841187864873877919400782925155365842139947999,16771401888260292465008200579203912894803911654,682521274089744609681354678340092832557003278161814503,32322569069099636368360,2047307549851606683903408744211858228290538,37488252021223999972335,2387033729982662174168150746097,1897363773877858745036799314560975454666153962142053503794106497946913638615819254,36602538098514863563768,35421784130494945862650,2047303563141056075351601885639641086567421,307103760629918017554523135]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 429988228134982529413981306039584237436241038390866425343583357732968362006903892917674620447614182876294316999017639387123158792888998755275172941810744828295547975925038542377376785153785403986167000152026322896237324846722559768254145540188524319326112364302938123736576464828161293819652278602362715876508286121962239741360602823681321825051864819035748499742195884807233435955209686335913616597118365416347865456492325107821673836742578157163345853758623871371923659498360143743946494222212514720538762936867382520409026175891149687212547976022781130601848318409960215455545317981682184751999537890387046609015241211064223830852655601066811955609583920212193708550392638675512862093404264167727318491483746339868531203505778945656730555093713119392765535910734048153875566652036127182231417623630679107552374073599003144276624824563484467798198936311296855913533869469979974234442179175058543122078350508107868933437841688474102094724032158275447232312079117851196398902639938919780235423331067372762524082491850241069172104828920077314247176954689509199316060236361201583749916222514974824604054917724505861952846868120575412938793609355117255011106598752305859875559612280119937861924825782431517451233189939545859156963484000798908163811576879551599055575533528864779988139121747318751028410646057056295302756124632596852605592850079134494690390539357894464579697516831225919150379528145823975236975034367638558515758031729626486382069210754957660220122812796454762220515445552691675057668605367059957365465412618628576136177369490723513977612270563702245871781801595142106606873181250650710971638868139568358334780540616890058915372877920088423474089350786611548396586226680162425817130409325902343225588644904764877810685231638915999295442688707545787596973521995883663295722879131839082899077262616626630405135078588024009646255068688334062556222757323538965970684813143815070225558208528550325932729733044467687709274027916341647937188959994012090727921531770548628973138804253143812106707533037162599759761089757274586746867871530554390772133704528679804176599217877077138660433521136480457868945814747821497251046482611013802891765252132135155962968536073252588620009254828002574359041062491163749568679915279274469268830248483188902681211496319525791312386361142574397668329456819243103196555723181789316246650750928844010345027062557886239888502620369093876652175754361591843338605722563946680125429445347455004897138533752963618382669413942562607220973966353400100481627640663651219725108808733346897534525300156100375762136029489218926097499885004229558272927313490567649596727157048603513794671528375482478454348637731512883129650161967573319330026120156405835106720710328847180115524585687951491701153274355247602034202479083089182523506696542255319143158056741903437658198007607137532883964068330749703896343742215972224440351519120245871375579360430229707080758926961486697296456914033358679662525106208163465766121920870145797751033102165862849795662674971527695111918835466811464932197803649331984360326383009811651067212531183118734026439902125115450747642992922280253371346095758030081650327870089073796901377582677245797269800621349826570638492985)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [275666374063410497268655104,275668145167014355499394049,290175847388020042164216835,307100806844889060970701828,92816416381565961351031434622148400364758978831367,3451289535869101855735775377073716334743690594299615961076086332138504,308312981777786339131892745,308310915688318925056418827,51428270701567782136247255711488141209087616705565603697009689,15543189207887064416039964137756727134881988168723026169044043481735177901202603975714,291385954105731089848116261,2139381647728746745968543933479,2535592584787088904016773522472,85080734143406172115689785660422923307,28272963877835463380648677762466523270017910307170134158163341240188216364,3050356800613450073411470664750,3050424501049698372592063325232,2505817944576991548189960873009,20528056748832210384516832245720118,309522350085040771729630264,3109856503267827194048520463417,2535607095586705494845100041274,85080734143383198392956350007671039035,3842681952546502449131768652860,28272977357811007354090678746250772079811690234591784068442164267764884541,94229996606,146232605647891251157237260398805656640,309522350535453511024813135,3109849249712909506273472226402,85080896392756504340539633194451150028,309522645521213707139392780,3723878398533368230394339829013,309522350535468914121024791,85080895838114635599865763428180501785,305895130102515090966095131,309522350535468915193947443,3451281297096620918412290781458497551117739031398530455662030058005896,13783254489453086831756966835369917469020562842,1257898213499792219662293149084,459410260377623521054336414,309522350427345129734841760,1897361964405500657815460631595331344174176146666177081239403885023605666232608161,15543226267688441814287217057535188413801135287390102764620317720488960845980548146603,24015492190628864643013307981309357,28272963877841087663803584228430931028370444451071922685939642055099622836,20528215263190548771623417768879543,309522349724715414117590457,2525699946428766116524559082939,2179001770811017847712174941628,1897363773877858745038607316109992537391392692493512371662424933300484176511706557,28272896459871459985217270927260713851764332310868181551550097371375281598,2387020430027470696815352227265,291384329783294536016405955,1350403942564537833399225782042700404729284,164844150140446770134434710692234765766,166838235523039387763835508649670714824,2179039251643550627919248893385,28272950397866348925046065124788555980262817574501311040181541878553847243,2693850619857224027070871643597,25962752060549764298607201159259598,2505855422015125207673240856015,168167626213910435128985185269029709265,83315585216033277548993429352652483041401502705106,307093872184388361979373012,1897366487754855805828937429453047907097112097929923451102222023505019287855113686,35130401201400319294202563600623075,3050406367162404153156858848740,909311588074985828754489002567920862406124,127330170330367304725686976538697435002587764587657951125884781823485475886920319391180287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 232826284615777853738072266152168209572319211110117528635553028483116684891578808378209472946550524683290525169737554381248703200957210077663992234111232770769563102767001049743678969873944157827544846350560992649278385767927514401079595369580157126528521086717235186823480049045654785965981369953640417666901799100838541124136378318660301351641125623355092341516237563602017602451305891881682841636667948041393913566457194742760436086810489117947793244569660769333116147992560681135048044608224917075436146946520977881701975226589755077376884279518939677725877498880423814723439210213874400027439076225686500703363146780389308493920184546512327306998224978138328892918975814035054961229607880802698646628260241761642913608561113707310974027407854059610548012794633425881122163306310907012743642192115205621012056228112555972424037718177619551702012534655795349572436155492534667508859360025637971400016367078370257891550417012471094150706692082176893846598490552223377101847911090581556297236974986582032704764217000251899407627327851769191327798942381064962970377720835285965011774994798756843729694195296159102798172859420093351696576208244566533609004796247489810628291231210987819750078730287369693352783385371915172846272884567910439693779085988064410313421574737002663655860977802909321069149941456442895564098859208278818245712134625304147592419508882722255084198022313736560338646600453897604297898976505716363658440628228068179912559199311343314604718329789123274281861704355288684138422309473398431354094906548520680453293153109631634332867036999011163617012453656401643043148283284152729813120321497287249038348283223854180772968036245002334286810486269235391047154285947875264229042892961803327127962167384763445251632370536810319474204162090486719960073831873792986099753679924961846991141789541923286346098668676375795439263939548372143685492262100045710121686607864102473143434568077093093092813482341224711421315562931104184985636311367361433658693450615078509438603323331767129055434312708550010376363175537283862089309661836839010382915626225768556781604370966636380399659958342935188607521987062218903393358130527391701883739736347393572894535425562162269817976737661439363675218340198539898972547126567764409459705056588728859848467731510536395753330230031323016359353750958905828235837174725688260306484245686560337005617255741452755725579268788682749581319760580244134499427771739595768229101677638200235149038190183158758708400195510829011364777712750640934125582246184967099636577613450906321349593335497832156432035934367428621715024537158014232929809031741699577048860343010811836529534963425297625070945010962412335941418600535609881639065327969354300967219625253373870982649186563422427741080164426561193452911741427155031891468660121628018405975641477881482246986491888600273311034306163184397327652163195249580992449650865422182601351731784689322608915240859421562022340003258455823144747972299276804787604098856040154193975832610971230680304219184750056413503547956804883310670645336872843617440513033403132244024827159151222925186708213368407505621752965631462334618640301670036300862112403326)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [27389445893480060909144339426238488235380178401903787493740263501106292231,1881861102090981854325932238427,28272896454932736430169783673148208688138363655770789821537530216578819679,3451289536472046802558096798265005724349123262176228114194250878363339,3437801323762922980910928693978067664709500434269493247899649499604685,3050406367162458202950262367953,127330170293293024477522720820092992814457883607737174557207513063379997117358927916836562,3723878398533872686337485448916,2535609513881102575481635448533,8544958609025378183654333536612833719565038858692543576152204203239546570239324452636530084816600,15543189210600941440113360495295137230242786397298325086701536489863889818916867745499,127329806013242912277422132442804986595541580899290634554292929580096329348274780376082142,134471443490243762224105332146567265596027457283808,8544958609025378183654333536612833719565161458335812847260872871001718594974013951766304772990689,1812555803146926324958976485090,3783299521305122741461758977764,2198811232685460106325825201894,360275537912893099764524775,75109576449610175839352382375251355369,6899417279363313820202424678760996707594808427962462558483299964721343774704435858612823221139606266821355242,307088411101245885639861996,28272963877840084455457609136661739365538454285434366015085467430024062729,127329805953950121054375408998315813166647600290118736064445173704810532549696730271000340,85080896392761339305894278969364358937,3451289535869101855735775377073716334743928278787158754088866963990348,26043881727983903277318524911265656,842214023359779519067678793794066980907569388179011485906711260628257003584207792967465132176998800697213,1897366487754882772358627415410470073396216446756091988087554108173074702273554303,275656339322891165850969984,3723878398533530359980925167489,2198811232685460106325556406146,1897361963742811667371603227812184048920703287484895611164248803385200593962215299,30505942506474107692912768907487108,231612120087265971859917906661810061645305033819328060821698133906881726326662,34831578539474889779079,229721881895328937477908360,204721233759351578494580298132187555721,28272936917892814286218418370756576549350899304014939976920062945271949196,2436495720228649482054496200590,284124281611710407660218256,270820635972375055114217361,1897366487754882843116126898293297251092094810942071244832184687798582924050114452,8544958609025378183654333536612833719564940841841133424059252972379741751128424841930242324047765,23860299694605676937394017898139644808062967379614409379271360792528948445342804879254,24345966917662109205123883374845524534723569089377444259584313894963674516644107003799,24588800529190325338988816113198464398053869944258961699740790446181037552294758066072,24770925737836487439387515666963169295551595808665937299008301194082806608825150285721,24042424903251839037792717451904349705560693244021384978538871540430717501873197098906,24345966917662109205123883374845524534723569312623281778734467229452421296436510926747,23617466083077460803529085159786704944732666747978729458265037575800332189484557739933,23860299694605676937394017898139644808062967602860246898421514127017695225135208802206,24831634140718541472853748851551404261384170799140479139897266997398400587945409128351,24103133306133893071258950636492584671393268234495926819427837343746311480993455941536,3792994761769309255674142476183268692413872258237945421351713170094168501613894799350323181965756826727693319512975878049,114018988987923521936100332922042626502753522163785417440791784301378124322010959638427740923907745698,386670668874528330275494330043187164807085770730268218069237832033463624125425205009689064974231348905060557461268387,127329805627843412513350450048041846149645818621033744151970623752800958379594980912211876,202923423644356505103462528343762282869158673712144920412836466471856774881582459751704485,1666448619741612996408476497422400415938960259076966588386031730009965612856953945140557457318,8544958609025378183654333536612833719565038933528370432366906200759050652813713119442353514489767,24831634140718541472853748851551404261384170995147110413763817012826759274648232470440,1666448619741612996408476497422400415938960259076966784391998227619335461540954512832520726442,4697640674744019165801887271478801848245690547600564725108823184303994951592630075982255117370490764052801451,70000300925135898080496300331932333830679812246569468032811362315692899075110050348971199558775416749,38483072407503005006249060527954344740829138731636496176802519478311579310780207412452692402976645253504528689070,1043085767703293235309366886793558803657859633296727007722286645280045076147938431770072917935,8544958609025378183654333536612833719565038969450619622408863029955595437688290611279631898322864,1043085767703293235309366886793558803657907529629054507743632389412308124563215034317642344369,70000300925135898080496300331932333830680615887270010951754874650733338529987165893207737573048526770,1043085767703293235309366886793558803657898547970385516876837561462806029258668497214827079603,8544958609025378183654333536612833719565578476719192098491442259324238743489345254211392228239284,1862080660191720613992047617973,231612120087265962619092373928758906900166621850829551427673913448498576959415,35420342837857370810297,302264220284781502168410042,37340209683285479630780,2337458098053444064111866980285,8544958609025378183654333536612833719565480358105616440432563915441448480336717633601857997711296,8544979007238460683397725018753972649744039183032772623553145781828919872483086496587327315322871,127330109584907335171198408887910799078743487729514933035524997593885564532433406275823610,2387032520614300856754452768767]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 940811360524313084283482228334400149125291351343531227614418180093870359367970929031401881616390993629429003513606000808135907011256079108788486141966256019229100462366520811396364481244184407867397745965178686199584688829099089337486869714081717368133154175369456491545658062334679381462055309029684517785689049216240692903914557891650571283803097917766470400240610461240357876743519863824162157138056556453303003043965487447326769259240371692296699171864708999557964753469616362786189298535891548233916562165031184791882640952704828280756237221378567284301116922624520029929730903234498773662982870729113526956672901831770047869471897354509188297058985571005625082133999285335015641129700450676430620572626629034050971994639752580022610814574800326530788929592660108154046312060319650068145141968977923280808674939631458534174785425095527141445928833846718447460607032997187996993287352204295203873975227268772704905531931846059758745937769972681704048635848673002559101483612072794483436272765985681293442778077177545372045291465840104786274265598629165416048810408079702241949347600652084964432619659653032219104672037455265862196709821478729379378571218970292155373457984001383051500008241006629350208397899707506002698426896839759529969986500679484191888687682641885636973829022892600068697750535729807230638833755367286416488522329507681611055225011041248115716691781776762362013387407715727636767402854480224040025604057076679620428667416476363544027967313528768767158863073456289505823477848909688048561457245943609311669742258066751853734879473070668471178633591465444429108553417214251057573677675593889558649415768044551919589624137311299951526661685024140304945046522988440344420858659150825980011995184922660551541878518301847628734328786985552132683932164461611129671989750667303775213115863727239196253120786921952570264769039549423827172186696808826758426392234754883963436226353664276214943955030931738452716907575113857711405338278850936321541933567869540889779898377730953926188588892830009226207092731327178016336546368582220773741647428849062739554939947978216439959648658189001357389339828811878326700644243940379969247775275624907496031221973300543578005948765898225599415468867151135918103170859129531586290459101422765861513748610838177514569582784002364626235320202242427658161374066452758640131032919084169291488388139862598818883065294279734941094590256553910477269406964973771573900269718916490445846321433353710816960052495029874081963691307724079298068860033388858095928236822375782724438799372729788711578374714674666481312659369752089888363733079762019640513639122639681002459029432064863088057659634938669568814731495573680672829986380181746008500161188686731833754547368385890186603822538163788614977989039368629579552073328817946616275866560365739308889037977298610519266681900475856647292617056619505271838242597943567709927697106819461345614208251969652941781259673526108193304044265742572912696645185989264276134687305638677621830102017851699000253692339203109876700102142582498008384705980629606020695797520483746267489361768651670267796428788066070727354588981741129360119265779809117625896768146876)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [56377825827973983316182,1897361963079758704481492899659513455587545578665522032049365577361538792919935226,299840317266700586930940156,9817805463238320359483404221982979,231612120087265963422684010670223174613029732962890183333339681527816407427431,70000300925135898080496300331932333830679812663399273124377858334558350135132085155141614839567362408,85080896392745624008163101531878467948,2109703727635435256167126378862,8544958609025378183654333536612833719565406768380062015724038598642563052246958242979054075717999,25962752079892577376419072032876912,32765309057824266594674,253900693147267739824007539,2228553225847157128277437032821,1897367392380418226931435204085917901905264434651406064697580592461160457895356791,297429254335577019732666744,2179001770811053883106263673209,31732093114755835898234,2525695107626038182919912761724,4040782583748739252703300102526,213351479115639299944514897552012355972,309522645683327902709426565,2456330563051509231603507014022,2535609513881012426525422102919,1682441102953482770619957652218176937109903,950852806093569372071737764242,309522645737393088470428051,2535592584787124941610959251860,15543189193408193811797760876034218672774154098055463700129650487897731313774262495637,309522350427382523064330647,15543189203363162651482710823498179111202083273367212940288330975238073144669650233752,8544958609025378183654333536612833719565578476734905382154858613649245091328443599181510846130602,1350402617231250028960764246625741689727403,10385831793732464285973217432349104,25475914804108372118465889325885873,1043085767703293235309366886793558803657898547970385582211052010282991014226593124114323679685,5575817906910601542046142820508365289637423558,114018988987923521936100332922042626502753522163785431327198297599623788828313234817951907619019106773,1897361963301167315853216037903706833849679528044745457093040468717089044860709334,308310915688428876219197911,19392321024681940533988732948589016,302264663042668083249228249,11062476454302542833184014027197299820376402403,227305210955793597484280292,10385831759876343176705040727321063,29856974723800044570495393638951400,8544958609025378183654333536612833719564499420262158783274058741204575053489344343795728574982634,85080734054256347578266549797810121199,202923423644356505103462528343762282869158673712199368251541271325720187578605654323964400,615299647443525319996192575471843457673715,297428959638095574791596533,696981374021574484513539423709198587570678,2582555272497271742555687353098256319421440167650640424894217147468909492848223597503695213498462182329734258409318066687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2670051189201302097724941055633696497137021438600739096190064041511055882993600398529369322295244248177375654732640889421341825614812244339318617706830830765639271159227169156194467865189936281814265856371729311192301315557932918457279558862698040978551591823760641625488942392857117467193483911526175432908542330009615397020712136030728401786140862400074211729497554076552808624429225673343197609291222402477927667619224246715405596871676797635195188331137116358484319771673643584103872804980548537424645435849366884357569697088364900283964960925746094503503574863096879355680683168770024766795307185379500189540861179900254759840689216187651588351003307520594820123192319965740114738727595892791868546315377405882753386311174708021157113061722352944799224153231267619022362141584406926197450998935893381990347756600060836954350347670522172418223211714789077686059039924289198741084365312242428414661820227328686977594015432731876798004111090496347214240591919674896203359040501599559885249993552913642493851735190354273022889475457983594316771262538291612038929775115483213549928695476284216751316167120353346287805400893955759228835523190697325651062240026932696681162763820480887546958136004592605040891965549846593089626025976886110119699153763822219051120260588015952358337169996533066275513942619575730891729482735176608807219468121937717405630111192775343870940994465963917461027235364595187689955753504620599783186628374209480530846364433623415691237095972989716638193813395286465479980161390176801366527759005414929673944879715418458650251450774207546202231930607557522650452962488979282154073026478329917500811379018956235786552755530604908599658181023294231058226453487518292440520866677748903819394215046504771499220637614175611682681945974076397011213972503877518741448078765759454660758918823107875769415200589660523622681040439578762343643364614804183021885954764713030098712658722450641829244004663751051000209467466016022314708796662009078689340874014372482095864173905267746092712607485419102141839031405437954091080672755541809012298845467657054332975821321184266183040419611514691410352382664982091237997122494151615716011329521131018651465465844342361405633326147327985795720573030104843587006039160664228899723528605639088333416100407239468322048854335834839851146156377657897634545073873815386555202481392301976236914381741112003780664106164993734777904928502750207912842102622202970501884511367155997864934555848241552104234756963878462093467711977222365434907429095631588240194507480101815523104043319303879296472482160282173830657261234807081778164597182469814998477201417488679910845826867766087759035206185891197632688962693310478896695399786512517941761827300122917571477054882173959626050699897301989430059861216158965089426206865098223054045203065849435173402340928531524092527133709742114428100763721568945099089368706361450801097765545270964162550635628670860250395584940672066291112616533982275552731275112297254812874215791413967624559840681107355452841868407425581536147296141)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1043085767703293235309366886793558803657898547970385603989123493223052675882567999747489212940,2337507670653596706383847402001,127329805894660953303860026746037855945221254310055581388624970324239700419094862109649435,37635645818847963884061,1881890116753464543982989552159,70000300925135898080496300331932333830679812663459140616572335766387640837348469059808681808783157800,2228560480287986919146734955092,573443560673276202617263521803223261202416276761164666737892124777695865473809539116985400390205406390913,127330231001709480775897036370431900997282522586635556663710266113889523393840498917452607,257880373337925898881779911219030534976,37193103907133142903618,76335050129092905799021268676651412550651851299368139967310661,270820635972375050818726865,1881890116605854540605524749266,127330231001709480775897036370431900997282522586608332743911363473588366087778285506210772,4697656368269704997826049383723717735696015414034905609023291674956498327442856469086249921725184905782963199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 708400740137551928013365642393472378545200733380209782209906368039199292049599149693840345470516782907060151326369462093546007250837989336620853601461986921151296839291666777065530298963561151038394331201769128778192322156641164714414857756971999159874780947112320567488586441977704941712136379387601361526092866505715008314138014350139025795550870992297315864833255783932243178119699992934570632052080081860721519151537547369738202652235710710548824320189510858715714550732567945134085067340286250755628768921437195972159019035993694390454284355754931914955152128619670100397242747786506965874364113711217446405878532657537335758103425920273800382016072798611503193766565347365624327458959924737889819390484804664918137938982400301151166612842194188432541372734749575216803261180413262336310330251590766111421892073193250837595896634255077062784325624273627944760395285136985256281334478466416080956256056597415382505761115181320950173283757519167954533109985210810600370779106150914483353376976842172123315423603826720105224373548498296059389043749243700626410971976925023756248655200240927696821424597674505933216107374647418677191336793354094033230273891812763694999586497776328706665695159720867095520453103158650833247081340140116923290157729741187650472725152478035190036209716020787498988617099487262509855375098189362254292785877051004557351192729944428823389268457450621593072745607607014582786919806484144065534655647169507158313705069459838222861161754900666545931337457907947436957190229914687960836250321075194850824106101329706532272818434478147910168699909248391208728119731284422612136217153440566733158923139961376459953942445818387797454213409145327964058785972470091699736103689661982494785477170272179637163204012195796771751263990308230266614106452917883729710404922098247235453581901411666535947418738972291684971830365285059935501580591085128332616862989033412647264905014352296958149021546472010314289107651423657129548166014126755085210857617694696964753876110712871613535613556057849837763377801780690709047125746668456807786143526843389803227077751614708109594433511392867871250443487460811834424211355714164704125838436247564648852524427639488787557786087498703483522393504915755798805143170278178754141520824709738823677433494360538451010352629505766203026335025557729520297936844409418117086477060763743430351011449903446905048263561166379637010510195172791565791339557728642066849057990291025694405928114320352674502096070504977854525643965281304398143758501681006074967677983919140557078825854925285367209774434542250364234318455698915507592056877793181206513183635047485813510844003658655838157991295287570124765169255673449444895885616230437354477017851391350880771903111428256341304504086703641633502497680049876902052472994627059579443932239726611633077067608274086653201037252707571842854211155832892454678024595427558072)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2942277014908922494050164872618723714769686063781241066824688651615908846316432398,11062476454302542704365713801991008928618720273,24096770406034376672878052190071829,84415795537760665108909710723393924128,1043085767703293235309366886793558803657793767069590076733943010561423520894948048161577511972,1897361963301207782106512965283311517023258380580135751000935162521940395310394411,127329805613022024759582291208042961577314148711385393314701033399913247347708457638636595,15543233678376851976042119874457132097683991080287893099342138078562051278421057547323,67798417171256920748978227516539088016,1812555802999316328176967265456,1897361963742973407305551517377217594187079797489924134783829571320301963862551824,30992789678531565876379096182631714,127329805627843412513350450048041846149646549773075256411036436456691483451916270921002275,84416120086030929107583693624746061092,24989077542823602832332600378174757,307089590593983898610052390,958351466736085329887724785577024953986346,33059159596418252713259,275657519067782373536705836,2387033727768998828933336575278,127329805627843412513350450048041846149646549773075256411036436456690893102038523941432623,31436548886215157984561,2337507670653596726175056702770,13918333616689883048840372671147781555511904561008962089940403357101821816651728363394770263026995,252573441568105699873661650736127028533,16771543448384361954536723694623727460388482358,1897361963853401409743092369557681320035594456037571743063411168079904540434836791,3179181146205678265588346137913,164841553952394958687476948480529542463,57424068480934038069262224054984472641988281764138567866961036628734520481693372825415655732980063026763550108999,6899417279363313820202424678760996707594808427963266150120039968245693644323913274663409720154525578414992716,3486222926243858164775181659472,8544958609025378183654333536612833719565406777358431636975892451221664723870301637294683188243793,573444380892322443662876298078835853323235318914974041508495600883067013869059360745755803378811986193746,9342814253794906134891663837504775531083794387887055351131,231612340943165525609701191063789007952562307210921062563139546482962588446049,249905167870109046894199469206602001762,76533563285883895321944695128009082426757829631265377486056818,689911380891688832749772718715412769995297492960861953114715429016376578123345397930891284740178901675383,689911380891688832749772718715412769995297493764159323766992687894992588245799286259346857712836870876538,6899533748279026795758099025787392930686062784912556675583068330959548579486963200424920869514782065427688829,1897361962638545705529570210978094541843938884938347547161444532641840453305445758,297423793973223808626896255,4697640674744019165801887271478801848245784948558745985600965046662405868646870290855082788026417884175478146,6899417279363313820202424678760996707594808427962462607559071117539328852306289425738262498652018321058311555,83082023777144995233395787315955772805,291385805829104797376523655,127329805939119689141968708413493146750357170327350354120344364363446313372474398206799250,1043088755042775027619245140742315533947314461331095062384763396765675392121918997524172778899,127329805953917554529317858674666415440064555924244912887865062955415964855359966714277277,8544983081310109484242445922793717688173458892395167384272972866181503192287407340321350175632819,70000301104415455889802641609111871305419569385141057135407214140625734558429318148359283657627610551,8544958609025378183654333536612833719565578482722677947193150173693116552743550205740623118413240,573444107485941095117722860008921048414597112393240193424642078377076512632335185911348861007404391476712,315253329162264617011192303845001992131709072978667591263363493800358207025597966655311217467172146287159947265846775,14136488680553017139883648068215076857313140659818826049032991072878636543]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 5026523137922174704934684445526552605400962927390716959917517255121007158171667933183635488831658543018641022706779544590904194023948867734724504157481759040137580733002274191880174795022045490241833411806802513802123261512472966558437679304687577318490653925199264716708577454908997103247270328970006719266748548070582617044476853083468631369546670341509013413046276315645545084996074273906114359343467232034130522409307617224346476405503977178450216297412880449905448298740283786939520774329374624690596046920394669768596225392401317466841525471042689236411374481421624689527400299136738571582615290419819441566352134185077793942634002497429282226316465769996199442264196524825888127671604362564383343788586731825301817621986036711429192114771684791919860714881830436658554679831526244144536353789657997198546143652748264696766893880449939687923691082048503151141981187533160750730007814752563811551171551192818580620161704560505687736912923749841081588395515167642199372229455943198909029880639090010123089553313070001160900127660314073972522779598431086424312401144976677313180347930833440501908668901291406019558456700829562084902997033838343739184467064764189424566178545662718665599180258708472456957728718322983331861542410392673719920164496616094549716164634532915079996585741604530110613596527449725649584815197170195321557747891019882461528843206813341486844598520444945720672279851035674668593909081248204635040926469361299583547278011016768017687985633165270046426046945933675328502811287024890622153433042394102532233198669051409227247100346017286456697781601476133937969503325066810640935968663187541110254752715015349527166241768848128510481891912773215848924215583746212785196979779192226358052895978729260217970612175018112433685131904502533692697377898849476001356712848343809430616479057243641404087799806269149830088786800869516091168417731231733078966096856097473878721877702716051971791103618600614911097868277415722854292467152387695609970501776879495881439311003344291085793372033660940879277092813359366695493798238615795704412661008114482525284291234648023599684770740677829757702423865162070982185034292195044121901165979498580400179604945939848187450747793124823714090972510390899015252410357509403042376214811383583387205484909686136380102640225749059587715175463870396930234760991927963355212027288279235388939117027508593507320050416832999976157434072705320565515776598814664980910298191065974446178673605917121911406879810712689356362186118636738144330110919977979055022223322722647354133789370898506310468110403923655844434978995039943536961027338815332026596219088009294521065902632269857573147275982661737737480772975544360816391977062680425211691425896128376730975933124449319361201820133277448858722442123984483880829495230736248928798353343730300762457552925146776084399798247583393916055587609127968817518516233083850829655080641785219581008661102942754321293281340144062488253458172707805664627809268555385616433354897244200990664398421990683343761794924646909001538814109074273078728)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [573442465178713277075425692319189678740940545478362547070429411419839063264020144198471973828698653535751,8544958630910089830298174024549788977712349778459601701099513444576004497851808333236642620845576,1043088755042737974150689199559779991232111681200582015989670391785182765695036465322687999577,18256278296236598025810060658617999,70000300925135898080496300331932333830681218783323651904414682659128598039653190548696641526422515490,127330170293302975360191552680637205960951132959055414561361729334776429580830285642018641,1897361963853158706043186993991877665309030744607122632581443068823880959993524051,15543241089075974537825231333039102574777925899661727888498969260468349324639786184533,42074987056845207370935231154676432634419379441630484722668739165709872985,1043085770374492606704171898262867275285008842130968218916616180782581955226442599483065511795,5709671415984170200341370955048542657315909495,38483072506052867354196658365902130250200801371853903272917667105967044311884248331198170159600314743807046528907,14006065892270768973064097382480002265898364813,127329805953951028440865487226095631386523690454150966086406959470227280319045713777340303,2582555280614715697203356536670158114626876471228299397854060905218569459927934093988122414626530783234076084936842686378,6394118513393069303659704763288187199935083873406721869334218542837880262595318154560676371774329152434369447544481010254728986900791041086309806055,5590974794223259326272326659751981696217509196750264479723,4697649649035411861487124893402244307387353270330034130052475372311527735957395467434761422875265614385983476,48102849735882848526342364509517101122502445431195319170699337944221836990679807985829944518239625915844889882623]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 601364745742700235993263934541694348499657906610938639882133830397463452752404956054919972424321502062478962189371151675454556251652844918618879267229477358866658065009339475357798999714702798423477706783105926607585415317058434218522781770970390922754216919461616606920821619000036474533919874713458030102091618550920452323868655582498929237786678110856577632507900591805687954036809469952266245711148053694443979890550868396979852943455352725231178978145447661151060405953210595135922278662008229208941293630474948661855793657748055350545634929869467427805637232735402754294862530522272951397981347610901501905140941560546890005207283341783608138425428238819964711176458247061763824366562562585435442975701997955234951250357607697464947190472128523117358780916101550261756522025339920575992056226787305347121695845505116663990015459568773886537317224985406800809025704361969640171543708178795864533845510123370191033144184242111823153075994093831117986087056850172353045616776345984953735619014682142128402112828579949877136450798815891713490697063351316214236046984030209799435098471667770516064881567038949215125613684645873390436194240757367967553978985915183039956575246598599896499328803321743863745958204126203917565594894495127723525990372899301351705094228045524145966245000987240188375516247009314146982210371325116546909739187509090899798478522400124137521592275266370086784708166163393550193416962438455376037739242743103976348269217680067319876540494732688240161618414930232410896633720329023612377322354695337724309174689573842892276004879665885379697092510991142506671760423174350755090528404726683720757226809629057813541993737156655623507429694046639164274132955171639551967269451481664470706337388262405258260860858782064613630483649490055943386038585876135808809259252920690698888020265068126057684810828059280268875268141228653087341554622867865478051855310662659109218248353252410690863073104698523266738479408164632066090818250986352157995195333130431477621432427196856816929454473162797607456797988942798910465914458957809993439217036133662958590553726308125682424599968283271835614625572997444217354412240175389533486179028232026528340443306472699611793066909968441012832533141282203419718011259049072752206834400804054589357708336883835720376840395765842176147884296940710188684225296460927409831394251805926178605423733110744774675135629681385727854475771950730160525058155497264503583875967656118237123571697373623450516693554491429717899452981111123929145914891467835321110492307095050495836366921022100396611606347541718630550595356849718890093963444875869260614873443980330703357361613943932793369185732237511666504814598659579569201345299874705523834273511633484211372910739397815578223493676525300353762092612205197329451543328598099129181798654445270882554961218825995176117034324065273313)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15543233682001538783363097790819377183599854151205763160531074065961848584184666206454,842228240756717138154064822483812613609138523548896078562385601721497012623674385752058225178039982174466,231611567785726137170636973086705284804456015852684534418460094456843058753897,2228552017807249618943146275178,37783526016212301492588,2535592584787088897419703759213,2179001773910124906287098081647,37635303532075701678453,231612340943157296680843790318823801554353915182942441030089538689838141616516,309522645521220304209162629,20771683421107681580627747781259655,1699015334068589239360397054583469428163074287232539317619678144167561335943368304942358147464,84217697862754984466524990077565035399816588594257729952025474589245552797432287816896068361872683401,231612120087214952781407053282916370568370455097235718521505040552052600549770,231612120087274190945470616700433949458942519715415097012667849427133150474635,231612120087254444890782762227928089828751831509355304182280246468772967166348,231612120087264317918126689464181019643847175612385200597474047947953058820493,1897366487754640132838623059652316243294156395756989095444623890273451802832613774,305885979562621032960143759,309522645737428272843043216,33208012896797813879185,1238086334215693915647080968594,308307963849053923833491859,305890112173789270858412436,259946208121448173377925525,28272896422019029329861090810029320050641952820146372221584503124135981462,231611567785787025860988285876917338116415958013264606202147276989124582519191,425564321925098646422991256,231611567853201706891430527811388523044574590083294670635471826933821079499161,1257898213499882300444222697882,10304662518261697237137446837465499,2535607094258377719380438397340,1897361964184604329866268678801756632707946819757195392431868069386175050406637981,3723869934872273547237672104350,3169263123504034425896656482719,1267801728500530172937626366368,2228549596708515042955090211233,10385802025136883935279261779669410,69128050518095655982700461599954776483,10142413177599551355144972179091876,1897365583129212565772517745818208770652713135446646758586770691835441005940650405,203423903777052367725644103689257863273798859750524605228280738686000920569905566028345766,10385831787685474004658636735689127,10142403264405468647333385704092073,7302192384999163925776390898790826,84415795537810231953011675853434991019,10142413171556249846133802480873900,10385851542738455350496855082742189,71786750255154611560057517348058444206,15543189197933641284399655380085377981994696533408239220712054213343091471124716794287,1043085767703293235309366886793558803657898547969136637025454526060254924143596405138250740146,84491104203352860957071552855954738070485734846727065261078599345600356197801700674093898644465070516,1043085767703293235309366886793558803657907528896385754210381054012063259177420222185425023413,10304662483201962970547867698016726,37635591797640520970711,116070899181343917489238488,28272950397867553221228154521094332383886683761590430230578279353485668826,10304662521888474695981336509100507,10304662511008142319449673936417244,1897361963080163138240109509430723588829792948904522438336538890315420517058687454,127329805627843412513350450048041846149646915237921692839798865753534609557889340833739231,84217697862754984466524990077565035399816588496166042715017166936017173488530602528618556250682241504,102809329023410585823691259008064817005318528830445738025721589432160278757837865352473771017700061665,8544983081309441691810743328425589123142988307771009503018621096914207028248104811106640541463039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 38629278309646817776096917071783288934652428317975123256528833037391820543179164190536955711896666952947114130341813540988978454242252341402443735505922959514642014398087426167206442169670714338363336422860668759918667478089560872835494355429022476407818551222347261639898412466831550825269046884284965829220336411577465224324941582060863178167581272903449935585330946785471202382067731950659857551677839735194939642555514667554372882122309064833040499392394772779498760252437318562373635788637584524206217618518906686358827885648181777015974086718781569951737018370513391527899648336967139407773808497131545046453935874942942430676378627394311615004051836100794201220620235940630297973234872332266899908698956703483824421531941059423864117359047605237265868438504181999963985971841793885056225268087317099954157518590979769442433021060681666493689680969785094776557155179475183481563937902340725181093591188485713451324366017646647658807053681415911273400041515439658683067133724288534933299679101526234109810704176238163018850796819900757183657657358120125152114217213351234488800219128824652984787939493533796246396155004717775304288655280302541946882511299113881423549183906014737699922784273127840967538905374994641472677281409252674475268066915759023296762543360010264494496104273128728239099254183194628704481719445805304448759482659533530631057205877057815374194886146153127472049033156063668593780872393286787126902186543666143945620083121590902321437295457582121667697352504138064580160091989841654733518315801096339233153484533684951657556380598269264854050093813173564858478493172892424306573597280273456772007280172763572094720145888190392251786962638753321022312703777227298442641733752920768519059762975063216600390382315931120516019825022625959988271562587036754741768488741691410830244776233619406148000457758877646468354227836399378961382538928983575545231123328270309157015896438522906954343071830264738779865132706299056680288614438974681336330542639596249942884842688302409154551989693931523374798203464422789396783260762745696046441765374690291848747411922030860818909898507689050467557763866916807073656315025723028790351278234070509475178412528603335172908462841981002158770698056842423068597913967478188487325409086685681380920803852823247013026800779933310682798599116567735466745963574670589849566715739500459630769920197724764629440845739016801968749063824997367895930100058912821261943197315586197325762712669084827787741968540028894120856504083230634278613519885724004043497478890513685431894875361361644106214177626551251774276794460542154973187297723975666665123157553142464290637777492946965124368335715680880722174416050433630343949542790202775190251692104897945726404717064536897070210197713739793924312300582871500510731969961119411717727546682380819443334710432105622985685924424745804523082822262805963974984806634715776143583047419057510434469876847044399291982137070187804116333276710298103795087060488059191180938565077368819739286893290015934284203851554272)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [212686865177167964631703080961911337662,231611567839720085441287945970700236930449767445351998406818988279583927644976,15543189163555104066571099859502740748582119421882141247898443607397469752306772685682,10884026937243897532069148304969246812118627197,231611567758812270657550366716901376830644051143733754443339565028388721603454,2347382170106660546207715636095,309518217906299454133941126,15543233678376851976047057392465388346744835397108819628877785802475596586844754490344,127329805627843412513350450048041846149633029098799546956346239853669456375190406402618347,10884005153190320713434165346983912170620531694,231611567839698689864697659644676533470726773165145701119644273565470016091120,15543189207882204966462285303980606767925599780709005736498976304855500922770223477751,28272990837787756015934851634161705314007943848343275176377725702204503034,28272896459869249709793586500146358431140849682144520613455973741224735743]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 32735862024333614378726085411376756451974782942655041109962985654050982100736017018253002823173804131289076687593266534835952154663511484517688414227233411640351270793256326233067332167781656392840078378341642173218640434538396582651497800742444085103443724355196642411616633553889483392629411308126381772636019846326855868860391792057850570081152377751865268190679669019182184712440947358378100518524279941241906352337488874930976338571285489907843590408165439505400928367020917343430160933427721467268222516854224930400533877793378863508824312861372409066267919904962770805476217033007377687736553345352970360102967729620981012364524099239823069933805068284058724140721087702255685318240774881782428217476753543428673604535268431154428882801050718870177311182486903768641778973410036812045933979618871107428511163408626408362144777958755224606942563840751741010273453109717247785195840496810284195563252170405334176142192711084244831251096367556071253569838506183376030728845147192877450171964406899249253170680801003696698081627437776453553733890221390854588391164659444980879206597151934756069990764701127958365172044201373716674213070370869171997809543671350569979448063407533750954459948374572526247494721119499631652655216538698007808626150013512583084659802989703830962085226396527111357996804760290744601557789374451140081896319903376255022174234949178078128440523221084155655300037389733139525349470985325447048576327644580603680016342206648934443122010219196523410872200497365705779384099749232594601489927952947957096641437008607235905464017693774643349203171012528899546369148680205502481370596012384752940192387130079378112536743343548397018512767588464632205198232437718620301807275960600011778116829202291321526662569993755515005738218360323669712103437078649766689291803733386854574211172912215318819350003054074701359153982078435751965685812108719479187700097794795110165567418475010419660887896025346305198210437154871088741196389087400659966223672798783572885168174381637111746156178732905966737597135963648871949773412337422710286553928142666876849697760750980570900693413376938663706784915336470941731662420237079925527929204452891104044424539564852121820060757418868306296594794658741424808432295146411622562827861627577889474016898694426601820668016059315552451046001184574419456833484716195394733604748341091241423323250716183118138854739059671216216157402239594955545510341612125318405451862726561809716421846680450994613672322654783681082726770254323975685192452084993667161668678014346068347948944812245900042229421254560525131888970023597666720362702952825888892846789620826333287073627682165353380577949178648245806390645243299568216603085143180258168670853177121486221161039134808903335004212158561347835869254655462036494313030752616619382149877204869815279698071449126157351769732979835997511303136283592)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1267801731894731082500184093778,309522350427358332196893796,84415795448678549124482317057082799383,10304583298561663710102259663943060,79097828780239495008063209820724016535,28272896385815518563633486081931079291744305174710684267422130739107280350,2179039251643550627919248897503,85080409486188720408187519901994628577,305891440447455566609855970,168830454725803101340374023214653421028,1709766039860482061696417324677295856563686,217632033277260507711714791,1285060426521840917223159052494453521692140,8544958630910393513151048743649099712621225388535662708382000427766830987030358241382766841116144,3723878398533872721526152508914,303474179122051077823411699,295011107998866309462504948,276871759909884330202281461,15543233678380386020662503856844600171073373444096276388070152827537216121526920623606,8544958609025378183654333536612833719564646578751313284307167425703658857771432120837480594421240,2525695110135119783458046686713,17039478995369703277633757246130580112525833722,29856974723800339592255804840261115,231611567138672605006142849119129463864680626757043128311575431295997600871932,1812555802999262298176387233278,3783299521305122770053356271103]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1078264226765927479006401752846646301140927828194689418993289923270524919495832588375859687874807533149149390367483192804462964410866226213141436069143736557883818813490592442309006713415677791497752811222116655527485684690218721742843526906823257225521631518549155255336481183573037322369227477507061356352752265202742439178474011552888706691400614621524550038911615707663824957742438393990847336821694667700542573534540219725600067074897274248012371969804403227833120962497344331585927880517409976025575288867795528178166259765874870579783521677997569411022012287231616576539547486644667962558435800773137857498083069837524311062353808248542995734312261643545864781489391573337121221232511196964973418694485186891024607642832890963990859688164923469087679588641915725265611413550428213285225578445170413610923770511108208349602027994579059557720955048572204659312275762335725617378128914138569794643602689341897737303922461082939286748167366081897301981710522147461127654906536856719444484487986074291556989843660212014436845935427022940416411270391905358304575265407301674632852111231281231402479074517018001282561201114347815602089181835904103821784199362439225927053176825885645816874834452659654068404279112373966096321897649749340993573568589867951066441275433442534629156081871266500424533750910503872984462913692232846283528516176713546571631048145664083920585315015488535808157596534434567639446866418896047318412423448493389906654938182376364257118541293720145436213238289040485145149134516665766755066286023578862560191022825642036980419412802380246366342445497229178371850347420079674089072315932347107144274538772961476028587761219303476425832743167695578485032490590546749689063013586662871899649222803412028047439904127059665794007597928536411571847206904882405074285086205624392347214851141230583646935233441174091004793023681320867936791733701956910472430010023887476065207455335708746083585980997512332491225993403058499431692370534835710499281296029975955204253807663646206398113839796648116203795882562271685831862385331638451697501624668001666451222819751170927723265042730967982447117205873363313347017786035919920212614435819903878262286911064666767808604116549870342660256343679972721788808706395193200963501570981964154278086438297660612535684290072390809904150255693092545596374944473168821832981524700549764478177203199880908953280220901304143563007761129068449057572985231956031502116617222808922349457565817679493649045183036938662314329387830473533194953494098014528969233174182774231571249038128486212698096459448802136433628660286381593259008028514030741376801096929857287842340782083048085487653851299247327115879163619092342563613789963711511640694024041545940216418005506738931620403187270086081623564132211742152721790758075287124172743953924828091527902333258927507330965066310076384503773163712838902351234031923285378194986330164550499978335569335966271633077497568440409652250582081606888781880128097510575491268002929588600476513928067654371234)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3783299521305122776650426037760,33507798548936882687172607150044679,2080014525801965701908995551081076813116937,1897367392380418215412501445702816866478704111169323756396252555247548671825229325,127330231001710384187291297730851256988756802763195719370882619312863949273818148945999374,28272896379232495728288922011612483381918858898108171980950776210845611535,37634672962157171815953,20121408169417104126361673997268499,15543189201553469666716375114416070027683885992056575537002630402906702566911835584023,231612230582627134637966156958643200940169673034527134111766830513830860109342,4558181610442864160,199392961962955412395102782254962554401,37192959791947214534179,2535607095586705468465411962404,25070088303933818263084100803048997,493710830157302621888780393824128642845766540707684021523776157231,2525689057093009197878188815920,2386991415807835992105169663537,70000301104417943659733391307973438366905030301086611998002918244724801677714046761823367191432476210,463012055880042633749284970237215416554427765898240625065615612866688755750637979203356947407167601347183653402392116,56520026352544266815098262968410085028616670641875076301783370411562350943205127346762519808808752758123556714038,10385831787681637027841510403782199,3723878398533872699523302995520,10313855493573347284798773541986662362119840670551184362076809726531952472263135639598620737746502,309522350373271147880822344,164844069377282134536930393012661532236,1897361963301167315853216037903703545470995537501512523264231329245282311894677070,842228240756745686998093749126901433509658425722300961397185375323687215990188817867218251055966869993066,276877220794718876200482473,297423793991242609478186666,127329806028043489222606415251123682837888932576653646636724417162364074061452739286611631,15543226269498576901837714354289478978944302190979478865925500736833355870131859699380,37783526051396674107065,309522645683385077314598587,2357267557714295065875093501629,309522645467177119419152062,11240925972041542411127310253633458757111690947,1350402616338675437877422097699664854398663,10385831803403870842890248682518220,308310325320554328553404110,37189807122657830155983,249915310332667626410971798233341540049,197400175179536548943342957997673559762,2525699946281011918794717640403,2456354750718639647010241394389,85080734143412216007620714575462938326,696978714916070380360382073191302662600407,70000300925135898080496300331932333830681218881412334659253641347094635138327734182469288801813608152,25385314061759374735065,299846662568260596524955368,3451281307944752408087928160265002772037442749260028542894149601277673,3723877190198438969444404999915,279289906697023172663293677,3723878399419406447471489758959,28272896454933339252609750541249150228813251278399593563812823179771983601,37635411631660360906482,309518217960358054099695354,2505867516734332337680407639803,2535607091896960275367265744637,2535607091896852204368834639614,9219876341950002712525980674395161955936046458482236536621,3451281296293029275684515762663990938197463784117696361511695779051320,231611567853200059779935156358218152151120593637730659848597310004200318383933,231611567637446430501308454216036657224356319640731017569879783412286157174722,309522645737428285191501763,8544958609025378183654333536612833719565504904969014184560945359564810686650200098952305745016776,111562470430045156249905069333745958142250898191562855781616733688721185529393670828828624375482628042,173312929543406236764671466243018218783571153020488566081745818709521942640716495128494157198001861570422330324702031001021462516,14583621685699432835624298670644839995895827526746764204617112065876639050482898999874843462166553747761591298569121822007954809899137023]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5971075263310130440977755972115406157114853390832303731475362833058770578030819578404477777827497812660995387786174938441835365506887475398931232330650048005668561734313805378057842086177360325821000878306794348614494203000340646112377735096594006860261833886373123667413038454746621104613598445032533572151022532107537824908102946007730284337666213485583261403584717505608471409113994855271675822480707714353342395062624214624589978646076358745872077504470999472561974557085374623746220787030132582839998148556119841706126592046399125210641256007623042935086078245604813143132511138241999699545967836757037741855763886150296477386172465967011326196264267914868098954302952299028862397334270162536879784368341075836160665331014612306829980735608886683809000405952865973523200674199124978236896707022218553452875813538472295328475131706632525256750691716666573041325706528851517373844284649883366648564008213451069034540314554138040701140941566001700265720999772138403737304790264345103922545221894362832523892964552116784290808150752723879886590865655991591157327427094527021649646170672153246764044574292599539879528065464232974637172296206750109317403264869103153706034851675317404079023969304496157070632692794602385972283290784912978444306326822573068206400272554547986360223671580640917123489560652137321324350600908799366353913547752937839403192024914285499888436942497306841083385514317789370646800419235837162140017491742532437169022244712560067368430675343138922137951067207238318610273113654824872250320095524361869253714407817640674205328730640009008156520688330476833206035616624469457374358393956631883146105168865569880510730969674792904786249296551579243501847482252566863910581990357872513148802208106418129733504862007412390159205404894556401896440166945824184539995034608213186197336460201454234553541877949987594329368398539755242663980025073323302449283640336828654243718589445148662785307049771578779290077712239090108273992673526113605111947017994674604830019272250032440283961555981295011510033366708371525125983048867244726763643540829853420760198341917939067504277207151940753991662156944841643817861132870823276465233997638456651591729722282175867246166632050054293689541075365490367031272812766448159974667364574775164087309433697488569939473788908242701600481282597218694231078762831182893330526591993936806511225523908818012619649468125208174282793310867403584015462246457007595314061282250644780014567748190451110799659591448807641650991013849050294893708050621002217666807104567628860161635256435969434141436950140944286003709687244954687397806603894269311570943098309940579864582262555638481567512279320041089370316746055359980962492035634684460392008513209784869108311378303054815875871962593292663163530681358793239230696841541115612795989385685717381761477607682984329410524339591393038550614844854307853606366077450378823945644461089312216764416365874590963552351941652684937667183091754405910964896222523304226701309404752784267869203255172139965875944274992519365201610651936476453572463334067620260813914479020378982017579565902500654758604910606482240322802116059967387340260)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3723869934872201469844639758534,33502710378242754951431,2282725274613654730539933290905164076605057861245676384808967114481453887952730381,10304662541230402312050070500194575,1611746120192013065076491837621997260290321,231612120087254444890782762227928089801521930183996255530611593640696215451951,8544958633397191798143072298041000347652407955217051168389159043694845356889041088506792571255118,25962682755250377431154673724078415,212686865177167964631703080961911339344,28272896385815518563633486081708022837767716625217135188135075185391778129,3451281297096620918412290781458497551117739031398530455662030057879890,15543241089075974632234416031793523130207338063148191471607847628596831866889008265555,231612120087265963422684010670223174585799831637531134681671028699739655715156,1897366487754289646949530063955362893178937443048763842413537455951696271732848982,3050430545531222493149334387075,85859871428429355114685473765694466353222229335961986696713936158540438682569398833813446875836889480,1897361963411595244238632191587715718258030537622701825609457333114195511708957065,15543189163555104066571100060419042126036043460249464779308333930910343073674633886090,15543189203359076480629621420271891080988289098403728360932958522954531861286660028811,217631442927400348351379852,1897361963853414889712006252251663773223368626478679467991713010140438196839725453,231611567853126003838513572574103662543650007672668864580872140661112041322894,231612120087214952781407053282916370541140553771876669869836387723975848835471,231611567367846963829802056269366327888298758790191246205520486257625693895056,231612120087274190945470616700433949431712618390056048360999196599056398760337,231611567192600728073285517981352033818678132188377964592575370669386516871570,231612120087264317918126689464181019616617274287026151945805395119876307106195,3031205339443181332135467389105396028000997412004453020006990600268359446770629019,35421856179289668893084,203423903777052367725644103689257863273798859750606272996341763917232130475702385881430429,1043085767703293235309366886793558803657841671075515090626081912836376396202183912509720705438,231611567691366323835609733805370508965211403389345097052144778593059872913823,15543189163555104066571099859380108172562625513517708729713305988332979690243871127968,127329805627843412513350450048041846149645818843888749636896304450714712419872608049117601,11330128960802594821532323974682899872839154082,28272950397867553221228154520425228322278083510049983855077557846055631267,1897368297006263686335319472342804425403269183224816437948719671582785239044274596,127329805953951028440892447173365579958333212526078699900377346891497146490652900887312806,359164674671499327886983016677090297213096443332671028665123126417957622790567,127329805953951029214171124036333843248492551455479693581232033510560236124617001239787944,15543189163555104066571099859380108172562625622412054071819609357137384811424610171305,168830454290045789511518027702634723754,8544958609025378183654333536612833719565186115966787647239195456447151880709481338929026759080363,35418919665189675907500,1043085767703293235309366886793558803657793771820228672400777273645466169161551772563168967085,217631442927400352914782638,1043085767703293235309366886793558803657775808137470554598884123682199103209148479467251972527,15543189205168327901925925252803879021911855122024658170583387141425722687092125809072,3451281297096620918412290781458497551117877687936928111867949598325169,102811064545497697528572366025856031934709292425402353340045823492423616995706045519942244638481234362,231612230515135109067664405591269930853664252362906603428151864766843721824699,2186386256367722370325093482482009052303539603883939464775108067346625252917655996,696969406425897053925368457537443566369214,1897367392379986813482306810621644763791303099582484954102343301007092630628022764,3023794645731993095628358846064840001898388157578760604637438139109634627077093869,2905223546352981311514622157415943584256639693281144667061033573085531582325799406,2942277014908922494050164872618723714769686088374149647553659999968063783810578927,2882991465219416601993296528294275505948811856225341678765457716956012261434931696,3001562564598428386107033216943171923590560320522957616341862282980115306186226161,2971919789753675440078599044780947819180123204448553631947761141474089544998402547,3023794645731993095628358846064840001898388160237541154375009568776200700430334452,2934866321197734257543056329578167688667076812014329201192706144258123416866863605,2971919789753675440078599044780947819180123207107334181685332571140655618351643126,2882991465219416601993296528294275505948811858884122228503029146622578334788172279,2912634240064169548021730700456499610359248974958526212897130288128604095975995896,25317301363774973740583614328257283988044772851952005130632992672921033633999847635450,23617466083077460803529085159786704944732666726199994010255244795606551897311331793403,70000300925135898080496300331932333830679812246569463282351150830382286248815629967646980353032337917,127329805627843412513350450048041846149644356494844883913595316982203749668390330581039615]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 11609923481963080055630904884647903383099692357439578558178158188981918393415233030110509171340598099024507451897349702114673575872986196945239241385672204344355367326352641539019984332497320865556825607012704349957617287044619767456344413669644005940046532910861802427159546012100641768214245228273798955860483826406902470644384223580264623120428142957684271511287946855972016408514983468319228801468521644479903642848884305529851629316677911422023326614645225490876741947498910846542472703154647362435610760655961691582092262255866947236640461857511583472181280971896479400394419087900847398514690305417517423701034836884769874013003382512763716578645740674301496835495454215632729747271279516401920887482575893821603567743470719405719486920228453355383045364677777768226953150557826337572931497493915966568845300370011051558058580866164041663558861450511611891037569668584668069806804445301784167855145914787330172253676592536172906932161450422326942537626314600513489738624911130472653002156554836451597104727801060736249734537764075340349204942011155001887062176192213905311856029035738595402603793583491139236520779313986840349121192371161712483989249266632873132427863938129647982595743053378342285149149522602198031983860511113885750239433609416335507283449404498037502602893000883349415569721830758374879942034816295232401388783375023213273454270960925317777399605816004435175684198126471898767874176503006939327002453785426582490807721816837024580525591774903205571037704162220129388720328394841802909898265664356664908090093948924661694612653781497224205073978935202568904024792332798007441798946835902201007076715504578222949654161302434870793246904827957388761162439893128029809064704838115646234383685891102321563713074458909299165422212937392204933596577649350844932414995292138698376954336539048092074937631565927853457991365414753978451231803540144992612814315884692069580109730441026335602852343823039561231775409752681762765358136131639093945408235122702348014718671580469184207268326608021331063538098150345685431264488481704885454690672192852109785371066904789710252296759427251004502201980594466562545998886911751927949398913808473072449475210591973272514619396387353822759917842637660802299940183944758387584825701235267759800978688628409690675634892569734495580546919365382179905127805281535290751839057069333259658995568973862929987978067628525901862124747284177579250055713103043111143370005248814419131673611407977385489279563269965688494074094990820610401724142728453627589528602258568480821725075712000402729800212906156335934517626319075186292359026983592067305304303719309471943292281196534506151093743405803907043794340811894650692098959422925259765169670492310608974621444043289675140753280092051379931399713648841066558733217685723153291919394122676821431810231854253476896392628688739236703067558072929175490373468401450431338758153587543199042740711010211386507545891726463934988452952033557433325476700588675203615969155140344204666435202907494147623717884817208364644420140976056002354060812182790170799354580207499414927794319078625589394365191438017001517260646430066770270917197512407253161)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [573442465178713277075425692319189678740935604745693441849921215151894604657222642299070244637906101746177,127329805627843412513350450048041846149638875863710338211029340851160391321396290499066370,15543189163555104066571099859380108172564186870591887328695179836343939859141492685317,1043085767703293235309366886793558803657829697723172796793169324848942382104268803078334069260,15543189163555104066571099859380108172564186870610498143258647511641076191564053395982,15543189163555104066571099859380108172564320696827857471997612121597347564528172218896,1897361958441785164376354963303235860908725109294123555582604933823548264503261716,127329805627843412513350450048041846149644356628633008258400085391335956873367287807228438,1043085767703293235309366886793558803657859633296727007719627864769921585975404034493491657239,842214023359779519067678793794066980907569388179109637465825236015950901963313927316064170512982685465115,127329805627843412513350450048041846149633028697386133382795023310863559109716702950210076,1043085767703293235309366886793558803657907528898303727189806025455573616102975513652187937312,842214023359779519067678793794066980907569388179011542783604525373628882562594786000352844998448196663842,13618465628667621612537239908904535906036486595649762668654386436611344091134700927973123307813411,1383072382910393737453083931470413316438565,30830530399284500837718460707813926,287758586387105632583105063,2047307549851606683903408654016720378575400,1897367392379986813482306810621644763791303092270432298948679124169831893393226281,1043085767703293235309366886793558803657841668883396460882977886127782874514406659483675540010,24042424903251839037792717451904349705560693282145638713090651146946632980249046891141,3109834742898240070094595472007,30586943388243852857990029369293448,696978714510857997584610086849884087171724,25962603507745049944881226211932850,19428586284215732494358995423198492303016397038311892003128170942721453587745360263859,231611567462206777164829295550700880692867464768905572776067972523390724422324,842214023359779519067678793794066980907569388179109637468383176140721399407206612214077164798547063683765,245252951054120384636087392799660194487,102809329023410585823691259008064817005318528830445744969103311930906399086559713843967081884445457084,1897361958441785164376354963303236592328647798474106171454520213473917682645416637,696978714916070380360382073200099560995518,421298986363895173792242147704574982430476482790144287177024944837,3050356800613450082207563692743,85078462147038647871397888329136257745,3451291182378338757550083239390410881390973277701998548642338903636694,25475914764209097524525481467919063,1307904426612367910796855482408868821241192355648501342094076246372650550919061255073796242136,20122052026401085309649434587019993,2535607091896834189970325158618,25962752021863400093065534578932443,59462936420894474931128154388541643633723547992272896137149161,1897367392932881491891536070526236099222175278096408321880927405444762466102754029,3451291181372531146479085774063192990093595140314295443341234951633647,2386991415660262039515493251824,3783299521305050683868794796785,3451281304730214188693496979496241463476888194552163379704148052097778,3451281304730214188693496979496241463071150870796301423845410289433331,3451281304730214188693496979496245451972171933445848908083218944572148,3451281304730214188693496979496241463801406748210590106487304072674038,28272950397865545186241864174836018455441466137460171721677202631013907191,3451281304730214188693496979496241463071022125032215744296820780514040,34683500108955326233337,34093276356190658509563,30256281531265033845500,34093528557769791257341,32322316867520503626494,37189807122656219544319,421298987663595083635037765441027701218775692311082397492487076608,231612009659252011769623207679082337999748780176932128727658187839475444300545,276876482852898336198146818,309522350535453520957979395,231611567192600728073285517981352033802334607743611763185152977052725530278660,4090307440055771812398194146053,3451291182378338802447413538195748528608201049307155761599184202840838,164842852383184686497463024529152031499,85079273245348761317871070309357370124,156867727846904408840717657774124088080,3050356800613450082211859151633,231611567718369053621177141224467395277315209406231528866731300013548401277724,1699015334068589239360397054583469428212159046985891755977354618317000901192449611805269736222,231612230515187770436096367883644592408944093537699296656984172114641675041567,28272896385815518563633486081708022837767716625219553482550225199508175648,127329805627843412513350450048041846149646915148718724673342343051240063607287614813453096,26043228021892487421968038851885873,696973394109864600422990007352034413656884,305890112173789270858578741,15543189192503568114631228099287570353489995276156017313446436046440791175617288551252,25962128096456822802569694965971797,1043085769099616147990509486141217689385618498243505813935214214075156366845719220634159889299,127329805627843412513350450048041846149646549773309391282998794237573948084635767759911829,15543189163555104066571099859380123144553762481537648298645325503413837674151980612518,15543189207882204966462285303980591799956358037918437151851823457931251551668251081696,231611567758815561666665009128985686769010495316128420074763781082542714600417,1043085770010301478580260888359837880046764074336238781974521235565236949320235366612330298365,11062383853635676879844296522391380130476112895]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 99988472451861244982622481535010562820765471596740321067990330103007399132109565432578680527307571262923156504393183727351453973917492820462859016241534470456826680304574734966916511118237515896327186870151133953021207221153160686273775679509640865765088854005122723702339578463314166082049339618988511005234640372705959617912701203736546467025319644584546691657604326494859703326748180385488741018739693329413058691096242455298772648015055198973349502907154829418773381244454016603372566084479046047072508133708019956876915346385872100650427114056115808513472077392037151695156236434570888849407762712622809251563692096930477546393056496222984435786063117149826819082874567466931245197832291434870085877133117664615648074693451118998728441525968302876628810468216309705584840759337106318425479071819737033521718093915383939230180530671494102223626626426049848290359763403927205389645866356090897799733358270317682202352399962788637412061412990667679947530641160113181287923283227455734854896894284121815524247088268768173304786892112589880612395128457437667167629798678759302376809567060225334472039431680238362420002742281627512844698483208829161786024849996938786731436541792564549859343982298379000863013448397099737950694126999289475758960552873440986668672193810973433651087926417131111851905393057165731456835154297040232032784018972854246527126974972182554779669519151035364954822338076541033096054704967929668095398768484558967310081857506170587896368821143852886703677236198841113279684715117949557592867009015567358512892488521056686444643837498685456130615194504397687032146063872808243807128093257685712178194033780849286194518971110415377127873062049973166024876582482809951774195452486624090272137554348535327814287742866550967890243869495269574427913273216841700384686274607373371247572426899640727523313880158147126391798154589786210783003319358959671107844993591740338858860004288812834399978869140895702142416744079669495776169420303724980042897366629262593329471079107769868336386031165367991714273338021099430977368198307126733109534682889708928102707574332978549802439513152233163036208602670569469866950329007652290666902524369833987923127155357354070767581312143725884241165453284110069674110955892101982210075050481925860348610294031449881484344119371896639869247623327631340035070370684040368321159918601409544719953532845283248070654547503653619445587323670449022080485509931873170080241750518017802274413784024560982280809865015564636152015449543278944776409060493248215776230771830360684471254516392219932708020830854233372417328880079383181832992951957377054681124899130074658407456706512902788467005531781475948733059852600670284023948064612261808099537848104377588816324622377995303802154941710085486332530789935458192097195269664881550520636922669903307508940730358115268069704208370326389576875386929928091545629570677423658089639943604448766870031736976254314729899069764982033839203425254766283828778950283156255690331543140680474964356024797434304042201400907698045290135934035568447098116411212912633140195091424477669057178066073915374328051793380491404345984400127147447359715993429843421663141079356824276765434820531403016467850940226977454283294132033440472944210075754170)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2525666087502454565110855187493,10304583255039596334212659381976108,30505942512520507894598563736075334,3833342416114417202387516213245815752950273911251343750520698368261918266258133609418979199130877332666058276378937277512,231611567192600728073285517981352256891466990481214316296133168525687384915019,22888965248492812401934286944727885354741764303136830729068227160747403277493337013324,80427462463830565909431477364587805774,1699015334068589239360397054583469428163074286135164177108327607655579588397711135737411058778,164843014325508965640800897648511597662,11374730441238154564039822926888709615152446565,2337507671391592660293560712295,231611567704882500680000321165836529332886368033614845853213581112607251577962,19428586284215732494358995423198492303016397038321858616898610942783002664453333269612,37192960009647294954606,1897361962527672924861314939351556699413450298808563173364244951676258625665318000,23041728526713354999686539709660297,28272896476320679770500748605334851805381073680885670208534365304634948823,3451291182378338634828886522032556548344710003060381306301536676035800,231611567934005843839965491957373644726610007969614711422437235681451278548225,127329805627843412513350450048041895234406668233275903442765615421624436381244019562200327,15543189193408193811797760876034218672774154098055463700129650487897875453153205042441,84415795418924465966611277480025079052,127329805627843412513350450048041846149633028206737069913811402656423769640496588715605263,20771683421097941411460480141147408,20771713043404938119339533470022931,3451291182378338811426879597956816058051640661515998634365233746885941,231611567192600728073285517981352123086993139461973035072021361884809718086967,231611567934005843839965491957373644726610007969693939584951500019044822498624,1897361963080163138240511243950770726130785525379318366800195563898809440457932098,1897366487754950246279026536264739743941707225610157249870530434636630348562120005,943036439411241374736469077629436664716900749449333358518896750089133833613011162211010720629423162211656,1897367392380728271255022842927221836344665285880796238524122199204499246174649752,1344956105356123393125586426054723754212765,32808594631026967679640055713871790968682891245424149874096718601048775968379753148076111466165155459792006126978833381375398,573444107485985910407071860383128510215267283133342737846150975249180512258549465426142960578454231137760,38483072530703458097740565726073578747776711556913774638108069455277597579302771877334273432171957536358857653759]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 707047768313805892608809090700624206791984741611237001337905197832149169777769764135192445996951584175405237760771138452172822780810979733174808778527311746629167967299439318497032908988973971148291718688644247436085913999896803611128789381614738779776223620178513832207003338177701153105915917247764563308121326575104366793356003928343011234051384740429798574784884651675589710508196069747108917356431755172217121587780126639170810582537844687712971497245360478046108559682430154378338600955045356911660026396798550057796796375023543013488415910137456236225073365063454588351270503817497731274034400888910302223865001441619844673379163153722565852897574192289964310231594404513101058728684513687607888509410036320085970352762788885536235950747349710130609527233733253204121127318534180481304192036266381210495803940057552133681747491049086511431550426338766870670670346174970358957360766413758849305142798333970889288255686743421209233670262862912049802365505763893068379064473367320120441148737526068313470954705984289378431777820815668909185332480395447305550857085509980928605367704224968881135206412703487725454814552113635070818440335185792759733951734157503241500104708075030775941072174720212106123601176614936473895407397952244858875970113892893116150386712123337932315168147926761866747796007205953889043216276553154913468024001516165822291215909955327018753675537741827142515700205759224592758150972198855864649197104988790015667984342118187990102063913496019611384118731680728707079972106877687269766627472201428265793833958988440439374391551109866860626963258949013441271406927742132434284618613832165831407097021795740841373275616939119960684033964010411352329422784817992227038776864183900796182170008829761815353151761128996642049690646072224698896551317230236380406132606345814473772940787062088757354010488719338486662040979222151133246332127504974317173925276416247961734059446389133075838250921423715861405997261221283956784956884610534606102328072635019744219191827757457851804220489604575358178466275237716092842733747167676612557768953118193259900213823368592304585774958683421808424719671938341020437230817377688703957125521453965566873758997034593986863182303666354723277676158717282199193241924298134572489116337245972543494970484262362980102938118936272208654316783272908998513769291224428775719712734397919241613605650016720912701182789024465378390231582228177062897084987844439704256535543586501905502930491410015523714693082584611941027662752976407752184637558299054479429022648019749637312794722471565395716079648968575361916212665035115210108245677617542312814379813660894667150276104398011960886899574362155334117949562619490218326625074274386366508826599424375152778464422467710082083095926046197021633379009062146486343348557001370791373611124463607374801501668199101587698255468762798851275686715837523757841467603609838187484823033584827324881323977582469978350127208019587498977074933637)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28272896476319072734370787592452837491041260738420329003094965337006751279,2386991415660280036321011318320,23041778044314926414897535674629681,842214023359779519067678793794066980907569388179109637468383176091712761498894357273373482874441651142194,231611567758808976835999907708834317154636904953490366902858757285664284163635,3169280050826692269940902641208,10714353062808517925247840111893453384009950129373811485591409515403206125434478528637638120783423,15543241093599876396752164581352675731446389790723278025762949436324681558150662274641,1897366487754896313221655776415502072671779725890005935719798428423029234552749651,1897361963080203601201794082859229188902754614698223645777047825334406928076324604,10385831735697826784412456428420869,231611567192600728073285517981352123086999786980799278714387586614222421507847,12549966921803050027306061890632912232094546976372771067395961695509707268824028921532608894648072,28272896385815518563633486081708011945408905165724014677888113118085398281,15543189201553911324577487323381960528133265948945647478863442443168456197686137143050,9817805417297810922429209673678607,231612120087236344340652228961464385140513799328441445436089624262199380754193,8544987157869528667955222397208499442165276259685424941308508082006872519995792712970048356957970,1043085770860441473215590091349790367475746664853570437692138315858642110989385893943108910869,127330231001700433304325860377015631424265651124298616500252898675079309527296388333780759,12549966921803050027306061890632912232094546976374233327318534332791786656223867123886532515020575,276875449727126210991505185,1383075042016571299130354170140893646208804,1897361958441785164376354963303236592328647799803658685793094513104507898946338599,15543189163555104066571099859380114164356282781436089825168000773963703814573509263172,1897361958441785164376354963303236592328647800468272683685552449556411429086510918,304684727138066730312482632,2535592586705838546647901323081,1897361963853414889717228898981207514225352356856705729252182342932951212380602189,231611567758820498782644500201483737465584252631995776413599554133142499442511,170161305839356538904511919130093043536,127329805790889530330519682098155421590814521911637066632710775624633056152618648611012433,1897361962638545753255027744421788105592229842445349440864252301315387721625059154,1897361962638437906882122602125903396832235029623833026322604591556256631503142740,8544958609025378183654333536612833719565504869051515499435434006610993928448917887940878807285592,4697640674744019165801887271478803659153787126126209375146814186106609462801420924707860598694736922533478245,3050424504739119251528302051175,2719956203573275398836908581402042931691407717816119764597901438672870574901903208,28272896385815518563633487543521919602110900831565321740836077953776303979,1897361958441785164376354963303237688454935702300312769380297491156188492939083683,8544958609025378183654333536612833719565578476726134231257874347586819691306148391005544950579108,696978713618045688164392671673345446297509,276877220668591686543392694,3723878398533314187198811389883,102809329023410585823691259008064817005318528830457719417214994630853381517986698445399337837356072892,231611567839646030504938252676039091922041300611874802423230948955389449682938,62683666407502809137240457298975544144410266831815525798772482359753442247123653461556785627825090394086571819007]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1140711227669467179940805745380527679676018584953943493777972076680549178011702324638586784024282793757873780049626039893233263438131363336551168189695383684267909904534646624958511435900499354042189723209299156659569204227970350303730498433551574052176761864117357274744311950970326843291710605974154934239924951556564593858415630447354830709637478355413823988671826574040618108115089155704601003378432164345860066232646685232230752513444281817392583259046292699422800446848659050617438828114185627324094769249755202605614813973348120602734070492600532064835025550642086919420417013633171363735756799592669305217018587461443544433904543902850458641088268121823819983779491066225880200683232325742692002244209081402696894599736764741712975725825661873766086808680284254391633421839835707595087488633950246208743360762315684558959250071736294799258542187818387922724084157423005348168166867962242907591393251222573709153919060601678510130367941237023069921281247974710785542045788903323972687267444932409086367085440391559549693442656674930513248969695158668474019036585994475155709750344068268605546674499485828029042234712100285361570521051958737038931872729898102024623126364863428406264061147801667921559154054222358034713136631904014118745331877363378794560156086139707861736225300697075619784368518440595360141836452021357129814820565227556890491344271297674996454618365077681625243203510796819438704592573006118433191678979430355956649912205783322719114127650160812619236823862942002949424567349357518103708936826380378147314059985075512247517131129814682514135528089342152295304696397315590351815832907503012500532457871359204268647851355814463275158766807265613334867159267399975849133258658360797862581204596779409739062197082191976846357613896516322427414724096689927674739470663737700316527344460088267092012296385036570639978083120615919921608972873011262007802974862869228488153914148562860785791053642128192823190169525083222424877335566578647531934217700556745293549605780714868990014402512301284671477086408810868893497224165470726609919426754036728413128512665801678248748208106675510597924830041218667460203930249620887066351596138615199352994433019641083590130863735581818829474318977528304637975011305977682786781493591969901076286107222046531939264100175694044122932442752235392631442450960592713576021099269101435372777643399420081053509548539559904615592103814739908946659289258116589076684966347438503291121520864480181170613332109643041421597054375141808003617334263733567686021023767329201059329971855167627447458548052872867230728155262171751070072094470589637666335338049055607863637677624580532308886811016639971315558148673688678248784572780669414781976168043680169217763209754399983581454878047638234706512157440885935608040467795999682078732042539895222660136457871670112586793295889636126111027005180447820963645841500090023835331789729532308583998421945086834624774883336615643211788269582433113402819899464722996703505639380117608312993046658292400920)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [127330109607143034034354040179950533211431587723256580121940794199620801932685958001410064,231611567192600728073285517981352256891471643347206067607077934142913332068369,1715311621879265128050544620090744453451486034381688608568150634064521436410764161627001110559,12550178777526574405343306399640628898279942923022748210454793828848051320223927481450931814023204,28272896464800540833122345297368053211809361966074433542039396422419169317,8544979007238642808600946519058179145248332136042123005367911718658896722938721945507525924175912,1043085770860441473215590091349790367475746664853302790630819369092273005711051880314409271340,1897367392379986813482306810603683273553217556691108452654848917374465479376060631,28272896385815518563633486081708011945408905165724014677888113118085398750,127330109599732341979868012925604946435547009767637572350794387995944805211670618240401631,231612230515225612621835142892780675679215201711433621495546839861305659048160,1897365583129077766039182066202969197772254937591404370732978582246723626839523598,2198811229143649199980993265935,15543241089075974794008900152297362360886375471765906694189331918806615315162244006160,15543218856989429599574043175379292265627172923096852872425344816608524743570747244836,15543241089076526771896078922357562780601311742317077506526197775023034569760032375077,1897368297448150631298779894941701384231695073870276733031875861895956515504570692,15543189163555104066571099859380111171200929511410700626371784868977255841169264296285,15543189163555104066571099859380111171200929511410697381126823535603946918572349931937,231611567192600728073285517981352078485502742400726752000584816588086706127269,15543189163555104066571099859380111171200929511410697381156537723767138883011479552434,38483200968865696748539743566689237513523609055104952839053229029815001059054567517290978225448258072747155866055,307090476037699436668731854,173312929543401312266109423491112741794251983296317012474941955742403329994468327599694684747103887130433349599729988515087401463,21156292846482323533405971036634982837824257479163894724969688876104543095235224574002717675616016213236722168161016801608191]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 86289183312558529691291533651160754081265021628592571802246941371726704391339905388050657463591990729920788426216989275360729404751843752721216388940556849608657510560817196200363687242020900188664750443931936559583868240889346869318379954712051570229836485134303833618208327205575794830238437865633866419782035367478862235022269343064318194721164216738179411844762860383216879742225742955778294773678483043525237282897185268561741278933903646257299357069079218330503171113694003700943408281948611187364015533386457204631948748180895401449523921098915470756393167898274486189102917793604102893509737981208884279591725909315768221849588449563556139493184571209045879872948906345595758634019305871420668768994276469955218254946417910185216655270639040626792439083222474268481141207429882371176200446635843279679938737427893227898911761697862182679273129105093632004269011840176412840511547256146318850235846985563939108536792907125819119673775346399493509652173650775593477884949481780363161652666371581732118861135946955088007836921769486881475649631943491815073568557003507393152167755769584852795835628018180582379064987065966243441518994633658650574267343355555441271066088377801839047338749678693987016948846624853054503884162914454817931289456248928757838205855451263301181343636130003354865510082859527400771235082450009250210619872431654191838350433841471601862774310631105655645431695121647816963261367742802357018136459178676466578196080098672856905295698626355005929919578678408763384780519031808775728408021905385796063652358945378644251848232911242629087425661227698339299139160944477303026303066597766360483001370177911131112927971276498703336033757494402919362703515472481804637279052980172970085284318854018739480411490586490954933175840326766764758651303352842474635377418266561909708229405224005651775941522119523859928938833499030530750249423705358203449867576219772360484821558180541560531545653224372960929115823227180240888133690880513577950256293950624152997683649496829030880843847887156228799615997305554175220811525282291285026700996223105111101372448499935504218827687750664234627363653769134002242952116747402541857423466255315763319149539109106270675928066573242487862062537416497255024876496889268496546088509479662442339698746806801967891013610150704220142914302378551106395396929990899465894930118266908088342044187915257873572907826071278525857165659435230621393709957607028554906289649429931890569989404383791600852929561990201311854845181342560559608202490665652340571502695943878949225537555822513990017709488756298392121521971745227852081795883131992184759309841397740500680770510658641693415952503393708761328710278507143763220537407622807514570321145089545199854001083576616946507547297281372351984149548867631675722560253272029626849166883934953367217391018390446631083588022864012892709567375660489755528989250081135853293838265565526210450038101743971175410713844)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1715391691406409329222914130609273495275766450245921492117486100825928811039647067332492083794,1897361962086190346188172438002295922549971454445352996981226477794771717522932316,231612120087193560418643806635176134421257012009348110897473438425410069021280,1897361962086190324795809674755648182313851572899866351252066124652057412317954659,231611567192600728073285523970220858873116141303645575123679071353609034613348,37486108081297681334885,15543226267687889458906482895264454897213405196378714178329212591784538165385051980390,231612341010568673443289662541584164798354074963636370729548824653526912156263,231611567718387154974899329192789479399818873369828227016861311141270510322281,1897366487754896295115882999152691867965134987381124585121943342657729615063106158,15543226269498576699605201044877050092945040753273396258267550467855748523185287414386,1043085770860485937377967446491035609436936024595242095874251447399106787097715511996690940546,10385792173606578073745673296331398,1350403942564537833399225727999505953964730,278652987623677910756531316163236986294768668318679358340444829721928122974923,305894244352561382026789772,28272990837777912318931274969160611242305968973408543760732229062991233964,15543189204263702177796154196993998516607225465816999309702359873114527792758256518062,1043088257719560883388421443809426780131180445026781826081726989521950900715613104650970940336,15543226267687227053051427403266516224364683761812415411390299103644472081457764844468,127330048876457407279710561692707162234026008623957554709441823410888540000382584078943175,231611567192600728073285517981352033802333278516091354498363352870961235837899,5211402297994621187656860499818660719168536544917738238885469617455475255508108829960287598564915955357598668,28272950397857911592971582968637980712195344519799452013421603877435687885,15543226267687227147430986792981609978204917752491285663831358353450253862788087628754,127330170330367302958246786351215753964184910593737314556123358767303416284424251282244587,127330170330367303068674727899864774563141004390169721794610470103589372035164044907824121,549939509884731430982042440486895825732602,80936821800055238655949708367133962741793387007998336041266655265701263470883229511889936845680460799]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3456457906859701177807592118231388951409565875901140670948217156816137444046225135288620196292685667993305142079489155543185316589954570741784807469124635308689252935716959608866971496703842198646478918103693426415159154648925115482300488727661319751060770420323702134193228062722122052319735081115309438650315321559933698083900791248632346798980022186133090625232722968727282060637789916590266009822807153006163348365949790184958846197029904474448063471495651255292540135138218796420384403415046613719156630955302182099881468382653138831790366154104191507374274965018743621394837658116146282850362397342015711013863900144120176126831903455947793767875165744062857085312761547185693868086230670554963873253250307004735873461029815074318489225236325805726957660297698596305638334104244980038891360026457966185295923625796751215835377774593964688088280407128673807657194634786230625169857576579356747401334068665244833726870092140769321509951241471293631436674266030989236811926818983443977736552108126736738178880613380401876025474664640708969569489176640723522276622333350329757779426803729271152983112965295698945970414877417818888689289782853502651123261093684376448114708362158185177544693365288985324088530007773938093409320668189484274954339455981558426007909677567319183019656258989135187112267934127431482081960088099465893878528853417169462493006538099058362029452043979070698034491909305593200770319448153283590968663571547437715744670433366345383817926281844048375245396578799549434476616015742347593864214004213718297641986546092438430868765435154694984461699178056105760016918666969018460063780184047944521704540524174104646778273196475227990370240816206971448860991493099979790189846905761098475391663277832209744405061002435818676858551700362347530585523170428465760238267512880972032745257049656076890668850736576622609802430575717248266344850904673587155756703554588504084556633956776493176880642008170786164645612982331747170593695094505901063219350625016019851909303500178575524314413712799382605719386380485493688169130057519818345903988965412870340425590541559440620146995374216215432394355565175161308388742903452446789063441228791482604593286496553492623941593501065257437838363902609898213820632587091669725632799334812730015432993116035338028740279805642254176883232968858311713658212816139865048508400724956468525461187100191485117340775340835736805566927921620030805196243753111138383072533283597417531613297236142288793122402241445059869316755286962156970614555124984304323309217801529408954305788346182651447682692325905420590347034860240003995396592972716984002503614360568722115232342044258921875861328692222099955621873313898192582563877974858170713146515868770115469615984952590940333307068703821468192861867000494167964542824905454870139941790642130806328486806542097850897197624454890694495794089352742227483315299074552672430148689756178385538522592912341562917279156769730171217986218851189220720766283055704961460033095369)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [421298986461989858204625339533508001845427127856265924763431421357]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 430 s26 17408 (Replay.Compact.unpack 430 17408 153285315497883697889121934389135579414009310600236884228150385686998338900872466573630089800431890595760612368776377372527152206290410504351059530985566070618216175007460946499817364911525058760820002827540524210359044164690796438689028595333539695460919185263998566627581880006930275437898542591636506236416355447937040316410420468823558280789883025109764768830153536534913220488344311384216448924988519046987510168413430033175689428295345644609022391626584889766559947690318014137071586183887574953173511656916290620531252129366654813028637912911244672294243920706900508585443202959445347874583930352247141111876802530572934479427361379859635329433622055423380806644814036283668397889409176247966028036837831533478236798578557413496306265599863179801719820378589208810615596878474633404165852667125246942616787952299611995838870589523401071241741714082549007297243582644160378689095266064076656618542296856876148540161407835030740142631991238447437765780491061621937261751944434293817803710762511280833997683182477935308182296562045591012207298800294786730559341937152063727596711380250269065595574186268277526992553880955537848856628922437614751187611541951448086060794949695394653451086292776196136908466133426034761978759972575422036697046854705998044038988691461690819728016308605762470782894147276868128676630925584778290710447433338587798262255252515619104787975746758702962412455953316762623918169382966120800957504614268420267930971546442545548624440252810676339984216548046000915579387706843753180115053513364791308939857980038741974531576872108306812097303678436915764008713185524373071149751051263916039880878143448000056189308271571818419809547970385847982474741795183442532171215903508999547678670993903307138500049106063732283866561899852394946228473110089116217973777014589548528343013125113487481859575685011902530740340772577969912033257808819824182043028416165031025964771469190186388410788534859241137285250467290268615450567566794469594378446988631238781196817330435697598011225797698458466737488043168313362238662633034631538849431711074375125666147826298221290379586274001441584109352286285629693892324633595917011572779633446439424016318793420803854188838752681125558848786855789119715839744538056922393319049415361153351409265703647385438128363775344822671233863622588740991522713193417064504432600040392344768004519234255796520479028459892214535700106642660627873206940064268447554378)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481551798289781047272851931653112744941075824640 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17837
  rw [show get s27 17837 = 116244402085899461818724117706481551798289781047272851931653112744941075824640 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have bit15 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h15.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461818724117706481551798289781047272851931653112744941075824640 : Nat).testBit i → i=30 ∨ i=41 ∨ i=53 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=142 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481551798289781047272851931653112744941075824640 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481551798289781047272851931653112744941075824640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481551798289781047272851931653112744941075824640 : Nat).testBit i.val → i.val=30 ∨ i.val=41 ∨ i.val=53 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=142 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
