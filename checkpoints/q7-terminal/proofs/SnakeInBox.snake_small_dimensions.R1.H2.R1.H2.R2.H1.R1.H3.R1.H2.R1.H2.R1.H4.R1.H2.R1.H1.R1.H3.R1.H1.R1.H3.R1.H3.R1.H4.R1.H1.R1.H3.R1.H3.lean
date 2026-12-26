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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 20341569134595) (leaf 37935634227203))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (leaf 112711552966797))) (.fork (.fork (leaf 7527046280383705464964) (leaf 44531361882121)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48930482233367) (leaf 48930482233365))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280490633))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 87421711769747))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 120407060603027) (leaf 8043618172539877081226))) (.fork (.fork (leaf 1286173) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572181645)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 52228882915343) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (leaf 8191210140077751713934)))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 35736342700049))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631633))) (.fork (.fork (leaf 123705863954589) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 8265006124671624741008) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 54428711542787) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563))))) (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 55528357404707) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528357404677) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (leaf 125906229502117))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147)))) (.fork (.fork (.fork (leaf 129204361715875) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 33538393350181)) (.fork (leaf 59926672416805) (leaf 59927477723173))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292645) (leaf 130303739125925)) (.fork (leaf 130304007577765) (leaf 130303739076749)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 97318524510375))))) (.fork (.fork (.fork (.fork (leaf 105015240155307) (leaf 131403519221927)) (.fork (leaf 131403384971431) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 132503030833297)) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 101716973740181) (leaf 101716973625493)) (.fork (leaf 134702591025317) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015777091751) (leaf 101717107859607))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653868811560468630) (leaf 101717107974297)) (.fork (leaf 9150449853405299277976) (leaf 34638710399027)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 35738222026797))))) (.fork (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064438813) (leaf 68723570860077))) (.fork (.fork (leaf 68723839311917) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015642808479) (leaf 140200551833775))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 35738221944865))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 123709085556937) (leaf 132506252353741))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132506252353681))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (.fork (leaf 8855378520966094717072) (leaf 63227623530515))) (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 103367511432038939215151126)) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 123709622509721)) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 105181121531399715726983244)))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 123709890928845))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 140202833862875)) (.fork (leaf 140202833862871) (leaf 123710025162911))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025113761))))) (.fork (.fork (.fork (leaf 123709890961617) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746396616225063072) (leaf 1859683)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 130307766132933)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 57731273252903))))) (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 57731273498665) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 132506789404901) (leaf 132506789388489)) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904)))) (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 130307900137643))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 140203907735787))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 70926084202545))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507057856689) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880275))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104664576229))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3187075))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3457297) (leaf 3358995))) (.fork (.fork (leaf 3522835) (leaf 3424537)) (.fork (leaf 3473689) (leaf 3490073))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522841) (.fork (leaf 3391773) (leaf 3359007))) (.fork (.fork (leaf 3522847) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863)))) (.fork (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3506473) (leaf 3195179)) (.fork (leaf 3326251) (leaf 3391789))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3342661) (leaf 3211591))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3227987) (leaf 3391829))) (.fork (.fork (leaf 3539287) (leaf 3178845)) (.fork (leaf 3277149) (leaf 3318163))))) (.fork (.fork (.fork (.fork (leaf 3375457) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3178861)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9663807495))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))))) (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 12080021515))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 647179) (leaf 1695755))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 94567664025616))) (.fork (.fork (leaf 98965710602256) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 94568200896536)) (.fork (leaf 98966247473176) (leaf 10201194520))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 98967589650476)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 0 [29, 30, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 8 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 42 5 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,151742536912910,362875617185807,327692318838800,362876690927633,433245435105298,433247582588947,433251877556244,50583172648983,332092513292312,340888606314521,464033908625434,340889143185435,464034445496348,464035519238173,85771840229406,94567933251615,217714846175264,376077273894945,499222576205858,376077810765859,393671070552100,499224186818597,19596021798,23354118183,27649085480,55572729898,57720213547,57720410157,62015377454,62015639599,62013018160,195732667797554,195734815412275,230919187501108,230921334984757,230917037920310,459649822396471,477242008440888,512426380529721,442056560644154,477244156055611,512428528144444,459649820430397,512430675628094,512426378563647,398961164933269543421546561,55572860994,58794086467,55033827396,63089119301,63089512518,63086891079,34536232497912903700553,178141555494986,204530908565579,239718501879884,204529832726605,459650896138318,486040249208911,521224621297744,459650894303313,486039175204946,521223547293779,521227842523220,21745864790,25503961176,29798928474,56109797468,59867893854,64162861152,408630210234900743977504865,32174977212080062009442,208931102888035,490440443531364,477245765029989,490439906529382,472846644777063,490439904563304,208932176760937,204533591281770,490441517404267,552014168559724,486042931925101,490440980271214,490440978436207,552013629591664,34536448719079703908465,244119770468466,230925091967091,244119231500404,525629111111797,525628574109814,543222907768951,244120844341368,239722258862201,244120305373306,525630184984699,521231601340540,521231599505533,525629647851646,516831405510783,552017925083264,31947657345,33021399170,31410196611,31409672324,31408623749,33021464710,31947067527,31946543240,31945494665,33020809354,33019236491,26576785548,3664450022650534889795930886285,66311590030,67385331855,65774129296,65773605009,65772556434,66310475924,66309427349,67384742038,67384217751,67383169176,60941766809,60940718234,56645750939,302267762492004626020765852,274910391472285,266113224183966,266113223659679,274909317206176,274909316681889,257312835670178,556418657849507,556418657325220,556418656276645,538822176313510,538822175264935,538817880297640,279308438048937,266113761120426,266113760596139,279307900653740,279307900129453,560817241297070,560817239724208,543220758712497,543216463745202,279309511921843,274910927491252,274910926442677,279308974526646,279308972953783,270508584964280,270504289996985,560818852565178,556420268658875,556420268134588,560818315169981,560818314645694,218839483159155665702949057,4107749085576597699,30507002302834934255472677865918660,379611858025047785011482822,25962752060549764298613802255945928,3723878398533908715133967536330,35421856170492501987532,35421892403824187412687,295012731564574974149791953,2416686261896018120986900336850,25962752021863400147132925538177235,218841106616742743149580502,394127675786517427570020569,295005647204103767823323356,30506011840789485172599468301488349,25962752021863695240977312612389086,311907879299243541086212320,23909610725211147210977,2416152803,4026765541,6174249190,10469216487,36780085481,40538181867,44833149165,3490025711,7248122097,11543089395,37853958389,41612054775,45907022073,129756063437050,129756062912763,402469848453372,398071264547069,398071264022782,402469311058175,402469310533888,391706724319651455163306241,31289353326164871090434,33650536567599693697283,33650680682787769553156,394124871286943072905269509,33945864629959086248198,186939257491719,472847183614216,481643276636425,468448598135050,481643813507339,472846644646156,481642737668365,508035851194638,516831944216847,503637265715472,516832481087761,508035312226578,25962752060549764190503219527389460,25962752060549764262585005237047574,2337514919485463383937099796761,2476167837747515523381427867931,110874169628,86178107677,37635807919851809476897,379619974628471217820340515,3109852885197285618142229631268,93181881081063554290827707446968378520659747344679,305892768649057683332469033,257527913381994995692802347,276870726549865660946780461,111947911471,110876397872,114094936369,29856974723800339790458176694391090,461828554846805744978694452,461828554846755158853521718,473913975381508598435877175,2476177510334555939557612818744,494455678061052546466844986,24339961177120203982164849943744828,116243075389,291385511383846930658562367,461828554846805749273661761,295010370147117758516138307,33650536567599694778692,3268312835528038054057002471750,291386101679666085457367368,102823137610,30830500685095895032031022117589324,102286266701,113023684942,308311653576219430940381520,102284431700,3773395991840173693419877044565,696981374102783336584288512231770890441046,110337495383,3119763651097492908273139454296,696979375635865440794415236090395668844889,478750269027835068952154458,267197991683150166724317534,37783490022612003590497,2535609512110016986025940717924,267199172274832460008264038,27747218134252147839336,2535609513438380717716632736105,3783299521305122794240196153706,470287788290532664729211246,32616671994013257273712,67797605706495997883648211980384342388,309522645683378482124132725,24015571433298488652639064568369526,302266581756288517379789175,3723877189608053071708579172729,461828407236833154376339834,3763492480381354750471275680123,111948763516,37783526058004213338496,102286004610,25475914823453546451572389402186115,111950074244,309522645737421677652578695,2416724951802412891149093212552,3525797111177821447951515521417,3723878399419406515654096589195,32616672055589132177807,46773449806549502104435078530350984275945695023508,297430878405763610013012375,2535592586705838537843216519576,2535592586705838537842948084122,2436495720376259463441191571867,37634654943360616010142,114094805407,309522645683349892941975969,696981374102783336584288512231770889916835,302266581756288516842918310,37192960000856571285929,309522645611314291016176042,37193104116044647141807,36602664210315653419441,25475914766626949163754738743677363,23041728504950476403144989771960757,30830530399284500837764638853992886,3109780340941191454815375233463,3773395991840173693417729036728,70456386216624323759461067773664432572,111946928574,115170382271,94768239040,461828554846790351815905733,37783526090985535410630,37635916008439206875594,30992789678531565930422283925426635,3783298311641415349487571767756,309520579431803470082380237,2050241501534018357028004041169,137589378093602229295295874845176205778,101210690003,479958604479581744309408213,400169500385016218778800598,70457359891139638563532955323616924121,110873776602,16795568477046364097737840768061916,36602375922738318578142,115168023007,3733781910583005487027845075424,696982703574227489305465605738508566008289,308312981777792938081489378,30506011848043778176258150432543203,2535607095586705433272448356836,3733752895034952956850416652773,455783925748717205942374887,2416735828444972180940004954600,295005647204108173386584553,114097164778,3733780710070000138491606798827,37635771961429442105837,2047375332365407694500056957029573159162350,253228318989209752806616308309103350260,2416686261896054156380989067766,696978715322273227601225813210044405649911,691534197451419366315262964140858274222585,195868859424670205243167226,3723877189608053071699988222459,1393964742372168101180394822171437873500670,30506011840789780536686218076000767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6609341882111314478041310069537537001902157889914279735692117009567957403223987327336805072907560928098174630997446126041909469826599618316848112676923935395643213875662072921992356949654144032205576980753180319413441009805896286524999955523368230394355178753311251680582044265716376315758027207366976632849899120474015301911067468015360765755394767280439532197644616847928724534512999005034935758248108777557311748574911601339278590453899467704678342469918466441751323265992086952464858883212864576551820345614419652822179445561232296553075249452298288839937720970041070948000874877940023049866800749010408268212009706875862723415637335342593312593815871898463357556204054414454569411912356787230306242812657185936892009797497530293180124535083354081423130277632095949009429186972656485536983904070372265301995546123868055699073372411682459150740280311184583827774452434079855936212280434019815376211552110950220837839868449378430576913649544071039953054940641410498849427516786538268329751045445457275791488731757880464631323325689165409265998085913624268074480150799598702631224662135890120566778611380983106905267639757440769370545993006207841129397612565464187306527420776598570577697841321425642243012977651956635610909839123067152937596914584717491066452714048525323278666060625216806458312590012459926604124180148141339911028974049452494570435671392608433461819506722578251107884307430239146145780231017333578741843994094277844298883144999037158657625587351514848466089019648344907939966528926439406906671863882443507340001348430100823140857293413041282186467120632829996199218260299625692109574726707334022009921997587168729191917734870398919138162861268672380381105397758932544302624614626388338958162611760061730943021238988077298402318358914442620309252458428911213597653192550299559602960318313812475951232785839077081290972347285739691628544192890361535268096982225472823923126682155700511918478699609608065034756881942597521849795480718388950128641990151481108971039138645762894205977530838919908635232329353159090515390472031761907938463627072834757164093497769160719868986782482685104429858889799666606975395241932102989996784746431014135199382277553357059129247811367905941563080489927753588845580999383638987246073329441834190129757174080475353214697838049041243735759579632088644889318845309285296863290976860108542414987635441427801721291726339532196895896115698244164837423924733705525489392361961192816493164316532918079803338466538643250584018095134671616283714742349542489382224730620832205858118950055478499620576269034950089243222014269293898106236222128746709229147275866797437323808820424196032232640220217544755244068277725098151921837543809718599998339789469230187564382686904940934418392822074003524583781264889535684637651295646414320754114805658597107317043050025307555127947996763702530570823002430599807268299710247257265129978139905006184626542841137522910796003905989595424396721203987570488176509644632343240745990933491567894374567130808723801057028841133432466127581590816424353510839295157125353629021965130787547867714490268306558544032779523507155728017029588547340887221493203231737312324752075689657272352355912982895143246574410896610717022703047536434792789679411401031871627159059648064950243549427399537524428455998231632303116995500148718103824742795308135234816598731561628740313049616540126278033045175749019676050500577529622150886337670646462986397232854279207120518596440802053103182918964001025272978297260314633143369696684776433537129924695537599990572958580670780983446525384481475643877273385902899595340465622981327469197425307738342963431362097813081169121853145349041015996916662590504203938080097025861565049900774426214104155058813177336216201789632641351189480421584294997023211560398079485402024773111096480964153395947052679151302276275351471246895311048396921020982859712143978466971828181340661461072604740124375273678108918527605623990033284115224783711652551710174924610673382977800364517450437569339295269647743291398266402952681722772086620392259749488756873049383452698764109563632167106726949379701068774322441261190573901451006384516945275279621741341544036370989347878550879390260471149701051417224891954916554171318027379721269725457922297341279483165094502803786512960348834987002633873763749883896438906426671619511247091072499714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533908723922275439104,3723878398533908688737902825986,116242878979,30830530399284500837764638585557520,3733780710070000138483015848465,1862074615562820714623477649938,3763492480676610742045980365331,2416716485631858351272060949013,2436495720376259463445486866966,30506011840789780536692826153062935,37635645825446913348121,25962752021863695313052498836361755,2535607095586705459660727423516,1393964742534496709901968523254081916015133,102821302814,696982703330828645146361929322973008728610,2080014525801965732134944946546010033033768,31289353326164871647785,2069166696128345225447508863902661367042609,213351479155282403686396023352931914295,3763492480381300654491941311033,3763492480381300689674971222586,30506011840789780536712618435154491,111947452988,3179160593728676871368181158462,3723985993964926174641589588543,162184964378319173067663356096038965824,113021063745,86177518146,3763492480381408776077034000965,3109852885197285618142229107300,257528946742000473762337382,766339856098393031370551946041691811636660747000320730,305885979580639835958940380,305885979562621034839184093,114094019301,113020539622,86176994023,110873252589,25962752060549764298607203038302958,295005647186089369313841903,20528274693986792055417305246896880,25962752021863695240977312612127578,109799773019,30506011840789780320504639868670812,2416716485041508486718147040093,1822468994867658184605565195102,24015571418791378817272311907095399,24015403004543193405155310282773357,3723878399419406482655862362990,3723878398533908730519345533942,3451281300109727837098823671504886109142603608126734588495038948283383,766338392767963908478043352027352761738814433652610043,2773151323824055724554484061180,30551159257857120375807]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1607280992381427357200506743991249076977206079639577652542322358048940202582730170542770419354763237680742432879656779240443625916547158187427519501090387818715907700861827887267914879605890712931414127614021433118835974702090051713633494185052440602338767596228595943737070872542860167116724108073747525688020255758690737162718124086286886408483257082428407575122785323246831708972913592217093602256087016689870821387272056687887652541161667563813349850185527426520458968269930081296347020039752316726802742654769737010469496693530244439002959530738220440768915167465052354188053258413530789348839514584083135179741050364693323568566868522634759406174827139347586251579046660633836476485969681925840417536644626784258561355150965284108687891021143701830370046621854123859178791387978398283809793010198593192906690778094104824126974781288125895989760571759476553209048390782823716612861097093168062252132938225468664109410019270996045947853897616964644704110653445225879157315060431896567732392065205037937872939091034509421059678315431087678344488618172655298298616164209730736505206514757531063799792407815898060906155800050522441922232159219865265753030254055438374151716886692013697571861013638807122252034045215436686458024053908349195329180296995661041701644900696969222546612163354899766214398326304904107536691582897301460152574508566386915131679092909396157901562348324683864270838820612930426016321248982291605162012587912973582610251420329177751956699679135590353113698379955857463906921675682594263240570119186445937153993797618282308200349839293610273113729280016869107773451711365137761945512759139292169803775478084231796909981572024157451905005237802050035393943676733177414049077908869783788060043956474365161087985570014840739555456193789872514137440699383168756260715394490976726655589740265116168090169016347191269423170661577121824133483482235685823884972531983931385879680561577803965877851633503254756474927200452255331284233746814487914688121469788661658111306305617261697494824004285837212556636967768561723701201333353849798925676271963349788871788893645698086999248850735698540010228976026728099036781589934666659113180765767404103711024958198976227490719514323939023877091596845537642331817308716567398589346777553995775885943184702850724940746658510048859771761136899920921918077609094871843055384171449817636979355137939216053810740555378848584028249066479804087834215894528504169249468350570101094514983292200122199970140993316990618634015191787795677937986983562537908745621048082330905912701390656847566831500742910276348233433742918391951631791656075519114179928577023564801715204128777157610863833359822198272033214551974980290224877894965942150607509112587836734351266362285540805155310194737441331286405080582698965476107339268323248286207089140294479854385849219992022600294279862368796876303459817531785040809018182689999318314293309700928645953040842865722442826664467847281258967834993456563095329449097445575521653106752749061798380663093494465861733180440328221605918830567584166740741097089942136)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [116241765392,30506011840787714231125196656088087,305895129976429694563030112,1043085770981939804752815192353327322204291614835451896294141441411686065778944083367757321315,34831632655246777521253,111949288550,2416744296976998214634350711911,156867484428278604078075700368811660395,696981374102783355927101626065837685216372,83086648750900355681845256572353123446,489630011036498777707058304,3723878399124258614864468776067,70456386216624325530816945786311742599,9317956058027188911068416241286539404453251273538647954571,32470161148251430589581,99063207054,1377629194593440915545604265296652741776527,2047375332365407684828060050160025454384275,84415795448678549124518348053125010580,454574999821002989960434838,379620269776376397172642968,36602447773617727247514,37192743583977506772124,37192743713720954688671,3783299521304906568672933287072,10304662526724177974439851060401313,84415795418924466409405199440967668899,696982703330828660867710300640776039666856,304674690433802035743036585,696981374102783361978372380764608531010731,116241962156,696978714916565614411619260651752140182710,696981374021574484519590694426090201552073,295011108088938300936131789,33649779844097590301903,35420667275173707650257,36601258895891119215827,20284846164662158320711406885868758,23909718829193849738456,305885979580635431469421787,696981373615926245292694270235690526577884,33059484033738884519134,23909772878986988360927,32321614270791040505057,3783299521305050712447506158818,25962752021863695295038104890938595,3763492480381300700669818606820,680645826567375713745676341840716476749029,25962752079892577412450068075025638,37191554706249824998632,3793203037191682791817545258219,3763492480676610709047746139372,32026394321216353146094,37486702611429177890032,3763492480381246595901639005425,459410703171527897864082675,295010370147117757173961972,25962752021863695313052498836493558,25962752021863695295038104085501175,210648890653721316754821061723883649447436300705293005856706860299,680637185043761743939122031412482794525964,30506011840789780536690616122512656,1125473186451626877995780006771354576774523099680019739,24015412928616427339378711030011164,304684728561435151883965725,33060384698677232178463,3773396000105323967916474635552,85080734133505069652937873131429991715,10385831803405642649062245852812587,696981374021653709050014098948264025003308,25962752094399687247816819125556526,15543233678380275646680341455092644455202969214731065902683742812136957827581802943792,15543189206979456760004691769715853723430934086832347915481889133644051948419960247601,1897368297006425398295690213866597204999685006845694299666070494867373899704669491,1897361962638397445570562630990532848295005126931373500579681339698003280932082996,15543189206981113246534371798166852336686920181535912363371551673196461728731067553077,15543189192506991785264512161914841429917370836568832171899545903026401787456309400886,15543189207886733064790762526142371307990280901010947061723078060787895135494174905655,127330109584901000803035656430050113801178200609856071070945358556250828897175704575939900,3763492480381408751883483223358,85080409446555291025279223808734008639,85080734133499024581226028607584113993,32174472690159508329802,34535655962384952005963,29517817271173190391116,31583672463447323907405,29517817253581004346702,15543226270403202181046080330648785773875731695871732696556105335597288310614587839823,360275537912893099765470544,442483380261475680100226385,355439244482743809409619282,2505817944724565500779637282131,257528946796054668970464596,297423793973223807016080726,3783298311641415378067088446807,30911660032861337989466484223645017,35049271596843900279592537636476250,454574852247050402700891484,493256788495342665231177053,493257378863210619048629598,4278463442890525758129441543519,4090253029095270880087980479841,4090301396164705704361229620579,4248735956100614165207198209381,113023030630,4288323435380931724071840355688,105504937321,475112864947218479671547243,475123491568991181428036973,106578548078,479956833592163865285170544,484794898125908214825686386,1897361963080163138240511243950770726130785525380048533545927024034069342480995699,1897361963080163138240511243950770726130785525379399496438610170580503030439843188,1897361963080163138240511243950770726130785525378993759114854308624644292677178741,1897361963080163138240511243950770726130785529367894780177503856108882101332317558,1897361963080163138240511243950770726130785525378993085668218939666147417497376119,1897361963080163138240511243950770726130785525378993838343016822888981886221129080,1897361963080163138240511243950770726130801866244576974686039780349556476907328889,1897361963080163138240511243950770726130785525378993085668218939666147417497245050,1897361963080163138240511243950770726130785525378993778921894937190728691063166331,1897361963080163138240511243950770726130785525378993224324757337340365536255513980,15543189201553800896621128128911107353768546107815506476212244710640537628647617435005,15543189201552696536325801637253198408829536522684222277706807856141465506273890899326,15543233678381490354020921548746020911813180279384457961712092439449124617659400295807,15543189201552696428466268110444713788463395023906046832831417143586125114772730418560,1897361963080163138240511243950770726353831096301366146163058619050915725132666241,15543189201553359184854933532828711529393360378186549605198411724643875058300522304898,15543189206982217647269616683514591012613570382880972313994316750870803987734346044803,1897361963080163138240511243950770726130785525378993630369090222945095703168259460,15543218856994067977547907331659939799760975060826420759700088348249805520380420396421,15543189201552696428466268110444713788463573489765971637874320952060111962147560330630,15543189201552696428466268110444713788463395023911363744814556807077740343013852059015,30255578934535570724232,34682797512225863112073,36602663928806581245322,32470161148247404025228,127329927459695975352862461154819662759484871785711434131739941048069067168084838044374416,9817716331555491812103613364082067,2505892906980683546669371757972,295012731564541987458782613,19797969280834683930549271726265750,1897361962638397445570562630990532848295005133578730503308642318706813010954917274,2505892906980809614469024880027,15543189181648059748632834778327790508925414652038806282701574502416410573667304445341,388084079742198385351595422,302264220284781501363099039,127330109584898287699330693228214945630996764557920977761918162164327548257732257570067872,30506962616218127946426125511300514,307100217017576215792096675,3819512132756706725,2416735833167861145145346495910,4697656368269905401443306385594223425848217084117243882232376257266356907970548350873851397334854070220854697,26043881732822558899625518589285803,20447046011897116604632826269275565,308312981777792936201655726,3763492480381300689674971223471,8544958629913925491780171982199185838668727591237293080766532548476231675705391651237401362699696,8544958634889404392892291766393062201486274053910015289760035119057194121357404265460691993859505,15543189207887174776563539140454051956534086507370133740444648144537632673036462167475,249913038346299138246847887147439756726,1043085770253298148892158217713918731157947122664890603863374596640866157596161323505799894458,295011698492852656843920828,460619628919076135833966013,696981374102832883205835612903788915725760,1377629194593401295419422526826369738511812,35569592490168375711174,127329805953955552121679753842917357413106264389191165428881324955009321542950444063495624,15543189163555104066571099859478220819197425118605818583914933333388376767014282171852,1897368297337722709496989080268186988516402468608086358929883468052692868453602766,573444380959080186679310076109788029383536128101005908526189619375948473318642464793139250226722822395344,2436525944407211570107343934929,162184964348604980624268238839980660179,295012731564508993519982036,2456291877425353621063954339285,2179001772729533281170834888150,15543241091790624840618281411022510171629676478832886265756642109436526250345016301015,411048357058066173695497689,290175256011325970941253083,1388519560130853821529954436256943968490972,696981374102783355927101626065837685741021,3486308759976618446889656784350,16950613574683404086865992612748328347095569887,2535592586705838537851002164704,83315049540807017343475764127626766108254620751333,625367261009063525255533205211560501327004936663739599424392992230,34388838702500582397415,8544958633397252558458807922592251036424920864295998444536863858071270361710426708354345101923818,28883300214535773545715035251447275,443691420259010822885676524,212794558696989165732795885,2535573241531253212169137591790,3723878398533656513547049145839,2416720116099134432634810799600,24015571418791378763220315990955506,2416745504574418062178744145395,2228558059927122110506181629429,5709682307679990462751960078178052320597382647,307092543226093552830649848,3763492480381300674281539540475,2387020430027524740010880669180,279289906678997778231399934,15543189192506991825704432162640801121917893467098278182355262536837260509111724774911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6709557501963110264338469227809681371960648367235392219599541681164937231375011857381188756723556246297238816948748985624306178526171076404723491977133459345185312551271095990955569129606877256882684790639770332478398433685995214992352073517588828401945345100567157323543698187908210680922655125054034359728842211294949507333264577631979988493915787405433681900155506094331888551380265275755737367765738149016994839591158625097194443433770387986982587218788455398172637658462192524586194089835255290666514054009370493065769229025736139568753346812460016064009874984891191430507217825012219475217663128276322113134374447881128407013795709670768636607885913573629523453867282550204249940415905227689977335414801823947381308548174671294150568148604136586495706302292959337686403830448675776463669050066571782103057995593444311354354783507740670406653718031398632864192605824490531121512278537004083134634319627819434129369517104903747045524359222126423524447863279518479144335633191846349598383800636370900113332099980336605883102157499131704613771261718281029711441338028175688869235706727397465621679965817334394392664774507001071829927082278013966434777291159639537170720062583591003825194358484122576519145481677103392824614766213626199868730803910283225788392149254711582726814022276959319041006556645860528229410353430347192584665771687452952480068553410485736454923752956672188688762745866507201476446114040807450031987868166588863132923862064695191319045580484608510946009170408904767092518310033688853538457958249512525176959726482587141605551764284102547278886578604597907813724049035823822985269934922681870591207648473214760042087326831107883104020087366530449326962744657149355525382969406864897009513895017586037352503376523519525700065634948122941268914291821314561831726125774523843907590035567972762000468387661022729743908919132471782478710611568723383645267032897630807988116613330245656448087430726963187145696758974114039059876807387682445940655826061539565464864507749074926839486305713987928624451339475439486088075251563937952713803686945394567730477209789567307843151631975167591286087214324744964115822103179208987136829906173796888219744528948845320829581183781445742856906573369311483387668433057077771264866626002972623022300453477009987662662491865060020974203674857647152141574161559830032287682888602374030839798944240274439953984779374787468974474161698966785363264640761624070810884575343359462534638200636975844388139336818870896464554968090318751598690396665503942960431753422926849628636481224376234537942759216842973484906500110783802147369141761739656427064837257296110767147204314960928326661047776431178604109828188875556605436052333369094603489415905463701989572609831532124299703686015335508816921848737168414384914171848211634479694257491129953054020511047282278867976883016345291763748758272331560683098750331695857568412386258258502380509092958260258591049931552211212063479763429741111454191469273721708933303374428653760195335426166425096831667759043071550969537591737575942290764365253990428860434737211732681730062098386326063454955740872502159261655628937371855675015674261851047562336124694922736185328091134906458901491815851862348384145279230732033251767250297093619875984947350693076744144542234742753322321300151361092342774553570487405398772721585838480940568140052403910671497448152675943588483754748429725702550273142229566389696134204172573445345905713434256552662994476134798518710460732731458370261070548037554808803669346177853618194533128129373316422656047146937149031125883839798528682849851390005303323302576513145336790780164014093902129031420873494436472417551009924638280289073514763569090525)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36306615475246240863748,37783490024808610928136,10304672454428764718536550725424649,299847992139194520522987018,309522350535433726526887435,305890702469599640033039884,2337458098201018016701543388685,3109858921414632362678089487889,19148892559436573398894741836928530,357857391305911442713318933,9612937585880030404177053209725538007038655396531092526621,2052667653387236356515124800078343146804772,83086567542033778560863185592665511464,25962752021863400093065538874381865,127330048876501739350272231641396899236613021779142991178157316296174855553942768801781293,4107742508908418608,295011108088942715088803380,85080896432399607344587011642351162934,15543189192506991785228310258135703927797739999496098668642974084957431337386769356343,45677323562231731524274072920384882694458347558456,1043087760396272603269923335003620866356512157723714336991674226065615342952992251173885941305,309522645467177120492656186,37045314008291889780284,295012731672674566862411325,32911838036754411623998,2337507670653596706381431477824,295010370201160965587342913,309522645467177110828193349,303472260534549017392715335,2387033729982698209565729756770,1897361963079974398866982983546766358944036585988306377528870817927847353617716835,20122378881261805460403184486061668,231611567934019008679942132574903105989681755594498760503996744100245505283686,34831632655242214119016,3179184781248089192591434487403,297428959638095568348845683,696982703574217583366856150860193460917876,2535592586705766480249178592891,8544974933166508029248753131443706736564031131140050695561800306675347178637327330544297872168573,295010370201167567220512382,309522645467170511610943105,25962752060549764262578405214033539,696981374102832883207163850541287111136902,696978715322273238481558189741706977777288,3109856503562993133419739551369,15543189204267788416042528249965725829305607297184430075826140397758174960137068844682,290167581445112009000785547,168822178809387606603971444087015478925,25962752079892577412441265270199951,8544958627925907422601548548293940881734048971945648511501672662010490840125222297124097458411154,259947093583189105867265684,276876482852898333780481685,2357324384901914691888170342038,9612973513974780909763491410909780671424127598320796505751,304684728399169200084915866,19311171596153290128352630305920669,9367738265731277411833979673708073549715410738048250156703,30506001937269466199600823354562208,28883300220580402643788181124978337,307098445373417249995462307,305895130084535885419648677,1897361958441785164376355085923835237674305419620767450493746917795281659243763366,15543226270403202464145267193936429059577694305845771436280239027261879057486386796199,37783489989615648609961,4143813095423579818,25962752060549764298607203038566059,168167626213903181131345639724951934638,3773395991840137655824617051823,3763488853161210035830299432625,25962742176372263129399068762052275,15543189197934966810630630883081471864934070995975615241540853624272283615257611441844,304676020545159103629891254,74445774203715787254945616538280203959,5709671416650001251754816520731342320740636345,696982703330798934589699265315005591983806,257528946742000473762338496,127330109584900097944630400378085719672390005646463544841960961258870518422230203783681729,3723877189608053051911195858627,309520579431856254428026565,36602664199287515420359,2357317124706043034587751716552,85080895838114635599865756829499791050,80427462424200768616662332784906344140,577178715886279451109385750502753301632718,3763491271455481086042254513874,3109856504005751019983640270556,2386996251510862224852137547501,20771713137714582828477245588117286,28558900518836120726619945607927602,305895129976429699126925107,20528274693984430872211060702746420,231611567192600728073285517982448650728413531563355521031660568826937223386955,15543189163555104066571099859380123143822922459891402879973736888450626402733746263885,305885979526585640750290766,2416735833167915194939288622927,305895130138592277502957392,2535609513438380717724418381649,24015403015424706445376282373134162,15543226267687779260172201352704680139838487996348544049487078749281930219585472010068,302264220284781517201020757,127329805909486866284474063930114766088419235057595999115575045231585795358542199964800854,127330109584901002018093499354282336086648582441175548559692775111852970827991127832893272,127330170330367304394308834863337354388764436673208065834664720557092032968367257393534810,25962742176372263129407868882032476,34979170576848733149021,2941424122671004531685369845598,35049241881443712377145271124760415,275661652363574724636481376,275657520292902210743572321,84415795567531677508404396564602951523,1897361963080203592970052985801317106271184268763531146724315220611856150685521765,70000534776889855405626691845977724891806177245474050115886166981844527487021767553712647614002861929,36159653829664943249259,295005647204103770776639340,295010370201167567222085485,127329805820525067727929601546712518092453153445157581165080401410913764505897097258571631,74445774203715786664649797383481399153,960849642111876933478133627627552865785847847724455822,2505882018383210803498817296271,257528356446190115056555920,33797732162838648166293,85080896432399606901774991719746803609,357850307612056555664676763,85080734133502650030519299188020516764,3723878398533872664338930374558,37783490022612004640673,22717170344465970757331703403485091,2268154009510857614275298367397,15543226267688552417517785385080747982370465592198408597350155711774172156635460376487,25962752021863400147132925269546920,24015373314535170207209913720805291,127330170293280359717762389361218539752941623869661768474298996546662888505225239591884776,3723878398533818623342425708521,127330170330367301522683546218778486177755691597009625349441504849273520846950912928749553,3138925056326713173724117194342612265798562028425484376053,10142403270453787094221273487939574,696981374021653723560518189300762537138168,315253630803328032770077297335728551733495896197981485685399735504396128089576676124569327977863631455303055398901759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 827788839593532889788754018947914163785361301672781314441536981438731675433174865694839540003228343919649902010021345633399648537694591457427673353340943481961930551030834519263845980517042490944113710167047208395677929825946045613219672675659600951597009039388276841117109727462776048089606825753024561172787938036319572812000724072990321805052412829234591457586121820156879126645118004485433426310545301252618994080159582652310383760978077806133798225084504498864741793360220525368949378206472135397242327598692121492452628687242024625555887568640185517926938296112278094831977190599308003926408160889159470233448677829117862651243081610220843840819091417690551598151109147624526557677680328359604945420625215834185191672576541175811960854018218125104169140557275511058004917225539476863161475307436270446733895274659166870502830316873727466023196207147000103202658585996340437477604417630032223292612197447674886140624989916739231493929875862979402461274997739964242690511143716071492696947407471955947082883307903423145048807557763086570613671722323859977458673823995884415887361469972921583546828063192817485060469808075750820357992894283250400637655060337850344833377106633671177606588807278447892280503284166901142390646792748605521778587722347266475480834758035315940679492750720325420770283392183115576119425646937654477137644875948047480297184049214258750104059880358385688190059803459152131916280483133850102174703707538509125483652075316543877610416796719411512385314824686991932388865337654109018484972718305523741513791186988632800591658842221002175408911869384999860920598048554422246081988292540102273987399777020367262434821325121256156405146005262418642980414811478791200321603510486594279193472013207314222270057019773041659365392240297804520088057263157956467414288877408367886157445701455820140826501522134251715391239508122394000366541918824346991865345161753427751480837486923410691297031441903572541828449814214056338778537628776573048538640612451989328122578682274752510344557565928845935120106326570769555402060111410571439449531620723687552227317834648117258160680753549001125079185174745303938781015272394687193401322412060384039581711125799880779573172848198184677138985058784585000956760999552388769790558052022645652954906038980543004684879254273882030346562242776271920700745284458626419066329076345033824103600149225839183668789638683528310389756526308488088319241734897413415704597945508540690392457917527986763986092449234628729680456565888599573583842283954626668317901918358799836819304993271762843600282358323941332246315386196431479060814704847491351683175350184669842416160485448039049152758951638829380685256322872502017694455170187274473217165023034340103759004977625954535947430860572659007122650884866313147671394967609788966138477343745767199207387583027118991046392834678755378450838940295846576730167066087044224123481413118572570872511510249629670446474923087567227855285599239887956717427970391276206421623274692720541642327271267710529969663741792242777165095764552249368088341939985108652450624463273999626137339134677978493365928538471674727048920490248036938257439443294189417042242623322468859587045686973390921040008333323296170173591749675029001073957258628434769687698366618768451144179675825951236729368299431563959436029742360532932572746108037646716127978691380450115453946227280167834071552512461867778030729544859301985832939395700808633758817064310777023342316478629006896592961871973209606)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15543189207887395430217417352833669699960276774251349408836064946724027011455702243366,1897367392380242939558064779061355288892564582392307426490830539964993451173320747,3723878398533602450560311924780,3644650234838800546445638768687,1897366488086328376431435586971546227990887832186948345344274661954214177266440240,475123491568997776618756148,196735561181581219042491285537764317238,3723878398533818590357076351032,3644784427818549221708359276603,33797822254624552359997,276871759909884328860096574,295005647150023189973276736,92085665628290556135670467948281781058768410220622,10142403264407387631154403240319058,25111398735055583297370950691739845554785293280562130534471774,299847400960540079474612320,754365772826956235863412671509984633949993126528325769,36602663981589582616715,213351479155282402505389974711704524944,299840317068524611945896081,304676020346983128644851859,307093871986212386994329749,22717170333583424771511195684870295,2386996253282290156061313079450,3882326258719940343936451811484,35422018535405181606046,2297888753102746234897924626592,299846662153929443692812449,36602375751210209679522,272040779520379029367167140,270824768637645866464057509,37488323869908681136294,37488324131594596030633,307089591747032948176328874,307104349916928658944432299,3927605124642085036,15543189207887174628241048549117110759577475876857030838694688077241681769875316381869,35421856282648058960046,15543189163555104066571101064755313799401694478394866701705013465343347319447762213041,15543241089075974767048953485146722566219360395641293288003250448522097401447454841011,37340443892473248225460,15543226267688110597911804120395792979327219514490928625416588725641437481657508534453,31436639006588096059576,15543189163555104066571099859380123143822521024699093231819235125929291953063332911289,127329806028068823822365135780899098928851820399880505709501130508151105697347048041322682,459410703171512495842433211,276876482798848542256011452,2535609513881102575493447620797,2525689057093207387048927238336,454574999820965605759785153,10385831803403870950976639739402434,1238086335987392001253194373315,10142403264408715382376749642062020,3525793483957514632296224037061,3723877189607999037300553324742,127329805939126023509969707775378197891094278058988634960001929398547953643031702904215751,4090256657200985375872209492170,84415876746687694719104620514742606027,8600633083084024112648552952436940,19797969280835568923860868998011085,1043085770678375557356454331005553178501453460588943263638964510063110565163237146098991601870,10304702164991478743359784409110735,20608176124192823071773857920719056,9087618921352024811390322480584913,10304702164991035931339861804751058,84415876746671973370733302711711668435,85080409535713575534448336886492698836,249923746626636680276808656936198346965,80427868191265308566993721445680715991,85080734143412215417198796830121138392,70456386216586847059251190246918002905,696981374102783355927101626057038639700186,573444380892257248563711723844232697366601133705962015213741462649947192155962773283359280572183224490203,1137445807864647083870656279453923267145172274601892060,305890702577699229794441437,2773168248785530329362929555678,5709671416650406791040807536877809832194742496,2228535088418015971499210840290,2535607095586705494857716996323,308312981777799533271423204,85075865770822369042751486915555170533,85080896392752877563080789304779512041,5709682305018045371774806403559969778489825516,3179184782133857213492353767661,696982703574187846202461666431055875578095,217632031421548735164455152,1743228743095197694121862142194,37488107697126567352566,37191734672094975072504,2080014525801965732132583763304575209904377,127329805939121497068200779657582127595276986313218423577769546813559086617526840916416765,37488252056408372058366,461847149182795861154797824,3109912127876279968501304203522,15543189197030561928920440243626702382270228224120417733509605353806287306062876875011,35420847241015636302084,307092543171918399801235717,37340497948865331534086,3783299521305050677263940294919,249914336579042632531460572692985714952,272040926085408733606451465,10304702164991035156725125017770250,11240773498951409667681815389749796828303071503,1043088257719501597838731776123133509661200932738394556394441659489543515628522084404950735123,127330109584900097392423312515030946003564566984667304246557060349240786335122235512035607,1897366488086328376431435586971546227767842261264576037524232865792280338354903321,430393531643407235837729053,305894244640800547561445663,19797890041790804217986280237177122,265991427046897935565855012,127329805953955552121679753842917357413106629853830704196543035089269189480507466088159526,295010370147117765495494951,2525695110135119790055116445992,127329805783471599171988419012375178092303415994064864962636181676366486212218896750975274,309522645611314299606604075,3783299521305050719057461844269,37340209683300512241967,1897366487754855860132395945156617993907428346472749067898629200368543717953345850,8544987155382062427444664531979702745581808745784310069788558983098321100835660127201733873998139,285340734711847580704872764,36602663981590121453886,1043085770617563374905819845427813035961108761550824789463750915136852625251194750529327569217,308308849382854663074552130,3763488852275622205095306238275,309522645611292308568742212,3763492480381246611295070230853,2436525943521749829174854392134,276871169560024181851691335,305892916078840100493891914,309522350283243135798516043,305885979580635433348995404,160191284663678515975019082391260436813,25962752096817538851017276697385294,270826097595949486737201488,2387033729982698209564119112017,1897366487754882841470622340972091208937114739348979269818617994177563045095512403,15543226267687779206224334440928940047787600300634885370874604938546115566898728900949,33650104048291151485270,15543189163555104066571099859453700890543570945877398978040841591853076141911231666519,275666374730057602871630168,16771401888260292465008200579203912894803908958,31288920806856328878431,37488252021223999969636,2387033729982662174168150743398,22433835080338885351784,35421784130494945859946,3179155757435102593695609919852,22433835009961551173998,270825948076193338073520495,163512407106055497606972960848680130928,290175847388020042164214130,696967412583903371714232239643079863736695,2179039251643496560531780016504,308312981777786339131890041,8544958633397131126827133926486788259607017120063243640547366510250099533987586448991653353986434,291385954105731089848113541,2832519253416520878227651762567,2535609513438380717723344640392,2535592584787088904016773519753,85080734143406172115689785660422920588,85080896432393562271902303833058974095,15543226267685459828506256859568779884596747032004394454707101626096830300340330928528,2505817944576991548189960870289,20528056748832210384516832245717435,309522350085040771729627581,15543226267687116247629486594877764226003693518105003457900490804314419211245114595804,74445774203719413442108641271005518301,276871759909884336914471390,25962752021863695240961919449340383,2416716485631804297076852038112,2535607095586705494845100038625,2525699947904541684425098729954,272041074794409176534129123,3842681952546502449131768650212,15543226270403202464145267193936429059577471260274849063219744187582494289178751506917,50825497154776800425736946119472141043008522207540919348337142,20609384381480443824732747963144699,20771713137710892578768818316614142,25962752021863252519119543851784703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18275164776180771977862814459019935349530897722616771784066175794628513463862364360389416952808611062593001214178710715186561218313664043002101390831598667026282908701997697303251615955467510703934454277128508182845419527579034692696970263361143075117185681865940492719079707232668879004995026621498808464979451087981608680343206883257617080570944788526180034555628221075933272161671944058810396132008874426685013905308932020945914478559137897320134336468549920500997947480302853267381608800863852748259979083992507412078092437227378423863736078613637590649553440843436361676399521471853454653862667556280427705703586121808737758993623961886336073630433089678627559392523393206258739879419340466043018571587404601628264834846821880951720088053292608083708353234287183414356922010589503354300328097694924492875645953344345243924286593417901501060323081081229530553918661661551411221769247959369162589165001948863380300166649260630446186494631845299985004397894886688747021246938282833001858662133068697558005322127082940282708744226800779093414865650240014791192368074603870081117010123123594819140917187357705128977927525610010220505125642681996466529353358738205021377333424929821129018546199351095913646393904629148469456649917583127084343429490370586862740519992947926283293251692211498190897255017284926892275164109900433242750112087765999218929480160950049671233008180505963214978135366420755440693619601134532061993459150218316767931690987097539542912591846523760824319734078940134884954607072526425227588233392862112326225355270317900651131039159743716797402193700851475267813824226162062567144868048704082722952602238959195406217607725645608813092732327525179573354974677768976514398108233028699722319978900134364895779670593827048793049962656450326209343167551357379438328648002125321043764192767599121064476139969735003104196718885685443972838088562726441630512106522945354916110424179064590265451487350802993425186759452452832605592537304890128966969754546777268175956330795280460458090718085826903685725942646006908132309061548150167542694307301652121307484017674841154633637932318822566723713419585385944878438753088891294669072806553018646454815746501818523710066808469256206543203367699861374483723904217023308692809678133075538986134713806781991123791576079045585348748685411547560083631258855053887219258101000367365381354838920749946282907455839224516061782846135246969256043600889278810672730776558018075650542498697245274144865585902099898417057190435230566549773853679290758751158792103747012610592063970951580362065096031099001556412175885503700825689720267531858838121480448546990648143786717069156979019610375090731454982279683652852071313435161844424233988871076170554510542264862585320696327257156609555330702643030296902537099198568536091309390989430614485545394145877245561028595979554065193440509339170493842745853166937749282380167159408218452854502741688730055784399126857004841559545203603067080313681788768353022775022751986988976796300484156103904919080627428479361571572609829403621424898518536614044007842506737071473547532370178040793332391059394783803418503721049027997418666852487999592378197067431441300452996801943058923091724213202647434901049852595637102238921846749136393477867472441295505502136393189327976136535874768472542215733625215256176461949720321151035942384172536412535848478417195300396985645918895089777974685846541068517387810485107523989782512514325270537273369444400847553031787299980659492208229572062989187579942341574500129476885381775599839855769596615727711843795097638604)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309522645521213707139390064,3723878398533368230394339826297,305895130102515090966092413,4278471909355921905637561997951,309522350535444721643166336,691534194205847541662525761989232958839457,3451281297096620918412290781458497551117739031398530437647631816956586,459410260377623521054333612,309522350427345129734838958,139590177919436654624849254991234444822585609558704,127330109584904621404305697874581487471578854309755221160455524817288682938294475764505276,2525699946428766116524559080128,2337458098053444077306006510274,2387020430027470696815352224451,291384329783294536016403141,2228558062141019636326159915718,15543218856994068071935694244161639583812162341498603076014800336857580061919982623432,2179039251643928925887216884425,127329805627843412513350459922475653262303805739354844911484518099723355782626552667151054,291385953727318742602652368,307093872184388361979370194,17850679645947489401656219202362115,295011698492852656839760644,29856974723800339592247008747100934,3723878398533872686337485445896,3644650234838854613822638234378,309522645737417289002294027,3109815400085126236027799542540,70000300925135898080496300331932333830676798943485363400663939149773953686200257309725247344608484111,1611772690796739544946032941668494523767570,4169507788863406813614908381971,2535592586705838537842411215636,2198841455831238706829390715673,15543226267688000237327338217243371183612933147727632301153701134916172994373447818019,8544958618972085760285696778840226533878348852008498823945009915581318711031947090469343002237734,1897366487754855860132395945156617993907412005607165723581679642964082944214276904,1897366487754882772358627415410470073396216446756091988087554108173072503250328399,3723878398533530359980925164368,3109849250008075445639591140177,2080014525801965701904715870424972638722900,3525783811222792113366019251029,30505942506474107692912768907483992,3783299521305104727055732284250,15543226267687779260172201352704680139838264950777621676971284780885824399563507604316,2436495720228649482054496197470,284124281611710407660215136,1897366487754882843116126898293297251092094810942071244832184687798580725026888547,8544958609025378183654333536612833719564940841841133424059252972379731847608110576902441640532836,23860299694605676937394017898139644808062967379614409379261457272214683417542121364325,24770925737836487439387515666963169295551595808665937299008301194082806606626127059814,24042424903251839037792717451904349705560693244021384978538871540430717499674173872999,24345966917662109205123883374845524534723569312623281778734467229452421294237487700840,23617466083077460803529085159786704944732666747978729458265037575800332187285534514025,23860299694605676937394017898139644808062967602860246898421514127017695222936185576298,24831634140718541472853748851551404261384170799140479139887363477084135560144725613419,573442465178713277075425692319189678740935607759192772197714167235826585321367786854803479782662196108141,8544958609025378183654333536612833719565038933528370432366906200759040749293398854414552830974830,1043085767703293235309366886793558803657859633296727007722286645280045076147920417371563465583,23860299694605676937394017898139644808062967602860247141741104728637759014908850051952,8544958609025378183654333536612833719565038969450619622408863029955595437688290593265233657273201,70000300925135898080496300331932333830680615887270010951754874650733338529987165745633784983640546162,38483072407503005006249060527954344740829138947362150672775792753537283270878402405299488679030231574574966971251,2387033736918908172859996248948,127330109584900093306158086447452764851545361494139556792155502647652355510414088910904182,302264220284781502168406903,37340209683285479627641,295009779797226828402891643,2337458098053444064111866977148,70000300925135898080496300331932333830681017670785013680934699195490605287018619764094015933956430718,1043088257719538657641323854828365801970707908085055251898577365708189896316952071155821288356,20528056748832210384516818016148389,315254081723503925346057060261658360134058240763274197446258689704545439459625250992815649776971991811732808297061370,4697651888780354341060773435916658844359359718528446555227941983797159752231959521479908495764425770288520191]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 211270526165515536809227826649496560943849445264983826234740425836475324164583209431927128681957945793616423182249835896166700516675661374336821291391513442311264003921881846973662799110622659725179298132914346628849747539481516694847119631376068359556874999434651067799193909105770211167112311597173925253448317306394650262556309669692634951701840391936087396592984196672821668121907764545449258649579425403709900163063899868994398462596168206094748860629364015874702021847258750800292660135741199557826597883465289433959567675877122105967702929636627927684975282324523062708997304363041733216096152096161323854053274043021861605423168871175633938475036327624523469568040201969440687454975331340769699399681056434362031351188780343851894554064987971635150365793283373634294583341296438765729563318088489145036462448848115348908913440465763594169674100163109749387160836648764962346306630546436059894511823020329914106023168225908552243585745713232563091355510109242957369842615845686757688214154603888846839474649590445756148822055395087992861094253123357228927899425730804748486825395864614505230859419337983084697671693113837989642828968459023255567522450229678371900416795015023379709836956076338817395036363857691822097257771262366485820391478580180693909103219272000161208963634791819526043560928085293725329728921471438144102768552838954443260396058957232991837866987765765928515030341293995753073292302540062122152778183389945110547271971033843646861890726200266178709681136344641319014054613748333222726982569150140200435425082932998912599702266201265092365915965509974167060343884127828138525715854127013973985123891691374551608056508397238569907102133967918506558398335342077278422158113182754463617655190242134070472784265314439206965365564704630965274849628913069987463471406547665665715331457729079280838109033198376666220820551629479211904112382059371950329201882488078780505263933403018380862441537623429732263851083133691929315590924047954613172206922480174607338631177366054427669996611009329176861195738234110108400932252751171694602444488963338179838415984306417714107942894844925879393641220577316156804258590377199154837026392677538629423001132910171234209157908286064571824972830244031065646423204830546881086124707515175056051205062878133697871462238055680916871631721009700897365602262674658945307354935021245443095029723011285948956113876930638090875167935472930543034107946384631489359303408464173045258243833324565745191955332687204925151241741969861044359370030485501652018699011726279430561469095185333883776819089629368124803037383156382496829911527147460380302488871754436809367858018069150388593273096442492042859367969408151560389293301463727372192993174126341902624044572671973349610372101411269874057641056053748597653014181239982470115085025968376307444064054287880479270856016688013505436440929232557146744104225351832943306214161448955700174984330271589653402574519345010848500811481137404438355463612116581619592973981668949190732052278771695045220244649936778870424569259065591602816012020974557545065210439603622649542634847727453117569879490586189025841495410324600122065120961309954284912504395245743897199860)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [56377825827973983312911,249913038346299138246847887142071049265,70000301104397053412315760153807204327885458787532011769027745738905438972990359813214555416734702647,299840317266700586930936892,24015492194255641885658020816919613,1897366487754855860132395945156617993907412005607571589651199590599490271485860929,9817805463238320359483404221979715,231612120087265963422684010670223174613029732962890183333339681525617384201385,308312981921908126154988714,2139382853850607218198875577518,25475914804108372118465889325882545,56520026352544266815098262968410085028616670641868493279144254125874175702380386298728807442831784422820660059315,70000300925135898080496300331932333830680616181542086449871597019330385037042809339695816203607153845,227305210955793597484276919,37635645818847963880639,1881890116753464543982989548737,3179136414621700494063994936515,37193103907133142899909,33059303885337755950280,3763492480381408787072150281420,162181069650534072436592214287120604367,70000301137011514048700569406790560937217607513715700433022027006063586087792358946863734567243586774,5709671416650406949516481134643069220587445463,127329805909483248112982728746361333751200002936823236879152372924123237380361480804736233,696967412583883564673603673563082477542634,909319564822233763094545066502397210270962,2416744297419774144190507031795,227305063381841007807864052,85080734143402544896157597950016789749,1043085770374789071545365398341534234380303955801116903155078623439577192624179540748806364409,10304702164991035156720726702824698,11062416538025867517096202653184007224491252989,31436548934595548847360,252571494337902819915676777259990654227,15543189163555104066571099859380132125115948470603355661587797223937281491720651906324,24015472387221949565587707439226133,31436548886215157980445,2337507670653596726175056698654,252573441568105699873661650736127024416,1043085770678360728730480318618728591493641009068403408873049827619566982787389361073308015905,139218781199998666204364634943507388860629687999784,56520026352544266815098262968410085028616670641875076301783367417310916063010829762167965335859046075039914073387,386670668874528330275494330043187164807085770399065273265702923524374515379370708906748312474055973157949647280610604,1043085770010486745923040594274162705289800898799404396520185366263602423275029651708821085489,20122586822542685313593388487679284,72450228210301701258760147431847206198,1043085770374492606704171898272741307136895149024543969098279346078091358045417616031410527551,9817716331555491848132410383048001,1043085770678360728731695039455737064295549423799359350406073200832205551982246913496734211397,2535592584787088897419703754054,2337507665930563710560560651592,2773165838165591290529465539914,37635303532075701673293,309522645521220304209157454,231612120087214952781407053282916370568370455097235718521505040549853577321808,231612120087274190945470616700433949458942519715415097012667849424934127246673,231612120087254444890782762227928089828751831509355304182280246466573943938386,231612120087264317918126689464181019643847175612385200597474047945754035592531,37340155633507915406676,305885979562621032960138581,305885979580635435764915542,1897361963080257526027423745650554777318066197561309984695160087851806039502462295,309522645737428272843038040,33208012896797813874009,34831578539479455079770,1238086334215693915647080963419,272037974534283957713116508,308310325320560923475385693,499298908349729660140625246,259946208121448173377920351,2535609513881066546688106077536,461828407164722774384024929,291385805793076000358276450,285340291827831633759870307,425564321925098646422986084,127329805991012641278729211560970288627800812066777743536161859921467669105463059675061605,1257898213499882300444222692710,24015571433298488598595866087038311,10304662518261697237137446837460328,15543189201552917122583102985544693309970290630927381274779631715885434766361533324649,3723869934872273547237672099178,3723877190198438989235613900139,10304672454427731124352693495111020,10385792179652536075982462998846829,10142413177599551355144972179086702,10142403264405468647333385704086896,10304702158946406058651975116922225,10142413171556249846133802480868722,1043085767703293235309366886793558803657829692607560194313495006293942455492792240516043677043,84416120105873029470470410794578517364,253908023169185266345754480522927447413,83086648671663730686843616574586756470,83086648671663730686843616574586232183,1043085767703293235309366886793558803657898547969136637025454526060254923996022452548842757498,680645826567266807663659079829286663757179,17039816640556232254009918674562183241630752124,70000300925135898080496300331932333830679812123957849583919499736910674492759419697954068935267786111,31568408551409237750275362626299749479288009450742407696564104530383372482855169144947162519438037635621745278678125698129280,37635591797640520965505,11240925980012690981032057377771223501278846339,85079029856433517054833878403169951108,8544958609025378183654333536612833719565553956806251483157399276942429438616657232261935652642181,8544958609025378183654333536612833719565578476734904846833519368901544253739993638742499342359942,31879811224315297176967,1043085767703293235309366900285053883648190298620870167921050777944250570095341084032298360208,3525783811222792113367361428881,3179155757435102593695609003410,4468072241212071316,29856974733472189105285962174602646,286550102550648480237821335,2476177510334555939558418128280,309519988901836724861181337,308312391463996776758844826,35420342837857370807708,37488252056408374025630,20447046011898444968406301624442275,15543189207887174628241048549117110759577475876857031244521143515932185008405815991717,19797979183146072394007623774641574,15543189206979456759999755256043890105304469179284675863966940926047151208829914422695,20690415101969077589014306567626153,309522350427358332196887979,3109852884902137712962876284332,3654553748068741149434301128109,127330048876498119964060033121097747851682749910563318577394566590739143443639420870172078,25962128096456822802554303682223535,291384920349360462299766192,15543226267683140787810550284069473350779620067344077999930583664694927905570067291573,80427868191265308566957683848541904312,20446778557612594255219891671801274,249913362983719222503246424401524432317,3723878398533872721526152502719,303474179122051077823405504,295011107998866309462498753,276871759909884330202275267,167502200929530090801243688399400017349,70455412472758985807693058785398693318,24502408619624691962260516243971529,8544958609025378183654333536612833719564646578751313284307167425622529219356825457156090098752971,2525695110135119783458046680524,70000300925135898080496300331932333830673584773130758425044315550699759364971114145220874863221349837,3783299521305122776650426031569,24339961177118580614634365438303698,33507798548936882687172607150038489,127330109584901002570381529588118776022626008301615159177711723168023616618716127275490778,15543189163555104066571099859380123143822521035588793424364338470425692448156058918364,20121408169417104126361673997262302,2297888753102746234881818402271,252573441607618231214372233678394138080,696981372398872730349841765408486441131490,25475964284228668315058909844970979,37192959791947214527973,2535607095586705468465411956198,453161554330944013946215210212179513103157831080462485616066660933800209982256749490586403168972661307220986691788264,493710830157302621888780393824128642845766540707684021523776151024,2416744297419774144186211933681,463012055880042633749284970237215416554427765898240625065615612866688755750637979203356947407167453773231063994408435,56520026352544266815098262968410085028616670641875076301783370411562350943205127346762519808661178805534148730357,19798008898543603658979932391251447,3723878398533872699523302989304,309522350373271147880816122,24339961226686310160317237124537851,168167626293144642125350187736642231805,127329805939126023399433926439658791173055071728038989350990189035065424212599798833847806,127329805909473296788480784603145943205478767586613958277334748345571074250391470623137279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 645234190597046687869909746957247282563098587733255983649414524232575169776881603981747431159600010813054987906703261758025305867186963539735043178780563353985856134079148159645857400253912747617995341016489958231158367735470408816706436004386228617498257382710602706418684987777378964718901017640095117669750860681293409997266177993825503826976313311512387986482863394947556588008559636906344554986950190437392622000923908387323229226954657874710966906137083936841588863643577013401730448427450056727269823813758767721611441190353932130666992089522222029326354878192471576805375111094955382394059918038533796425595551471031643539477436345414080672712089395640049267427929674164461406348752099005420787215359453637966074231820824668783345022496424384178176974800892199742030061107867509199271911276446365859144415235529942055880105304454651072355615349104522475819973226734828251750505348001054115027287473929070031374234018902444723468377168889207317737042750814928776424641620928996171657931704541422447665018536116500051005754371650127461243967168775641647801088452597739163611459480964901120025361539904537888404556067701477196512597476312013931517519683168158795588569836518383457159757572066830769866019614975970338170016208000668866971809221969578740901346618937406512374148171174276261595140548417548488877835520909668920169063826713205076710221817136314788843483578538138403275316529314180970980651866309961989906290028626071082296925984870119370070303984088648538164499660320097905591610587119356249797094875591833355921561770319325286371584531259770453415163928708130543009818945735874661275674679347406527354195965705206029719566011132310803829143345368330243114151975436847537648655112622370556427510343647128934312052259944722406840038913350595033631873914622443974916137180420520531729467368806144072200057383156555221872340400909375439209346285462011827029288213860955002874743996842024225303366655370190415516093766500099424592308718434446630721802777245620856319994892675422291146635215174811738644155787973510813652968791098822552495597525277015246100190315622213907520282146098310630924296543597433358582006760948964358159562547800424784482496610345236950939965684362792076425154830814625566819893217593937159703808607011669711477823051751120550432372053944030260915935170953838186780607705357158546674684449269876005599933781219082088276854807565530640782381360946917079962792087105265282515022295585929419448476043378171285771782755059808787492114157202588157792634554580519100131733506759571658503362044203985308564034626196306372129914204709368180515759609438708661029995049243881840026174025069155830506396671607006525191221034391837155244576906633456659748775846285658684016438094443305061697026146251261196033566708148085520820048460756578580080412349898699388686846421622590892349581023274512912212856745656543751380406279303879786307532593352997538925704532941010289244953655660782954760943904729516827586897613935317310232390568995187131861039773523428180592020052410956289241342718609659377093732249588520809189016643570648615697855163301973288251828529714998454023738576693291952577882300183287227127564867696906952406272652884042051885762395828400262761858659750426702931157912113346134735242848586803000225413364689254866384498003031671909355362449506058728687522668803589205917948069305261214719502405062118023760816926332282480404334570376133333584784091924113911529127373620273780189300669814035363253873761924089389343578045666767855133278118954370376152183920229292240223211121286156739561831994248590690804683812101804529296874914192980493484692)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [276877220794718876200476164,297423793991242609478180357,2638525417590910309150088527893807184991656833244331463785327586307069109575785997,1043088257719323724903308511396563381456699676080755790536610497720468772707318710310982884883,2525689059306906772081513799294,2436495720228595432262971629313,1897368297005683980015083557269965144344049057197518612168943736211979616165797758,207956492793932798521286527,70000434652499533659419681301666519916783902733328952403210126000631287671817124587976034218180321153,1043089252365937363942687055754440382416246379529055273272743603921316672819558432186896981894,30506011840789042324550737940225927,2456354751309061566943063711626,127330231001695001905859020520500981541632462153205748836135780008868796347391865259007938,56520026352544266815098262968410085028616670641875076301783367419868722377858970632404007976470302887812475854787,425574947808184233476792260,114733454310287781233566183637665365503833002549191,10973186335972025013240638727025680236130836451,6899547193308431155869931891356531958502355374391125515476188791484582538298102678659840179850083586674761723,380571670979472763354983503406921415958826494299451239320524798870459235866297516714316795113873346464906069881001766878166389440097610490528646890157297516193583570943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 706322612411269782094280602095841621576958405271128407192120078913041875657930925022449935594553283705177681061692676045015737365489284251689382199298825615703347161245405715648599776046536126568707948263606766404400394214461608287020114113583893416612174355717871187788417234637109147582739981818046409514469775935605116019452240181256373993742703197396987843120968452606989632681852650736756938216857131553875525305175861227120969621692605644727963767789692396309024262123786121562690895319269336860670932207103763565825883586354675066535578157431688384490513483294620066884430393182152798781393511835703911495137452680751793759788798803839416823729339421130386694978369581971027285056429290849326327884491423237904033661465068942737029213575988425735230596189824526232777189864303720327054933669307612887494514509770620799190048190555565667102197509532056497879475932004814961662150393266006283033973778526523723593940206306778623713749083366631632465465277045881291813879323340276501024724026330143890678423692157209657786646503133788786123906391314969895963089577299491551784814923403523375868968542157196253489583638388260980500068434909499853408083281862097398939318562596833343255724355964339105869438170163572002345736397397637027901579050318050818582033138003344443247515678754764204866602391204295158987750683669748782857884471855013682690819884835274787803560167598754024736113677797501128759244622986637271321823630978858226986661461652685012562650977358489994029070598056847526368077675793950089518404017098739474377023423407839423921871260524818636007153788868094634005520425501481748547225016006080576739742791593932001434625658426511338937864951214721691679133088679052756138316889617055458272897469693415782187722736173618646201373403707290051270114235020653039670504166191667196297567769649389052901461207753038400366713955148421238550520525704500993269126549066553000065189460934663365204397951059052475281775780880914769323027787453070574758494033290260091295268331558567831135522523766374368204582829840088777458970597021681739428821388888417254132121249082459644733406060567893615879083249041614197669476174893671726845025364015671383264603018338115953142564920571520265822196413381630363319643848705515604970937384326256824110078713091998732699579903437736324569497581512838619241133079679193637688902078349356591942590156574677797376187881405677694987597200080065502522294416927511060983397771472358028633549805908648867807535576988829312188546085025016976573787704863955716782629847801731004668444182516160776100983143035310474746063022167299045786319883601436796027582886915563875634292455614410238056744263291218078387449930312451937271002557437700432337858939757154492287458329805291211622153855012721330395532819400533077497244514222466439986146968961876212985873859624713349184133918557814157106581595429463775647913497)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [308309292104712417071177824,37783526051396674101398,1043085770617593024917670175706103684081916663937416073587008474523011448798532021631046361308,309522645683385077314592991,15543241089075974632188335677254568000132552636733527966600275922469191264333602988267,15543241089075974632188335677254568000132552636738181075881907274091171546934635634939,15543241089070563164283564501155554461004457541157739193138215688168304319696791904530,31731822944967077962036,1897368297005683980015083557269965144165583195942106369627171075732503367722705226,2535609513880724191750686417233,2357267557714295065875093496148,15543241089073103060862368374696076868499415456176090722631281241370735704060667601358,309522645467177119419146703,379619974628471217819820496,70000534797266183715660191923780406216163503254229593261434484405683255355627744999898737602861179352,38483200980066882985702824703550709165820786915792365400141621901676656729506328551957573506080850497618005959167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11492628740783906115026802625309779337381593057974899340139906671785001173710979299936032442961922303673893012173359560927734513417654805759436880218689231042476616100800615982130906723861053365924418696992169633542638592644402672537518337218793020850604052824183520168051947674005893458373460498982866069458494172190217269159757353635745066033432275718763651556078276691512234112563611699581254111295908446543730816278201515347152006413424093571510838193494974980052846126257078855165865061228226876835532071916494525072587358014734871704772424052689025545992810950081638250344758248276611268340650415675245936898564846383557251227432985095647668479238544795439959431314669339845467187646617717415851335741343452352728032314049500130359972069583208116981061512058735693736134255066300613105500765433632097710800579767899785379140623216554205195903534268475749965141208120336493877528314342876768093320858830693083724921751986821911712598721091010191920757912605419549331924047130336591801012805700481033269676674365423674359537630902760084388319502717465717047738786191765025943302995063676196531555843674824320163622263276031543702371208542990887766674200294073504646959939395089064210524637358623923391439387877803958130547097509108012704868911570498116256148876963073353310300301514632749457052026225132985325791487369258331953477072272324066765560879408406908787097114069381581813001653467938337563030041876429951167709353856358918194113542739492775671039332321948736491935715653691083393521578562637059865289023932708606425770768231022407818386682934755454020097004254885203063026890917197167293347034582616203218407664616202684027716278216022660801434202189041283262738180606122365628119940714052294640817280753773631783495297866909108165966164631478005293415808901317783274966506740770547623134220048213822561461289067529551937907744722849048547988012552628441048172685921412935541095406430376060450329074437393938281047771704137888914198225724503821179525525303712001503040795136580685731421381353806118472069542324725477313830221591464754008126109434753334959504733110486057035471435341196578677230012071300608408596475774915391950170311333754522335595728334999771090841106090961555008946413073894590552550163320709645661137880887754751009374136874630162946613817875043404235309364924359134765539825460437899941097966100115209314819925290638461910303525262061182753597805198715671031374481158954959266677363435035037914066142472735033844996865956124582100078621407092278136368940429605277680384976716918587128240850591596053534922648949412528017970524060188771893855169619859991235629501627031947767007681532086453844872286492194559187029763686983998919501555811645311335716558635159674119875782800495839498152082588325403560534873506346604401850132949839441200770405006177901395689454485551662260494838456469101131897773090741092908829)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231612340943076657716685004549556292012400292472807437975774587552945165804161,164842445754396595098203792327119774511,231612340943076657716685004549556292012400293365996038854645592076692384359218,159525858289834770615742976080982876980,1897368297006344559593302694977364258096300573206869636228954946677953128863605669,8544958634889404341014720585727303519950341720331135939779327480561836655158835904940939324400551,8544958609025378183654333536612833719565406753412823435537046313642931604754963603611210555270056,11240925972041542411127310253633458757111686061,152214456206952561939174475619861996471,25962752021863400093065538874385336,15543241089075974483908629007926049131656311317103373186688351594446826602613860967361,1897368297006344538201743449801685710081701199961313071453388693441414905331688431,2047347418577496177410013833326671870895089,3964521552159047291668873282650443822588803705060327738411344055775012403516476128368359750977750995886187648422236070901,19127234431704187122325872316876032164438937868548910410729869320192713190794508989546867608077625152665287247588163462107815513201779711]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9352052244375094049645467742887405761806627436043650860677985063666726256629841894093186851931246686159614029283104600071768458887248591642975786741665818292088494357919531674828852171521139483679128688395920114463180317582258759837526531440628610560905881856031224650042537482775940824703058930369870901247890671921646326568690605276658553481710863370804951329223484316098233796433692043002498294378625778539293604585733130353545558733301391458591267792115258104738516366134732852242486691668295646675040960047163397621507925371238719243946099421502829389139370678913484796521890768674582338804965852560305731219376335905403396955149571102500882217041867037383709003428843644701300766728455180057133768034994930577808158136837956476009006186019228747817364608995055875872588426862374126348677250431853335357870354095760962390751159655912393137128357012243605862501270114774927508177843996229531065792242172151857086245490107300865735198596114546728772011944371854130323782848734795941307229029474405357838848597469420049348271673569421465185560933713051253902977911875280873404551972295340684148800062549403773800711265870423877034469080654839910338519441891935740313807669461278302442257568473977446573935035737743293326449411503416997405338983133256691751347150944418427553230851950844760026859950226876763536732609934559364538154884920889281643968723260077665910065623270512154229374096952908413119680834761896031540830957235343563642447565290069603236397747931032833407756595774264146194053683401048740059098656397246750499819525879954763364988305042051408350608217940988922164931819825130607135719421211343344550901951301301336770745765876043671648687431664572087184059873147884187692262817175950035209925266295968209469312578706684260266042374319893610197094872520649711440755731303232809117975288267382204984029254234395201432753645194321762211892661837417273336274234414390223333235804172354624167335073708892595268469289629059082438501120037671524445213023512960894988153646373925991009330601165725773924445006059067196086796344377069749661572361811117954494621207016356850387754113269916390537150466661547904876531528566871952191078668239227332389462137727201237020668964395552372153526052509373284266747352315781584772538146130201658082807240258393728436611483477435149234002788123191010164362625426134790858549176509563876203764099160933217238977173970216264642433164993331674949902663796229252301042415595372650467820299660277254391453034927800318906386993543878411494749400526784306000307621763177825831852091689440894593513252356535504111941989008427299575289049442795465922542586337070586340856140545279736052575356194697799830838342389123842079501505409420577413131971395341750245232930846655016235915296474893745733038446181838222562793932353193158573320113176565946868519175841420822718343791247504)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [266054868217115424448867716636719706572681195650194014075481449010161394521832941843101550318942987313543501191267631479566574611,212686864563104973562392894458622157860,46773627934822069263156172106912542331429561607207,1897368297006344505290848785306597867057876306666522378501975320712150457043100874,64939404745810304398508561964710351129590465920645191051489856665946504884243511202838361085908606439645323142350,10385831803403870842890248682513674,127330231001710383966030962770771379877133346477597043809850761000120661724470147898385858,308310325320554328553399750,8544958626931200241379093209936217013479444635341430802781863798132724537476419563814108573705684,38483072501582128007613675572713034305458236360718815987924813900862826169256254589318615339176743864225707828703,8544987155382548183598760811295831552827055289194719690826253070893964752065296608873237019862498,315254382336947800342031010581664319844995943701273572646736223950028779560262972856226382558478979922286502990554623]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 259249781293417597124283214946281313455313233766648204148855741369282140056026433076548299956872150422614167269966895191772612392318326509130947517536934208615386264432089387339027049725784701256898789302649006908588777344462504052797402458088047799208557622664106446441641116606294107444647502512110158755018416143541821543671062711756842183629519816841977793313006840734105483984359567639811081729687966848622504529919127992384483240034023578026841767357604887057320088547241600053284548828223462694031704716914451892512436002198206636792713311501144396895404534891644261299706732094356582318052567147548373272950311673078646298316429007915471399980344776910508032241041954371094647207830506265683595868741362026270626920681122210204794381729484013277904474840166969449716512211100686181026565982111724115352337479309080157569148113351011832034457990553102253321074313108504836511012780494065957833900698946575191483750916748461406828450727332512513505507974757070275379118202194190806904551876305076931545624523127979356429963839455231753991855608271999282961512720674101555037795667493435837636162646266008945335331881227792337693235471734479693848531945736990133168358743198266146177478975798209675560886937341319162491473428219121376881503913922930270235887511784970553955750882925009080958340863228168168616562495684849866169854085938999373283861305879046376342439188132789405227681568620235540663242823838470087002720381949687131945221283812393332660517319463457168387528108005211972683166033141167842052105904478006778543068945166961043896203055018161954239016657041109655952317155492525859662714734434564867500256593565117982702758307094340155504823683068818194160331319923407899264861825712000651706456699540919071229861200482927062224851655997091988385396785817777624897906155281683611930049005600196094129135139206585252882912371997389408833339872183447042797271543981031010025744143207396009822660764292303542689483319448331431477332216711089138560080194016711146422179082102652568534694109039097558662780771991422153697542404782698291879818062508616942219256008076394341360894738302246448019304491534202680169268091693356359627915300977759915640501873746002316518134922256604098878009263755636974532094343821563195354542534094407175299436004543013017374182072705729632744060612150187002536161395446223766774494377968714829695204952718344991782008594520519987513253037830662752903539478061999903204791929666744656090228377988651277771486286678413279942332833933980396007237914305142554133578631187836948576685585012785253086856443258237368953838432969811094573032539741636409862128334372885441916866338525748727470913191852761754154139458651181694191326336329051152343541572102716704525001452020904594490066968934012198502015630029806401405969071167566405902204158908124778154096263853396480)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612340943157288243511814612621809943588416259849935724484873843863943358066,37783526051396674102900,11062476451646845516746770091006193700804274002,1125541151764393994075834690549720661539552528582911828,1897368297005967066037508676349472528846658031171260337748017058925315055808391102,80427462354848320237314103597110962111,20122012409901681102071836247336921,315254382336882835166514422976212067929119415584062092245271146188974451261245219650919232081297024296687514751379452,1043089252669620198724229603625559596815741759814191594300864406726297041175896417636367443967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9309025049831787572048431260796542719185710473444909082055058564911748081434872673152039145480115005581812429760488070996754156062202798476099891337303324541729390547250944731526036415102867980665410369410906486747428476232861388459851592549990194264494178573413659675722270457992396142991242313663968771659665450243032724043308392156234538276739703716302586179358878536141235548656077353381747531403768965116391688590176482147501043540059159139643357226737195787701548290438999020323220771582374977863428503372047238319400914503093000185273506066502853062622262118862402969679410400286852702641062771290798616725251547165018723161050879201877090979804332692212871572349297689736869776674466201003661062604769115299611546530175913582327075216241257435618410380420422205345616794406546129185684242559522102760415253611857966579938733021997102799740208519056915842908087505453856276164326114794926917662700000925055328748320609244190432609221884341887238822368792301163520649606527053160498185803108690261399764135970030201262495048716107163158205968371722567280692227550304683412805125812763940145083219701885165806044300591986568970048579186813679220085688410152619293009083230361737415711517787508733038475239709295477138857914307155260721322277975678857419053889476829467535619050385816017403886083965112966236648543055064831755680081981301702329589954153991446069928225493382802219633041541418986223190273943396474960148769662470189254517965920542086009224059816348435589708755553763735094492760396695100958397700367915608601519137209755269480695756314890330195554667380819879235510409303553824554601884656379450548347399210262535909958789434627160209572627489930419715129267722560392219967871703185398066198885380214620216277678619293593252901604136653069889153095523319175771288428998356905542663855559490652357985812578392606939582798758047835308472275585696910386720305814808915072480230107523283307235432899558378157339682630294931063138043582696641272020978369297547856499422359551026411356635113037104432151522787675995793548961738127340911234095147537292781457355249215562665255936810835838080816324403420981688263126229421172279647525398559819866797619220909847087722663257096018170202008451480982026635762364037303797753216447747256267566615928737861313390278149445382951694237823996628230667404705471036039787434378492840125678703049255840686959103662439356522849494987284827246926898794856596300486626337298547697750904679272692799095714073211324019975295428574381573430990663360461762226847239403955480738304338230712740435128929152902173196263674723211256807520238754218472334261028031211474180144620959120284399105633286949805910024976154979981615540387107120661617343981380613230703677006251682132937811838451332012198658016741209040939699391828929635827186825380949319956640403002165866666302315824560)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [231612340943076657716685004549556292012400292473391752928314998663427853887692,1350391977078250800161005339436850345191719,44495488328747708948623419224077257135279776791428799163859774060235422966960365044415097674134317015284406888748,231612340943076657716685004549556292012401622918510377428945222666908685281658,231612340943130960170594675315947330436667498651770211950634736566050365614538,1043085770617563364049869740698340330962072108953390271389691951739135751991652254427219208689,38483127576909713061790802321674037852326090068631899592369929527166777957273422443964678058562710366622195886591]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11594495254821309823733519879604377943858054839576998399937857683445664288084625280415982277761008184098661869462525504623889043051670548620810617714731784688521086049588042269058193396189203167582949662711413068220212093693215637307637793934454927490716107625680369076734559225769543683102554116961082112887643230875459473818075788110642292658209794679537669539394146630440979523924640475897848778299008996297405817632105536684118497918992321413271801369781390932024355262358979769607127139459792332483811276078196434242105148456762095888067485419735531794392638849123648462203129426792810680532798639020918360771270273940603813911827229711850245219049714654333299335988210715915850007702144038048061192096559486432038113256029870934930990373908364877156954216659136397684706666214390429495545528768573829145291036525852955113009185768939049227734213232927170594556319056136373149341260751564406268212931850585979735893341864754055999228759475198260489850834841978638090319816878448653220219416500281086693124051888972347748025028767977924591241897945375992067957843219290889533186121124705927805283522284850211608218466289153717922563133402448694712444678677618527159673028249573448140504170530760450874407115257248710299166394588155492756393208649619213255072922262030588485884929634609515783712499733351658114817076895008183280348527478423752973034261995732608315519854537604833506954275973397420253668477636015568658176502595826780035984606099480429104003489272058975325372658669243734205583601929941757986414189856500763415534482734588571072128216359895151513614746861094621428841590683515886894218484147971624494488119367662002024980339501720681682354175321024998596712107431600213524311040090673894007449661887216602279724849626501018220292193147744155200621359153789735421552909568598665978571033193051492131554954627715198896238933695003729129387829103104348131089140189472507941671284673734809750702412147242270016675772908479489745093424624903342075270299103499765623778606419193422482400021872702436224548691032074265264382237588917123037933154473313324367993753200631821544376825786902480573371346301753157181575054401386376640533006016851267231333224693882843645100774057862456848611946592828917651768232117003705238220490748740265441514320482865705153524022772251793122321252416993872633430168450309539815016005350085270901117752753429477860424625869878169353829449881221584711981818465570252322967179009125292454582803967283084675376190745370387097914949986778378691250872048987418724668144571699424630953308411204114795770317629493012347328567522454491558308880980458673474709929061928238498351784277228755140499236706681603609735036408759743494191763302626322267354457290855746345395071687481014201255287997418788839664353815700956223431694888387449145897572086973249264405569985071787519730638654965)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272990837777912318931274969428258302294957577247001706027171331341003299,20284846164661863190820631143328294,6972809235074996108573970947410663489700298507616651170620527206410211616554082028182428622152850169377303086,8544958609025378183654333536612833719565504875040384056859147572406410149666560382738741150591537,1897361964405608520647026957708845513176496995305811829858598108874524225327573554,696982703249649497591336151901919766653493,279289906697023172663290423,3723878399419406447471489755704,297422908529501675373439566,3109856503562993133414639053392,37635411631660360903311,309518217960358054099692187,2535607091896960308352077572772,30992789678531565876365894257453786,10304662507381364878620179015969506,46408252830416905764208795625849718115499338050292,84415795537810231953065727845861960437,70000300925135898080496300331932333830681218930464177741889835549393928426449525812323492736251669254,25962752096817538851017276697520927,70000300925135898080496300331932333830680616181494184635797636598344734684658488174922337141043440530,383170293290765978880277637291796323153243277646572451,26043881735236867899202532417645501,10304702164988673973479291074096063,28272896385815518563633486081886477800016798225488159660241717853552618432,304684728399063645894781890,379621450331966111025310662,5890277888327682355093663484828078453644319832729623135697920423918248279387973475777948457746368746473335766,307104351286267039396441049,231612120087254444890782762227928089801521930183996255530611575626297705999323,15543226267687226675571035243898363180270122205772522453884652245813416038616482950139,2931578636994259072443639639038,231612341010568673443289662541584432445415394397477675931895740105666409245695]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 976580337321360639937376995031231561634377803951435077731627179810264518218906827515643869824170799793025526605439932039211983087553623800552798498224279976565695410821001770320565193628524909666302649979679189499983614531362811303598432611765084159711514085446898299954336547480410439685209598014098665528902403852221202080580845877792536989682416575114095715870165635314191484791956421334057118449120203148305190224866081183924976019486437460763723262527876887260878048239979816085200269359414285856232407111673428948356669098182932859645075498059821803669998105545553827574458893687718845622639261356681188750035465667003647930783442497515942334401767476504688431098897207095365690907564650075230843310437989784278340174224905103188873628416473308982650444485304931375723674720842750894900064912114160135011777871569481150660120266345838256853951485657791398391264900261289904930972502128387982332036329756867833163612133267600491079073265440548190221809292959964482103631417678465175279032070353489206672916951158260639602392999673864626131107438612334952140153190475777845457089266028473700544400884009087787203362538940788332829093927799883578505579712541869070579359358523582934410748904996989077325422363323799242131917419517179619911799459443945389387427312349648099692334246069822621161783565516859514206690377388555929298238528913427622732307969233076415429143562942173131359387976620460990341523708781054690902339432880467358903242711676005265559307439887715097614581034750022303721946381084825416035264846370137603156497731789342568038792426288513075636039386413552774529841749066636932632462233650735426688771840818942808020763143193162860090696288654083929327703318170679443552731920527529625167310304979885246903673663741600575493742503528626087115501437447555037361217598501077649288762413705198771356952619986860877163902885502112720615490879169234802105690829586194683096978641617266464045768443975123928268973192448191733793290157368745714402823383896497598507014922514020678451658802925787806334088823730201410674967555326838382142296136409904810046689116017890764473451091325820015907235224659280140161821032088444443963398387595185874966561146025845556380448995278577618952046487941040501218784178068050639402603024772562634361068573712038530635669413434526211076536401678838707616294836005516709498325385227429047359092813993038905830270921608745717370436029491717441307558646501462363903575527888582169540630069502176623700229367463195900912785167456337951894879642420198744999007119502303512823310725594311935918082354855278899505442263572602737863844037773211354595835903485362036346836248462337527524892645600790158393302489985790100011842658036497275749738138487416799969852976733788074261865434131136638181469133596017405535862722152105286046332230887517453456263887052026364538165312645563620448214163904067979274485278386381365237498204747868131647834784954401573287266879784760099240300238658880267898609600990246224632)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8544958633397191798143072298041000347652407955217051168389159043694845356889041088504593548028975,3109858921119466405711731141724,25962682755250377431154673724075166,25962752094404409668349484321451167,15543226267683140787810550284069473348952252382500697007195359992071164574819786140832,25962722369331634563323470496050337,15543233678380275592724246217012227363749308203619071376671435807413569198461062982818,231612120087265963422684010670223174585799831637531134681671010685341146262698,1897366487754289646949530063955362893178937443048763842413537455951694072709622956,1897361962527672924861314939351556699413450298808237892232268327443603202459544891,1897361958441785164376355110443763891662331621886316801889229904712673485378268476,15543189203359076480629621420271891081719218361152362532392704831216934520496317246781,1897361963301248161137621859661495885270739307730018347758838416788309731244485950,15543189163555104066571100060419042126036043460249464779308333930910325059276124433727,15543189203359076480629621420271891080988289098403728360932958522954513846888150576448,275659882268902548737273153,1897361958441785164376355110443763891662364298963481347114322895588801988275449154,1897361962527672924861314939333595209532214797365154402454255259703330216973675843,1897361963853414889712006252251663773223368626478679467991713010122423798330273092,231611567192600728073285523970220858873116141303180102414910056747317639228741,231611567853126003838513572574103662543650007672668864580872122646713531870534,1897361963411096457250507104125243959903674055279545387999381592217699629661138247,1897361963853414850219896876542718761504108245102267348406052234916507077963656520,1897361963853414899585033596178900026153183721822782497888128203923902978421927241,231612120087214952781407053282916370541140553771876669869836369709577339383114,231611567367846963829802056269366327888298758790191246205520468243227184442699,231611567192600728073285517982448650761081968015068144764019910372773441023308,231611567772246163837061653189371688057964075947670456611146082506682687008077,231612120087274190945470616700433949431712618390056048360999178584657889307982,231611567192600728073285517981352033818678132188377964592575352654988007419215,231612120087264317918126689464181019616617274287026151945805377105477797653840,1897361962527672924861314939333595209532247474442318947679348250579458719870856529,2912634240064169548021730700456499610359248947706837082429377108424643971867880789,15543189204267788416042528249965725829305384229832776547186543455005273537816174767446,127329805872425253667506651093605240230271655040450459592942937438175245440082321014238551,35421856179289668889944,15543189203359076480629621420271891080988289098405722365185912725977232949056581381468,15543189197028132217627209366502467367392625014497065619917762816916405272267912621405,231611567691366323835609733805370508965211403389345097052144760578661363461470,15543189203359076480629621420271891081719218361152362532392704831216934520496317246815,15543189188885065325965096992300977071237658117760866484184278041743401061565743476065,307085753671212168977493347,15543226267683140787810550484985786700123983327027082673361975323350744145734038170980,15543189207887063849813610807100814850864805742245941969251944804211535510305051225445,1897368297006263686335319472342804425403269183224816437948719671564770840534822246,127330170293263171387777494160281713909585607274361851671237664879575973997362700451032423,1897361963853253069147531209457303019177466245772738879810356638338906151097183592,127329805953951029214171124036333843248492551455479693581232033510560236106602602730335594,15543189203363162368390106380223383551288589615227719225786197526699532489511175957867,1897361963853306989040865510736892353207672960116678538901189440869024169748049262,217616240936559645824560495,15543189205168327901925925252803879021911855122024658170583387141425704672693616356720,1897361962527672924861314939351556699413406740006816020539113269686237815567789425,15543189197026696600463892184084265832766358925992460639173799148087106559787639221619,3169277630613869799247730158965,25962128096456822802554303413792118,696969406425897053925368457537443566366072,127329805627843412513350450048041846149637413648351145675184648292998538436709038669573543,2905223546352981311514622157415943584256639693281144667061033573085529383302573481,2971919789753675440078599044780947819180123207107334181685332571140653419328417194,2882991465219416601993296528294275505948811858884122228503029146622576135764946347,2912634240064169548021730700456499610359248974958526212897130288128601896952769964,7193253898921874601464748014352339594539743771321125654585702437431032158600310771679070242578120347342482862,127329805627843412513350450048041846149638875328416216237830777171778656875791219815493039,1043085767703293235309366886793558803657841666689894994356840661890448804404457330377765596592,127329805627843412513350450048041846149638875863710338211029340851160391321394091475840433,15543189163555104066571099859380108172564186870591887328695179836343921844742983232946,1043085767703293235309366886793558803657898543585390015717667966767748137222254013824472427955,1897361958441785164376354963303235860908725106635667564012773040387931758983458229,1043085767703293235309366886793558803657841666690787116727567783308825341522296429409563487670,127329805627843412513350450048041846149637413648313030062162087287718727504513897676975543,127329805627843412513350450048041846149646915148718727331798324713924127269110100116942265,3853565496998197967562910476843231137608399591155079064521985416306564023785942126891573138746044851274135771309964832186,1043085767703293235309366886793558803657904530626312102091990030288282261216606567139470454204,1043085767703293235309366886793558803657859633296727007719627864769921585975386020094982204861,127329805627843412513350450048041846149638874213286393525403127379884356310208578327063998,6899417279363313820202424678760996707594808427963266150140994978944789703944404534151371486806632508934827456,842214023359779519067678793794066980907569388179109637465825236015950901963313927316064152498584176012738,703349849344755658013117372398823435664027366747567188046567901083934502828914731738262231973411863473603,1043085767703293235309366886793558803657904535742950620502612054154452429185625730635308510661,1043085767703293235309366886793558803657907529629233147819489076003103272963552194873636400583,1043085767703293235309366886793558803657898547969671784129492937207497177829856487863520898505,1043085767703293235309366886793558803657907529629054611189471852218247205438380620927032339915,87771980290527378843630306196631170118515488993072849764374907716485383827406047240883106824900455885,127330109584903716778756853832396077764455430590707120988257959760790935683484859973479887,249913362270612562563849539568848874960,252573928623278292400632431446867750354,1897367392379986813482306810621644763791303092270432298948679124151817495152176595,1043085767703293235309366886793558803657841668883396460882977886127782874514388645085434490327,127329805776060905460800182504061259834145738495347818458304734593733157331395567728700889,84415795537810231953065727845861862874,2186386256367722370325093482482009052303539628476848045504080891564404674497850847,127330109584890144632102008744835030445558563577931464668325983413143844573272136404151779,170161711487536517956763172807505489380,70000468027289511289291274149756475478891307394553905676137635982481357374535408842245672505327988223]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 25783002228621943631560510537302286169179901595064873289128188038564062520372698069839257371212456635048899404233034827816600630187447112773378642960882590677566063605095901228263912924359944209590058042940674269521803200190296735615378848078479473931535265131463124671442540903052976227097112736917786605336906889531448989737600923911846162976954078266311437523327636507575922471927881692644796979261999517845319306607923931112913575050657531669510150280826441907794997710493080928877835760876722470024008237116910468035835455683567560027588874027075980778580850692868954739657123847023828108217367023449860165829099431504849382725045854648503367122369223115083136827829372353775916799951055838884726825853869962334093765707511505994090570694678730006015467423478027696777866862642527221279360168336633807616862436779706533048689555576409020856603398031575216655083135006621408148111287495622034571877583704832905819400340595853444766955427600983235355713452889423978391780430735945274907695974842799949560253013271771786699175137116134543723453264293175708805836080546008196985288943945755824492396549856446224381169986468396823164798090772572865934592431623309049524761766845619111592393789019989288431721988422183032115752496563885105125246247651970785870362295581287696492146111853729628870549481166520750278000480824485144709083750029605070282081611525605856626202751779736143808665734759479524758781601495008921735688232580902658645130147524444849375111679204585887336714374646417839863498562530837350300620264546168579739220878772190641553186266972435497514658083226077872512869735444708896519959258582365841794106830450857496131794098429271970870136621523997364552413782004220149336462275090355352106548382298215115276932827864857407924257904249639654667645079990767093049667098787051632143444612937073956966626807485481755090970333163177416017618805949719497864046579896116738633514060879724850039315697792256429844198023674570338690523840072244986730721267248488761514023268582789312072813821121530624795664858545252826038351061403752643088514526287662780174604403505353047044875968438594245157755232490790244033915071343963071615885418886916404634803535413939778963652183253530940740474608020107875832488271633510708385835051810542567990326723766101908413462074744846909042151844773715959199500893845456775667571312403727393396335845233317858679510641056293364430625035839094612344515297370120997148593627813680055694776375418440807418479689433752975732551463096411122917765403643232993181670155828831757794450249830739301129420710632994169994741740072759839816228018592410099925002383767401928347060271533454712544273999533207802853484656285673430527259771304100664036379097666751607375408940097479469422991216288243915197846733987827603421645611226794815110164853659987452403530204093075870059194708580863286085768168841023076225305098055980699514864179417640827462236770044003075921391195818769069491781361024797622490476694563182624601502317496245568339378843255602560680583969371711354030901062271334117194919729843049490967870667728517016047808303243961052857447849708777475802961128283542752045630912914311177286008482669901043893416811169737998953202255684144566973031300291708759859224048836091405475929693543244155785193650802708591094459487025241122668403980899735806124429002411677)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [696970071039894946382862043457019874258441,3109834742898240070094595468811,231611567462206777164829295550700880692867464768905572776067972521191701196349,231611567462206777164829295552893445419196265823322129426719194112882084130481,1043088755042738010340244968838731162934615880514388890280387244923329929947327148148923543224,1043088755346368916885493625729031216567140608485856947794391300457930141090325190422723079898,309522350427393520863948507,15543233682906165141054906332794080098193358809957736148899245387479462653542169292511,1043085767703293235309366886793558803657895549333642941424144971351971711840939916430500933345,1897367392379986813482306810603683273553217555361717950005095974031209662237355747,127329805865014559956318414586496697189715628937862960639666875078685425394162104303333095,2535592586705766480248910163688,4576211408288329450,2139382857244862179753859854059,663034443985555182223083411348591438657837747797417119072650581820832920270168431307468304817885398675183,85080734083975371739830841334800854768,1897361962638397445570562630990532848295005126931373361930396939735412492230176503,15543189197933751874114049073074445093232681999828458505764781431024015479009023110904,231611567853190186751953710978061495627210396433918280829888353076779039043321,302267762221753456221335290,276876482852898336198143739,4090307440055771812398194142972,85079273245348761317871070309357367037,30505942512520507894598563736071934,83085918386032233683047832667863658239,1043088257719501597838731897442893511839080008739962447980121235617798383198513469719359500034,1257864355311818869322107760390,127329806028044394731754074120362567396536099821601720188679145972716158024065904968445704,15254214270175963456093280316829452,12549966921803050027306061890632912232094546976374233327296748951203906883632395018090795420856079,10304662544862787635142154567593793,127329805627843412513350450048041846149646549773309401916822750609753249151279619166220108,1043085767703293235309366886793558803657904535742950364608278287615050530918565231355461873536,231611567192600728073285517981352256891466990481214316296133168523488361688962,1897368297006209705557914815667526784070349898818821599418408242143257004394655622,127330231001695909071695411959977445392076146364009123902667647265397372251820522447286157,2337507671391592660293560709007,3783299521305122719464814522262,1897366487754788466847746297841955495212616757682256166445535150173019660547501980,5431578165129668052771499305767661065485006810208377065903430813634370019126304468336643464998177200704466847,15543226267683140787810550284044953420298398100863309414812574956667071996217663664035,1897361960760825860082930609750297708655491814999840199854335631477073882855223204,231611567192600728073285535942842271915103412518086085819452222946211368251302,307104351286267039396540327,231611567704882500680000321165836529332886368033614845853213581110408228351914,37192960009647294951340,1897361962527672924861314939351556699413450298808563173364244951676256426642091950,28272896476320679770500748605334851805381073680885670208534363105611722672,1897367392932881406314652168892337097653836478431490110267826904443148352065875889,1383075036498696192120582242005518296690611,231612230515135109067664405591269930853664252362906603428151846745845458022324,1897367392379986813482306810603683273553217555361718068847339745427716052553281463,24339961197672090489566136931364797,15543189210596082057961883634367677287300554475134328891273802400494897964305211174847,8544958609025378183654333536612833719565504904971937544778215388248206025834351975444193297280960,298638475933664552598548419,231611567758808976835999907708834317154636904953490366902858757283465260937156,15543241093599876113656269530697745827021181685190252895008767066692704115513944420303,15543189207886953421872062158080215894771009309838702751508390078026652909917470437328,1897361958441785164376355110443763891662331624545502960204793110655549706985254871,1897368297558578658424312007921129200352201456774048475644855760620248646563114969,1043085767703293235309366886793558803657841667787136401178391114808143061968178647941195149274,2535607095586146931941193986012,2080055731869835063316160683557780145876959,3169280050826692269940902637545,1897366487754774932571958812851291770711250471057801978012885453901160428610760695,1897366487754289646949530063955362893178991907497707031210662489966155515686563837,70000468027295480503913147343576843701131681091498297899062572707095691341000661778009563338447499263]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6854880689882061559015699051006839923925960040168618148374988032853726603608224476860070416494594172551964098475399686227645904015786545417802296169981456730430360555242376388697120333233398864141051710730923743444488769491193317791582871982989630354188762409377923773894394394177365661587151259062086649902173305712597906033109186004930048021570139614353915423175507845312980038292111902336180479532579099131470485528698278163458575623295220937902260957054409634764566801600357602885274390980380639308588058415046939528206497980344360409026992083100550949418640654084431136928757081728460111332505348902629942678886476817865588804044922046479872904321660567281579056101581970399583194549652845394673135973589151739073343614839021153343177990659828441468994191057095362507652915934122336823303599339108821557252559717606956288562588946419323429344265054413928850831335259610478531814954471561675215294837334080565489399819602615657462197044594989011956812790466148176175478701329020046325220457613592359859341333990369285766214147468498903317874806144612693131669851674610094847421356112705127150157553242697103884162841664823358895139524015165191242278987635522890021642772376518037667878869841553432294933327543327640705235308122186874943275894779529986509245421271058988379361525927286805931788320287018195299074750904677180461207192398877973103465756785146020529487932323966889431188279140227328383016160227793528229903642874906067617727497381869517846859861004735231540513524689956185786934481562331550780082330802682772914119735029195458525783405351810056765393224370473692714141055142172040175962912725718686054709351285015303556230929799755416388801518598701266871503323874043342649388966151886214925349749248618213637041449222392589054230871359330442836214627232213439381907001724051515477726372645932670013371493356878744968352095677288558817211264067783713746394743105567165989897469069633184890826819852020626222206812857441082427802428756139047887836587250694352757503181918563999176517686459342056653916035527523561172931419593946549885553890394696226613606385714470774147432156475440470199762307009110332879216771953365387205944577418924611020679029943643160503954753578702214644014603986948220497164272231906998106981452008704071003492220366345958409624524301778875113204867998186464584897641302242474222234921853344245979901746924245109709088212139196996855228017977332719240478610023197648556159957562546629318019080732796884135371961645189400432343675580415227289373232146295180645128477546830874482425458703072488318414855148229083206283472938340956329075927137373210817814071376287824795378162317216502983683654861953516981586856171468150236081322932023112744024232041279521974340502045641637919694432126626206984906209350256465866006422891433777760878598752551988313689985376429435973061076705300447874830183088799673003955356664198093717963549556594312718107528073882408736893988500109074535409545356069044383543109025053564612367942834274320366288010603322002852458876434945429206180247070264076395814844457342698508959475925575279168707791409190017213604581381366220669)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1897366487754289646949530063973324383417066554712151021356598631524885875601158149,1897361963853414871611456121718397309518707618347823913181618488153045301495574535,231611567192600728073285517981352033856789751117630938909108367631985129828361,8544958609025378183654333536612833719565578482722677946937255839926577150845135607317550345465866,1897366488086328399470909894620521325957196113783911581313792579010975883831783439,127330109584900097392328932954837712838843726915438363357788844549646922881052496144347155,231612120087279137301736187106898458506131683948674739289262496974992363728918,231612120087262678238817864399001219959400879590718405625098676719376789385240,1897366487754896313221655776415502072671779725890005935719798428423027035529523225,2535592584787124941598073860129,231612120087193560418643806635176134421263660583216187915038390313383361261723,85858135906342243409804366747903251423831465569377856582032964225736084843534209466364366632956080286,231612120087236344340652228961464385140513799328441445436089606247800871301282,3109815400085126236027799711907,1897366487754990666447749927640415497602723833989935384533864525081866229743857828,3644650234838872595242509938856,15543189197029015641159598558667276977998431502762694996816837871225569599473761366185,851205811356589010597651757875016890503230607477997280981413385544063343447045953258736765930148671238315,127329805835368168927817498133531184899233340256758090561000205299553539115182056696426668,127330231001700433304325860377015631424265651124298616500252898675079309527294189310554286,1043085769706700175001577543627440619356257864487959966553678397005660450720770596871479472310,1897361962527672924861314963877473856538862178235686546668759385709334741170237627,1043085769949741308570011998852014963944365324987922067031877401088328969452698884573389369532,127330109584901906643790685633917288660410660718151388307106225166238905754246937939259581,299849024255924980822978751,299840168900026480161599680,37193104151229019238594,37488324131624394469571,1897361963853414889717228898981207514225352356856705729252182342932949013357375685,231611567758820498782644500201483737465584252631995776413599554130943476216007,127329805953953744085181531995572366999841281759802567478519957730767326865291553128034506,1897361964515874692639431854453279371401508265232202395445329450533193225484611787,1897361962638545753255027744421788105592229842445349440864252301315385522601832652,10036337252264988634854039911206729518101442768,28272896385815518563633487543521919602110900831565321740836075754753077458,3723878398533314187198811386067,127330109607143034034354040179950533211431587723256580121940794199620801932683758978183384,56521090553835355034282904538653297388353384569123144564811250492744422616706866305414177242909752431224759824802,28272896464800540833122345297368053211809361966074433542039394223395942826,24015403015424706445376279420252588,696981374102783336584288458179772557341103,1897367392379986813482306810603683273553217555361474729449697496797839681502818737,1043085770860441473215590091349790367475746664853302790630819369092273005711051878115386044851,15543189197935408630271168546988243164055060594081101619389529358393388592149522526646,25962752021863400147132921242694087,467955344801174200138598937284922416304313661974045728757718303412636328623902254471328568829493548678544176670814691,531983604870315228858552458931084256501690489756648917451250732814524185317105721037349426679664355619916389764870632,719028062740477232567399448754377369919441145221207156639218249440622571233960724872664724049531681878527]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7528693441915680959742001902628945641345415357639986518915283337765331968711017404847546629704460268263948464623614694235345669464415336009010697360430566229343531366233373256744554773072592822864496081983512397169258811238855697207326487743183594080576542399171428384786569920676158714267365568239415629745180585699427682579198115607519376944724100671842259249788110942554439004296286779591360429938696659109266723326345414518987146445568118022931289617489586416454844728916737539320177618473569281023802030660814162192008164613681433680902393490713869164951209697837848920464166175202008624899477844207001114795946809545608410517242455605028717743808696075486844476553853282669810138348678960416426625427805522224683925785880646266055970902766060868245423164490958556845251235816034827725682022259835424868782525411506425986950663498503059699101678088263966491535000600830022075791566899983151042925824966746818030606542911145889110210662679965896758886662167590463019587073817233075563383307058168503821258189108673375081721140451857768922073400988006888374184319502797570836921302315330614410609340335128777469911266367686611930758035031799310792323295725507495335954591668075010594314035644295066172060023214723769797308537710822347095852427255384144211708419069133969817859025039794233323902130272758736934971051465729635091388692296191976058911332598879961838778209933499888756227784170232196815053897358264190325329352468224912497886363580210520492866324590756924331886097451415539281744834682937926800589252960781037270925840608600352544595414122565500606084239779936667270611327704747325711100374559544790625160598161280363009168066547477029518488761156124795216781924193185173481669937549572215555075630695234393115492624172112018483259986928377180015382792195492392227645665532687268207438837275911090772734239642519401118736125141080788194993420931100072673237707218052566561531396822639180104802826478964264939669181460364780838115344924424274308419623075558705760565166311102296434570505909843214299475966237542685298172164599997870672954845424065118259352672459835620765106769643745201331458954641541387876090313855093996964733951854225428645170808861385567649296041760844083805185240536739486825620711737964025473852470620628821030378497362471131196616316071979724197005597046467601561563346669339699924050824576436696116046588038673061009507355895066995179150453985156937058715494264068599009116528800742106734235106789973723757434828756264703786509993403285524480788628328547925301036346295981048276627913578706295358257866542947519301044471565586487402471398441067840477519201210067916933900564448856944633764199700636515116857167326072992618691503875757133631436120081426900163236432995330965132778252897435537019119861176957193243692381916394505053470661091195641001417030818683818185640861567028311667818740809319243047708632043429985755246661628883697707229496438957938625819761430349235597833622599461998486877242037842185980095697676010443509215441168295998865230541992334896618939807903466192138344580822280)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1897367392379986813482306810621644763791303092270432893167151978845976776787604012,231612230515135109067664405591269930853664252362906605846446279914658814997037,1897367392822453464766003148293383196422130399993164781484450328777845255875572270,217629079942477143446893103,3763492480381408793662777602615,231611567192600728073285517981352033856789755904319219452159719852333205303864,231612120127725631888602976925237576631816682283273350201347043770684310270521,127329805902068030831300292828615107903364907835439705448227182105370726663631130950873662,1897361958441785164376355110443763891305497920638343891562996756375424068117049919,127329805627843412513350450048041919757333959276284025730750937989100858310680517821837896,231611567475686750498404615448034388263609840698182973476850464751515388064329,15543189163555104066571101064755313799401694478394867026797971301998490550156976435787,15543189205173187297519528239911045405377126825589710922734838696446784253997234500172,15543189205173186974000168234103367869372945781354142839089105625959914480753911509581,231611567192600728073285523970220858873114145027297272602900250163057064391246,231612340943153997234397172200537232358161982124998665050406691229798725825103,231612120087193560418643806635176134421257012009348110897473420411011559567952,1897361962086190324795809674755648182313851572899866351252066124652055213294727762,127330231001705862163138754366437492061175097967062426810536635845835188756671277611070035,37486108081297681330772,36602447773617727255125,15543189203359076480629621420247350198785415862024457189392948242243328435013188301400,1897361962085961158666718856937770833989607911015640915379087319570316413950210649,231612341010568673443289662541584164798354074963636370729548824651327888929370,6991157224004385253238476436676174545817693649579512172811189978470127419380955108780226754469957743189930587,231611567718387154974899329192789479399818873369828227016861311139071487095388,231612340970128753442563702849583642167824628953180654095737965929672473555549,8544958631407412911081583259501988412723773341137298738682369940434380401730507774287560804643422,1897361963411446943139600099822197309438932046112234292756160996998236477563318880,299840168900000091882533475,1897367392932881406314652168892337097653836478431490229110070675839654742381802084,37193103907133142905445,127330170293301169752973213905447606283875548637218219484468856499844354672986386554925671,1897361962527672924861314939351556699413406732693628154569637768264425313871573609,127330231001705861058576259439942204353770156255061767833941109534408220654083662037365355,15543226269498576699605201044877050092945040753273396258267550467855748520986264187501,70000367902907647741893901414414781245160768464030373549968574228960719530376099428850843170697622129,1043085770860434054379253682760991037312386866719251333994205960736595379389182509697830204022,15543226267688110099103424436063172790510731750570667737475841614300048088437351232120,249915310332672464180934190516688695929,231612120087193560418643806637368699147585814037785801232173836956262376387194,8544958630910272074105061428963758313076110790182187912492508787550927201723688684359650663969404,1897361962527672924861314939351556699413406740006816020539113269686237815567790717,8544958609025378183654333536612833719565553956806617260083593409771425061711335956240417699115658,7009782976277015128493266307801052707964805837505745086903124252697840311356906614119366761628279811500651158,2228553230127360261308256531098,1897361963190240574153209062927331771953931983407818350926349168396320289758098075,26043812393671330495384355800756899,1043088257719560883388421443809426780131180445026781826081726989521950900715613102451947713189,15543226267687227053051427403266516224364683761812415411390299103644472079258741617321,127329805627843412513350450048041846149646914970269211597350179543363972577919169056453330,379620269830417386161746644,30412165820841479321310211443298338365496347280350108697248115321312241341858998617358967591382324801755865035126916235899608,127329805657489806081788398391529946390874330814980209313018608723601107054443263689536293,127330048876457407279710561692707162234026008623957554709441823410888540000380385055716226,231611567192600728073285517981352033802333278516091354498363352868762212611037,127329805783471599171988419012375178080326774559343391831817283190641583500774493786190834,164844068971183393200086307922794787827,851173002328670016958412687203258055630963608527778656895331042707763440677204758973933536531109295141882,1043085770860434060711412491349239494758647018479106216928527605245067523717541075094443373567]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 68377270721806937049961247453761179865845852230415593824242587712471228669521921734761571731064940588485874220752456926542480877267411226179134702276217897325415630672992309592689226893046462488056630884252212350860962556484649670257201532685166661213892666798557592362191334285767690565854554171887143554135933140633895242214409210957321656851262073538533975544523826605791307820993922967297609109403106945047129150492635496781803404346191378718031934576775098712525130963490841106649042724388094031348666650949886450669460517414669741151543149555186238680995136367826192991284445582509333115908232944044774456533020632955134638433923165541071190972024330099334562833096563854600923138929323387782513945192677788348204197020686930642647289197768546335837065777759521050347108408533045595935599942939931804800255246620093216571036371039628775233688726089816153244436347655807099613241349834940689881928123755936276014932779154698994694174078130563060535694679613059008962687329070596704904230905885293477865578765678265195010789322863678154884991273825350606759055912891530198385819364849028267288795090847075721329092048555191053284953901939426774286517360578826991669124792446006485528048325772495120009187776362284991218155441594057268153058826150646133703656932234058238736300872586000833339567432620329508342243037052134996355626852344254462450561406444283224326086003429055751741762610407076732634663563261566056700223166519187225020986406995282547470092194323174240865040100655859284829888131855322589347501955917493904075108673943938337977973688577240384182393087815305283878586557007320824057675942841718455982975992004620078710944381891892794496441242013883047298499044506720642222792862595464274186535273439299589196357786386352423961271773656621244553218683064357463093616493151677126911357590545730253527418491607589783715886055202043889288847250855036335433961969768227904685206246255467931983236854932907919595511797265288006906036273225066269905723472204593032975811303200665467959261590712424832027576272644367349613941837790425700301705676604608667854801001286565079929231486089226858646780025922551119993618374964191227416868230802024980846604811773692755235039448350425191291351787789614465532635268397730606842177229474186531584985592322543001234204913013585413102481913249042551786757203609398687596607988668389034835717663021925449006559242147263729955759071615941843387333594068168390721201970716959774804968289768528274055386765258291013167721857043854261178393008266388870757845153142434365305966643617443130623749271862676139259771427573815372662444601634738247432969817057833449561217961640667154150065919197555607145204942449081410266358842661420233038907102051624538451357991816970683925154184261890521673481078301420909218381458939033684389336045857455147707928532727543408982907817293181175329912910368156551056947294186420895322851171352244906278072933140360911293002127085620383086954700561842689224892848107007576177595023664083282810385196077263208485812390301784147065551701683504822247127035081331064222244159507453719805469776835948)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [231611567192600728073285517981352033802333277866975019018995634964856627508316,8544958634889100798994882782340681230989030450846974855027075802996815483372730223530771395621983,28272896418726413228128576117028916100203547549259260504373976472231064672,2931567749578026538715784066146,1897361958441785164376354963303235860908686981053678463163248476923910869490611301,10385851542738455350479259406709866,934043557789069491700533927297373196310556852360306031898258397491927423797541186042082158048625862554739,3109858921414632362676747089012,880301714123015026721616968751249048715841143831963783962609490214286821900754257865623491912480286389366,15543189193410844419404135823861560071046566256074330997995885705482621970435187651704,1780227255976117642199084118854865328468169796378290691741202167769548490177331938921338947859631500504774633222222419259457073558663,28272977357804578743611377635653067731160187056018872488788067229717476521,3723869935610359491758892266666,231611567677886350502034413908037001389024510158161184481421081045207671092395,1307904426977070434683766630692430280275971314764840343497580105392250634472694805712432051515,1897361960650397918534281589151341614635970264076120475364511529922672383340033341,127329805909486867499275807106661937055514275850663968372422891121476725562620467141915966,15543189197935408630271168546988243164054792947019782672623160253115054578520822887755,696982703330798934585419044165379387536718,696972068289363150149536958678749095802192,1897368297006128825717511580188238338372453820153273604081973830547150036337145171,703349849344755658013117372398823435664027362930770582841355445457694583211922567072168107117796783961428,127329805627843412513350450048041846149646915237616787210641508849897018015461544764781911,5431578165129668052771499305767661065485006810208377065903430813634370019126304468341480201348360236685669726,28272896385815518563633487908897328934836630303258367405642493075192264156,8544979007238764232817404338245913695658953230748165683312069043568629231825370744065777424381409,127330109584860289333744029573003564656397695325639717172038847724623844194931117244003812,703349849344755658013117372398823435664027366144965457370965031564138962964723684728256301108336048190957,1897361962085961158666718856955732324227677111049945046320208530155836265244636660,1043085769949533786529793677492373960384545067008269775090963813034661108232547459372938147317,25962752021863400147132925537662454,127329805627843412513350450048041846149645818843954075211119733404314375676761418314528255]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 29012880420965798139846265707812885481121645109275373345219914926895575711587151724387585357999093306863472503095687468544345826039888143915109857790387531280549380175526727196357265824923579214423097560669508623614136169821592802355738265045035704293634833345519385528308423102314213116233562601874343331547047316550142573616661247113003723577423088958055037469593428833367176115894429914927037174419365941381691636894291814417100571268930360110672744831777724769921754315558433296396281481888652008220386868801696673393192831656303464230915234896055474232438250393855529840181487534593868094919989485829047213572938422514923781419227168876318654646703558801012433374963793808609898249105555709526888937958618271420496739617018602168952659244627277811490096616723936824941575554727970068234336697685489043289175451722410037237668505187765961112287405214877587520898552831797959949104501197225547685278263732960850264995071993254498252418614064692785673299032754367563373789974779566498768241356217585987569074581659468409305453436197650256536266098140976840795644864509029106609577111793356991564176365975752773967414084171574837828428133367379937881112288751416804125078240684682398047833764324164567473649750551684343882602623521304853932351000357910038343726780634148878743553400324559975774818316589902791699493549997426390463117106552746566274835855254415730276977460400500965984641069659350595521675071067503808344255333698868144728050092512027989479451560440240159255802289514488938698229929295504892612190330981228419153182702670774304151436791727752097306188456173060972989144718991795966079601902340704598282798512737345056962711919224074118370836681022038530018429696693536859558246477753972611612321973550594773757603633586337507855227351171184804641673329212179782296597852111262028949519561615618209170288504916472798102822490057561010492536687167697945628548032086725025288024584988788815390761374381104803790099798445804842219960600052507827532718344521721995099710145398031043859925672663341495661189476297198410528479457547345664791582459080511594069154132322635049276723619021348950695970262254676805725943194029226487503755920895038434290999327167835658630782551214388368421766841671106553695101758401001372698849414008181782618593524833479810505248149526713082526537717881389876882021978773192711745609629345542650028552528374457457815776351044557154057640765987872630945658755405746640301536076449344600438477110665049100396587938230473083878092764837909395821677594735243912600091931847965090954729099050486891674354862789014049845209452443351919691699813894555781741628399618976203576689518522806591405614193926661538455239938140468978671987682563728455148026906447098846159611994205003197104288146761654836462854283033186173803298735446243163017209477808800457563776912439285142699083090338023005474198584966544762659914816711580787216951592955258944491245973)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451281297096620918412290781458497551117739031398530437656430594996059,3451281297096620918412290781458497551118214407627613735300523136890797,3451281297096620918412290781458497551118323346351070848764714259822563,6917765268291234392295311245923413403121180947877014231736643385389345562622861487117990712296489806134753264,57424142141661307932616837593506223783647689420847063952826701242230758626801247983848789096761352490710580836337,1043085767703293235309366967684919546918727045288420188633145001376745936281887577697889826808,70000501402070534429663650756872178726519415048383521889574654125890478270400482977945811254652975102,15543189163555104066571101064755313797574638965860675692789683077114328818811323529215]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 29490818759541657113365266890181008627911689709131780898172960148523236381220289940986175962107653617652524924384161983762119220559604866574244165279423390062861637153781207719483052960749672216559261011211870637351531184613514286208577583872443566466600261361878814079983248991730192590403319778947195052447597077654081233213871293367741746411728986134434185244397411175746979549526472116366585660800007538694597762928518649891669101738029088189212376326306087027505658571070668142766260352175281976271202565330336478295860511024861329777497216411577972097018477554423877188606551692463585334299007687241342486961451085386112607967833464477446281790376275008504095762589159080135971476044644541063544624741088157287574044926861050264133900474851731364651947156659302043644530036112514162860536547364738143474239163968943891540105548935577784848473578678119124110171586961555800275297182137010781278195889937990982421197033425476847171374484665187705554837957598844756408551786385476803669939169697090120892195522545453281501982200862458721387429182666373600003811939491983562413282948163173602883375655613268546565165905226780787186619827325565374720274829539967288196260714430323813105854645792972733979539757275870936516102630115087431867625999820610315282511000735586638478113881342329318175618267433015369565000783515078117735416889779719219655181336410189080508427604980161006609317413100355125624977215677662717084356730780909594345246419920864151433826775256338283892103828730264555245021678151913468296183667364395456081198428643651260836412467844832232878807233138473221558190782357980146818985917348844849295215473554007850378467684539615874947865763167828963188105727966459140422736935455389614711751419964821150466543549777202354194949095566548154365712709015773779618465731158242091340452991960361964783065656477612227134160333262700782273484114294159756934910109778140313852553909477885037014787289041909715810814500341164952464431966647142680889939122269754232964462293694438018850940063152595658771008152186398097627480815410326371200755190706372195903426889626101734547583747594851560019512510859632465697417235218324424472824059090533348149004648790083306097741071985882349735159794598603550606364101700792298324080567306564915934387417973345432774768964096696920856621182431110504338086036430009756200543384005831344538895118921105869036019813386764068890504887178333145950397864663490098269327519819615992483655531173425465088874199672108465378744972948285609151618868227345647663113235203401230511469023792864338398496318772827699934481974257247839299128200938812053409630480648093105116281278806736834261451576962441555631275059776536176970916419050150398389188216913292533764769265791780897281592323852592919928661193422656045431262504936836168485721638668051964021537202061264923442331437553554)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421298986461989858204625339533508001845427127856265922564408195272]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 201 s20 14336 (Replay.Compact.unpack 201 14336 281433441507279923758457060485253915225159144049011226230637247816234121711575124396562689336053725721322839510379281726719938026320840419745941870631044608436698474440934221425617662205421072036034299703146041437332265759799510977356916653698837211094658558926062258110727476383378635699141327923971441044791581219565634076595888135452175566363238643842248400464156900983023245378898803206201075925936499134519697014909892622856830806027049583060949269123049398614721334171743060577394739813906359673920560815161916524394057296381173707080982696715122736378348599443829327870927091932801017366204715869277141425774851027212728267934854256131971101786788006280182858330106320584272055421304611626812757139509694472992759501438453113058725320276426635824732385808276481823690279708058404262297030315391706532419600158859718902597753796631400450137120517929211252531375963593330879960082849856214355646587556010491890415332018480019887641592125826243122172944138616722818660188768439417623638221878638421605360996627157047407737016806985325523855612307022806799790402050140254010389972)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481551798289781047272851931653108241342522195968 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14536
  rw [show get s21 14536 = 116244402085899461818724117706481551798289781047272851931653108241342522195968 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have bit14 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h14.mpr trivial)
  have bit15 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h15.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818724117706481551798289781047272851931653108241342522195968 : Nat).testBit i → i=31 ∨ i=41 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=142 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481551798289781047272851931653108241342522195968 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481551798289781047272851931653108241342522195968 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481551798289781047272851931653108241342522195968 : Nat).testBit i.val → i.val=31 ∨ i.val=41 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=142 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
