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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 2348965891)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666230281))) (.fork (.fork (leaf 84122371432581) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552966797) (leaf 81605370723237347941498886))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 116008477155459) (leaf 116008611373187))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 99516339626117) (leaf 117108525670533))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 100615582834835) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48930482233365) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119309428007063) (leaf 119307280490633))) (.fork (.fork (leaf 7969714099905612644488) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50031738740763) (.fork (leaf 50031738707987) (leaf 87421711769747))) (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454287))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)))) (.fork (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213))))) (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671624741008) (leaf 23641983311875)) (.fork (leaf 54428711542787) (leaf 8338730055520019054755))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156))) (.fork (.fork (leaf 1368103) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 129204227498147) (leaf 8633913990596238000266))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 59926672416811) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 33538393350181) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 97318390243469) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))) (.fork (.fork (leaf 105015240155307) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (.fork (leaf 35737416622097) (leaf 35737416605737)) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849681) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002857884217955877012) (leaf 1499191))) (.fork (.fork (leaf 105015777091751) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 9150449853405299277976) (leaf 32439015923739))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 35738222026805) (leaf 35738222026797))) (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570810925)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 125908377247941))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5302198343)))) (.fork (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 13490512007) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 128106595147913))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 5302231115))) (.fork (.fork (leaf 7181279307) (leaf 6107553867)) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 59928551710733))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 123709085556937)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855378520966094717072))))) (.fork (.fork (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995624981)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 122610110881991) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (leaf 123709622493385))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218709))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 140202833862875) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 123710025212113) (leaf 9445746397716005191888))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280644))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 125909316706469)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 65428391780423))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (.fork (leaf 132506789388489) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 1925227)))) (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930565173323)) (.fork (leaf 59930564976683) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 916112505662633731795905560626)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16846348531) (leaf 16577880275)) (.fork (leaf 16846315747) (leaf 16846315731))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 68727732019293)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178765)) (.fork (leaf 3244301) (leaf 3162383)))) (.fork (.fork (.fork (leaf 3211535) (leaf 3178773)) (.fork (leaf 3195157) (leaf 3277077))) (.fork (.fork (leaf 3326229) (leaf 3424537)) (.fork (leaf 3359007) (leaf 3408159))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522847) (.fork (leaf 3309863) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3244331) (leaf 3326251)))) (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3457327))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3506485) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3162439))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3227987) (leaf 3391829)) (.fork (leaf 3490133) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3277145))) (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3244381) (leaf 3277149)))) (.fork (.fork (.fork (leaf 3342685) (leaf 3211615)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3178861))) (.fork (.fork (leaf 3244397) (leaf 3260781)) (.fork (leaf 3309933) (leaf 3342701)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3342703))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3539313) (.fork (leaf 3359091) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3539327)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (leaf 9664782352))))) (.fork (.fork (.fork (leaf 10201653272) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 14227767303)))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10201686040)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 1695755))) (.fork (.fork (leaf 1138767) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 94567664025616)) (.fork (leaf 9664323600) (leaf 13892714512))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 10201194520) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596)))) (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 0 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),(m.bitC 6 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 1 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 43 3 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 45 2 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩,⟨⟨(m.bitC 53 2 (by decide)),(m.bitC 53 3 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,5100638211,9395867652,36243148805,37316890630,39464374279,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151736094461968,81369497767953,362875617185810,433244361363475,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648986,59379265671195,464033908625436,464034445496349,464035519238174,94567933251615,217714846175264,21208797217,19596021794,23354118179,55572729893,57720213542,53959954471,57720410152,62015377449,62015639594,57718050859,62013018156,230919187501102,230921334984751,230917037920304,459649822396465,477242008440882,512426380529715,442056560644148,512428528144437,512430675628086,512426378563639,21208928312,28725121081,24430219322,28725579835,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,169343313154117,239718501879878,239714204815431,459650896138312,486040249208905,521224621297738,459650894303307,486039175204940,521227842523213,486039173369934,21745864784,25503961170,29798928468,21206896726,56109797464,59867893850,64162861148,408630210234900743977504861,32174977212080062009438,208931102888031,195736424386656,490440443531361,490439906529378,472846644777059,208932176760932,204533591281765,490441517404262,486042931925095,490440980271208,490440978436201,481642737930346,552013629591659,34536448719079703908460,244119770468461,261713567125614,525629111111792,525628574109809,543222907768946,244120844341363,239722260697204,239722258862197,521231599505526,525629647851639,525629646016632,552017925083257,31947657338,33021399163,31410196604,31408623741,33021464702,31947067519,31945494657,33020809346,33019236483,26577834116,26576785541,3664450022650534889795930886278,66311590023,67385331848,65774129289,65773605002,66310475916,67384742029,67384217742,67383169167,60941766800,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,266113222611094,274909317206167,274909316681880,274909315633305,257312835670170,257312834621595,257308539654300,556418657849501,556418657325214,556418656276639,538822176313504,279308438048929,266113761120418,266113760596131,279307900653732,279307900129445,560817241297062,560817240772775,560817239724200,543220758712489,543216463745194,279309511921835,274910928015532,274910927491245,274910926442670,279308972953775,270508584964272,270504289996977,560818852565170,556420268658867,556420268134580,560818315169973,560818314645686,4107749085576597688,30507002302834934255472677865918649,379611858025047785011482811,3723878398533908715133967536317,35421856170492501987519,290175846307156131593326785,35421892403824187412676,295012731564574974149791942,2416686261896018120986900336839,25962752021863400147132925538177224,394127675786517427570020555,295005647204103767823323342,30506011840789485172599468301488335,311907879299243541086212305,23909610725211147210962,2416152788,4026765526,10469216471,36780085465,40538181851,44833149149,3490025695,4026896609,7248122083,11543089381,37853958375,41612054761,45907022059,129756600832236,116561923903725,116561923379438,402469848453359,398071264022768,402469311058161,402469310533874,33650680691584670011635,31289353326164871090420,33650536567599693697269,394124871286943072905269494,33945864629959086248183,472847183614200,481643276636409,468448598135034,472846644646139,481642737668348,508035851194621,516831944216830,503637265715455,516832481087744,516831405248769,25962752079892577304348280902127875,25962752060549764262585005237047557,2337514919485463383937099796744,2476167837747515523381427867915,2525699946428766109927489310988,110874169613,86178107662,37635807919851809476880,3109892780192054758674024435987,111947714836,86177911062,110337102103,111947911448,110876397849,3050432971794649084212494340378,139587144321126226558567657786004550357399794487579,3733767402735228284338795843871,114094936352,29856974723800339790458176694391073,25070326037989090763931326180462884,25475964284228668315065503156441383,461828554846805744978694441,473913975381508598435877162,494455678061052546466844972,25475885056066154050721312542724398,117296390357397353511685126152612004619517305622838,113021456695,82956423480,3050424500902124420003460845883,116243075388,24989077512599129068293972283920701,291385511383846930658562369,295010370147117758516138307,85080409585223917500413821525277937988,278084965896596592349352262,3268312835528038054057002471752,291386101679666085457367370,85080896343200216257398988732896514383,102823137617,102286266707,113023684948,102284235093,308311653576219430940381527,102284431706,3773395991840173693419877044571,696981374102783336584288512231770890441052,110337495389,696979375635865440794415236090395668844895,3773388737842498116878146539872,478750269027835068952154465,484784271504135513069195619,267197991683150166724317541,696981373615926277934134157719443315626343,37783490022612003590506,2535609512110016986025940717934,31560479225249853180377613014798707,3783299521305122794240196153716,470287788290532664729211259,105505984892,8600633083084023788327799076557182,470277161668759962972721535,67797605706495997883648211980384342403,309522645683378482124132740,1992894264339822927009259099388007521128840,24015571433298488652639064568369545,302266581756288517379789194,461828407236833154376339853,3763492480381354750471275680144,10304702164991478401066422056653201,111948763538,10304702166201142054406405964435862,3050424501049752422387882791319,37783526058004213338521,111950074266,3793203041324257920268678074780,102284038557,3773381483992414502928971338142,309522645737421677652578720,4060590826956706340654743359905,3525797111177821447951515521442,114095002019,112487010724,299846219936483630902153638,3723878399419406515654096589223,10385831768338971542009828030419369,3367340786149004507199609901483,696982703330274003277621201394617241899436,297430878405763610013012397,3050428136091370625695795515822,2535592586705838537843216519599,2535592586705838537842948084145,2525699946428766116524558979507,114094805429,696981374102783336584288512231770889916855,26043228021892487421968038046601662,696981371668389068341547113952125842887104,3763492480381408740881655828929,302266581756288516842918338,3050406367162458202950262493636,309522645611314291016176069,37193104116044647141834,3525793483219698919142050632139,25475914766626949163754738743677389,30830530399284500837764638853992910,2050222154145751607933358608848,5709671416649757704383247672157579768784785873,36602069506438769709522,24989077542822864908519858592584147,70456386216624323759461067773664432599,372358007887384040822149593,43204940494870398008804077117526118875,115170382300,37783526084388465643999,461828554846790351815905761,24177890131257704209623073411109347,37635916008439206875623,30992789678531565930422283925426664,3783298311641415349487571767785,101210493418,30506011840789780536677421982454251,479948568225676996370371053,3733781910583041524623105069551,2050241501534018357028004041201,101210690034,24989077512599129068293976579412467,4233218483728819052966699739278635725082902070315774659424121709203967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 88664726710989936341006963692253472064448529891640559735649931563695679728163194276278049023549683762229522836507418924181370508594234157422513043487764505786720317540234292436478298047651351837097059545260878223803465354130606877683926135178365846118022292980414472086676463594856541539295622404316627643131249227855048627900326057478054243751833710180525153730872441278097480454051816819315608782731456789755980569290891229894720300139302240657285004889362948737143939005125355591326107882476484900591428646964786771033679643788269267433372203347370492564760505205664240656589269513514492316974136537710485684734330797082128856314554236549529107180041713738876840934812905657421421462844760612635890864319139751324443900151719117660795179744916564462704720111540789429850812974213886992175143163522705203179669614871973304091631643826151259145587597179000295755418339770464014210954027015101339783590697251690458233708044501212716998875593039866317041001392362197067012513897375009448040196329118109325222053543145645899280932256567905236413367478501610739157078371716228741840336950439766449789016344011474352082709603678060868760650535651689510112502844156086771211392618537186845414625281401977272594930371256691503539845278230539967916689600475981980583388180287359158278513008065438777477995378638264508217983629745649884073831510969235665705981607386395566829856302651886848411289408691084009163674718178183181629420769215874283733658378318629503177554129249068828919910912936634184332037215864616968614836226489392628993522659860116287431612887240945518275338527980569016319155385366724137800129450271002111662371423433269674256044138007272991720930368356621914435826654729919040488781396661310662423295474000021330461865020106464274222731978163812997721182373359810568628610107847447267101449390821862150443121957153958363378323952078539979887292717254886166847868000676614259164760002408595385231169572818626950468328199172329606097208451899613470184229752786080807539532172031880765054920946756663690798991815025567442630440782703741913853315888215273014257984569005229630506091625441340285696473164398814804100857166803914907806062489939099294588063175648521089389128353963647591481710512738083595591724975965932960911826627504882067019485508345789184078858918629368312763094476086493498719044171800076299900342280989209526430709796325870819180731656268057888731221047998925119832315979640002701128192529958102558637270652995579778087778219312148011894257751751411391559045776072053415489256956488398954510537833345018565143620088934109593055673899548407800888995364650708260123060183470242602871567092669401888681215946796018358504418941727608802478179531133849112200227489463866870166968578796886923484905439219291544495524604306659462160829361763924474680739548181680116420896614245932170684356887764831439119045999557464668982414024690176462580682416272097210615355034265077788151145751510397244995399147305953684636069697227318358882204296153980847078162499704918439311358099927064732758322975450992014017952116802777562928488102875328182858300189628433096397448606847590742134827000128337066727054345771381350022775604492055487799409152196122350345019822452872755705770568326907323773423013860154167113761216138153810577170856794106922809456598950627738114902634098133691812341920143745818769119641119102688134842984839516446721719576916299545597191394499792229924492149822218549939688968731253875139061158776552571400675272506595443467846933898923868903194645951682920163906547901307321842892226893376789976733742132560673460975725484717858482318409343581871173339953630103839076874814534374162602802996719409772815023967602070038525108492367424155513731364729275024466286377022711066020858470382292040276639082625508719859216820912408849891828341963199074972616413334113410216801082731505843247446642392024786397201978230420241258386319843873264306408591605178902391956179407334129677243036043197348491851662082916796592803267023345018804303801039156785867282166871831967648391706086084563805492275468661422959822570911638515858508291254699054664953470885102306612484346794339499660700577788611466523569438089825208333925650499630946551576825753921349752944317864185436128143638623393799651459074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [479958604479581744309408262,70457359891139638563532955323616924169,3060266366442401038075685769738,3773381483992360453135567295003,3119763659362643182769737044508,1938453072505124126963317885607733932200477,696982703574227489305465605738508566008351,30506011848043778176258150432543264,455783925748717205942374946,114097164836,696978715322273227601225813210044405649965,2535607095586705468456820970032,3723878398533908723922275439154,3723878398533908688737902826036,116242879029,3733780710070000138483015848503,3763492480676610742045980365369,115169989178,843985350698070795560546792405904435778109,84567298622,379621450313938518376616511,4090301387899555467252322341440,84566577730,85080734083956028483959120700346536516,77103986340849304360926141043612717639,25962752021863695313052498836361801,2535607095586705459660727423562,3109852876785534289533020738127,102821302904,696982703330828645146361929322973008728700,696979375635865440794415236090395400508030,31289353326164871647872,2292419178002394448254877134422637060821638,213351479155282403686396023352931914376,3763492480381300654491941311114,162184964378319173067663356096038965899,113021063820,4209121870120538982411681272469,3050424501787622185336264856214,305885979562621034839184025,113020539546,110873252507,10304662483201962970547870919430813,25962752060549764298607203038302878,295005647186089369313841823,20528274693986792055417305246896800,696982702843971547809695795325185538790075,571742174032912832430850755511723606807243,25962752021863695240977312612127487,461828554846790343225611008,30506011840789780320504639868670721,2941500285440398148687665566468,3723878399419406482655862362885,3179184781248341435964895007494,372366714822651027402134284,372367305118461386107785997,30506011840787714231125196656087828,5397335743342004957008384139956039195459457813,6277844113555383487283520811789460596654631808061200634671,305895129976429694563029809,1897361964405608532165961500783535518371785494582531644401393544819933362426712884,34831632655246777520950,3050424501049698372594478256952,111949288249,696981374102783355927101626065837685216059,83086648750900355681845256572353123133,3723878399124258614864468775747,70456386216624325530816945786311742279,9317956058027188911068416241286539404453251273538647954251,32470161148251430589261,30992789678531565876407676504609614,2047375332365407684828060050160025454383953,84415795448678549124518348053125010258,454574999821002989960434516,379620269776376397172642645,1747775316915505365225059051482657567085404,696982703330828660867710300640776039666530,116241961827,3723878398533872701733869458276,114096771943,3733767409819642805337719968617,696981374021574484519590694426090201551727,33649779844097590301555,35420667275173707649909,36601258895891119215479,20284846164662158320711406885868410,23909718829193849738108,305885979580635431469421439,34684040540910610682753,33059484033738884518787,32321614270791040504709,3783299521305050712447506158470,25962752021863695295038104890938247,3763492480381300700669818606472,680645826567375713745676341840716476748681,25962752079892577412450068075025290,37191554706249824998284,3793203037191682791817545257871,37486702611429177889681,470287197922664710911759251,459410703171527897864082325,25962752021863695313052498836493206,25962752021863695295038104085500823,30506011840789780536690616122512283,1125473186451626877995780006771354576774523099680019366,25962752094399687247816819125556136,28272977357810806364214551015722444842312118167202859046741102459207259050,28272896464803955968827160115550575967893557364968544424064813299919721387,3451292826878535194364097373567147279522646872391582572214449744090028,3451281304730214188693496979496241463071160774316615706887609482449837,28272896438478695536586222002957923402043685136183930649817742428009894830,28272896466454281953321263649833266028537315930901169885287236141533074351,28272977357811007354081708780174704683243025970364398872309699139727233968,28272896448350517554302796877491420847111162343716481727291734860160275377,231612120087267614149789966735593859116680449138916712500692008991549421261750,32470161148238543098807,85080409446555291025279223808734008248,32174472690159508329401,34535655962384952005562,29517817271173190390715,29517817253581004346300,360275537912893099765470141,442485446296811935570006974,442483380261475680100225983,324003335781555780356019136,355439244482743809409618881,423142632912737698656752578,2505817944724565500779637281731,372364058473490014717514692,1257898213499540007081870234565,1257898213499503969488221246406,1267801729533547841065361478599,30506011840789780194313689543513032,3783298311641415378067088446409,30911660032861337989466484223644619,35049271596843900279592537636475852,454574852247050402700891086,493256788495342665231176655,4090301396164705704361229620177,113023030226,104430277587,105504216020,105506575317,475112864947218479671546839,475123491568991181428036569,106580186074,479956833592163865285170140,107654583261,484794307758040261008233439,484794898125908214825685985,489619974782594029768020963,489630601404366731524510693,109799183334,109799904231,3451281305533781302510228947168914150430830372529660426487075653522408,3451281305533781302510228947168914149781793265212806972920763612369897,3451281305533781302510228947168914149376055941456945017062025849705450,3451281305533781302510228947168918138277077004106492501299834504844267,3451281305533781302510228947168914149376135169619459281399619393655788,3451281305533781302510228947168923455189060143769984116528075626222573,3451281305533781302510228947168914149376075748497573583146424235693038,3451281305533781302510228947168914149375521151359973732783269428040687,28272896454934745446046012739897292061494260588847305970216989077214827504,28272896454932736626371117078927534206477519370708146560547129669456991217,28272977357813015903995475573818778147758444699482295534408984748570416114,28272896454932736430163795535207744713018608434945940912811184922072454131,28272896454933941977023883244759521080448089967931963611587928884025201652,28272896464808977993506443235533763628407619609537856587660311742248883189,3451281305533781302510228947168914149375927195692859337513436340786166,28272950397866348753355680906803691128127771042530832365270419246574179319,28272896454932736430163795535207826389426651432779125296591721038020056056,30255578934535570723833,34682797512225863111674,4863988756925355005,36602663928806581244926,166173054073294370488600783904666096639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3468515900261635031550641401732218043030038907897714836931927588406589604834256580468038161208305411696225681016375719723310173895513564826742098793653594936474054574826716023655462277414589151570555740205607811405371804720142590594695348203509700640059318386311304842646550504789144846711326809552910852405737675496273322029595678871387873570502256863623970543513053573557032887740766439969152784817340248166818646365457389083904145116151189863910566921702574048911282045955987766134879368058206879879721668514043205433729942898102820018668696831669268280870891691988069438482701624796349307058374191015528590825170437918520664392953661867777600450508078752152425510168960044836340219645120499683100685842963287581668678682905635032248815070586322208112313184485698420588976595451909536433910642897501481750141913335690817542497849511633817035239170299205416323573974965179836438220971955279464526737355964938645101698720680432474207182561825786047647833408291146763332126481153331246646217786236278139662828867478938529140938783299453706512261916858131577330166100451179838542178455551584565357002998962614310705792228984622899414831426550337685765103638176799172880090637019123660753491629912209619830630212758722335749978237621879718979058532311379054076473682599246160892083310793695644253888225481837259521387618121941746503640768939199643025840505698449597700120278454527670387362637737810333504984295443291452133238436921222646103267982020577003135705252402700396926614163733298684375705881683268529009286725471063626808199091846666359549486364202652428651902683149325582012129900345665146281339355833476698492868943250147575757979402024186856776441387310556663203437877758261584213088852446715605688638543520493340297419742208425961485214242813600044894125676400489846718511708058904075430366855630680573772506267224952338916181157674310150395481843867901528643719893037264718089801732421120168330418808490326971762922038223334623065362776366998951064395786085638529282622460372554960687528294078597789832546341985922275208624428755795262558873518020284223195658539246481060642815530759563230859740484816276303273964878490221458115171199177410231231455673508851765080195337066636306698021672866383818035453479218476376157742988714851127174030421909366415756382120610804690626120297723500823417408773334463792905642582903523736390668527230216665460080440483320474771687778393161613078848360824395144635975548013404164853785620320436077407979156635498665287261358018586280357959662663409230706026434041779506333006764672267753645755194026769711596900414237551142999003419038097676056480117920190217421204351075329194094773387962312114148633512300804416846876599854662496530858115802953766333306897353874189389963645679498495620203655055705800515788866914847865891656326085033254229634533373529880882242987092707162201801268861763974521083589071632577547405241350211908707668216561656216709810832997227748074085543020037249242801758947280407101272287536460294124991039249127201169591193534496175333386051437971053513635180756121795398187278662294993445804269630210797826602457542404129393427857724655496219240081799014041539584892921671387624703518699958160706562397701414237843204911575930234208341573391040422491448386400112926474439014835883626919974966874735428995742939213189692003594287050986160716025522764497163259098515169648811952462606653770743528747698233597929719774874465555385255528979558337333265508403455142678320756539077958818807711219591783567528490996062523962628122363062100588382200542555988506886798604291713101793817025850015878861555337)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [231611788803449554239455139675585216727600068784778224528698158070185619067906,3723877189607998938343701517316,9817716331555491812103613364081671,295012731564541987458782216,295012731564574964215747593,295012731618624756815860749,2505892906980809614469024879630,28272896418725609636473870970047703265797721746471020449752627619394720784,231612120087262679042998012350674533038345162374070690027551610264369362867217,3819512132756706323,2416735833167861145145346495508,3763492480381300689674971223062,15543189201551150221590201534072441150246888490095051778966681963843432506419558487063,1897361964184752645777252168995606863105591216189803139957867936080474870903706651,28272896466455085422355365766384051766289816825772278324953965475912455197,295011698492852656843920415,460619628919076135833965600,1377629194593401295419422526826369738511396,35569592490168375710758,231611567785795254388503503396158561557002869585370020017756134385464997024808,3451292827481161492862493994131873503627593499375822808688152194028586,2436525944407211570107343934507,2060145019929785945975989376044,2456291877425353621063954338861,2179001772729533281170834887726,3109912123005168592740819735599,696981374102783355927101626065837685740592,277154422952952319775224271699651990580,2535592586705838537851002164277,83315049540807017343475764127626766108254620750906,83315049540807017343475755662341385107510759036002,15543189207887285298891234419967664350331623163474430945437038083219966858071058125925,309520579431865057763955815,696978715322273223973710376501422668944489,443691420259010822885676138,2535609509748563515426315703403,277153449228916991009379161167478527088,2416730997464582686614689027189,3842681951956134581177951196288,309518217960342649125508225,307092543226093552830649474,24989077562165678022353925388539014,10385831797359241744817104956593288,2387020430027524740010880668809,279289906678997778231399563,3060313513663706087305293993101,36306615475246240863379,33649959783549092664469,3451281306136775438849452973357605672077207963476602558711849385170071,37783490024808610927769,10304672454428764718536550725424282,299847992139194520522986651,658865095573719212305854200108931993080991,309522350535433726526887072,305890702469599640033039521,9898816217095866442381053704082596,3060328028448395935792596391078,1897366487754882841477251769568291431719560810917364672453076009649510173224441000,307100218566825491315856554,3109858921414632362678089487531,2047343430893508856518516177117276456228012,26043881727984345999176293940335793,19148892559436573398894741836928178,317309547632615659758158690172641915485339541842367671,2268127411667122595333709862072,593522905270037535316515603550956085777593,7847143503973658535388816043758082239705411682559988110526,357857391305911442713318601,2832520458062155433599218324683,26043881727981984815934859117728977,4282227697371994104678583400641466611057956082,5397335738024849575049956514012681388129654004,231610463506356724808035899463041242465404856328969367376339953504141343430082,28272761658490811133793444758672026668140241251094893035781215665637004739,3138925054501040514326453443418023682092333586416390870490,14006065884959771518190459811669526485491324381,421296978868407165610222591348738364443077452984328246089040762355,593514264314360662756158854400122837669364,340173938233898316504038367887517219259266271129077903648538503730609938109951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 102962661554692800439891905413127451988909992850271467898842127157698792222228313621036115069324563538524221726664588486468923413194207997001987725967205701915360069663114291193488779691101966129130752287294490995784650786427471810210686499322789934396843232812869719691216487528333382589691375220065500614579415239195646939674720212584323284029937986812071238459921764570693703666629817754078724273585811484150179861925523578901855621053962041066483237469794926794777564425821781196985413138395090931842390878350200308436099511043717964223072287133297392440882274648635669840605365999140440965881020589938359390536720097797428128068866538507349023150386394668523773171961257557948069856364922937300423997445798487672667416449586149557550994718257279345116588841417428864748260321240343232366549192983076065010225578932994311648760403435169563391221893472890068340208803778707616000081976141724803244736623405894008074900285462635532213309858825727678000067073177119334048682524874731555773478886706676966786665195041975779637804465828695079347007282562887438091532813096367626206916758264133912488020613331606806352646286417835312286300918158384049489771368370130416702442879767354873856184952455632609362800123596614438133280030420897216176522833487327315541075249241899923971949541835925372567606835466798867970641092349957327099106415532338187951184792819415654315668194419215996822314288974401559457422018306386433168507122225804739384264237467351191357416930335285432441256609649888109097627752448710602006764632352380512592524239691428544743895098975045022551949264106094686640256519556775169677565269898809071533633050042176524321179462880037716204232137596030600610492551007626792962671872724398101067005547774243141023258118287896811318645002980306078375223816353427212743588411355867069437669413755643286238821337658966826643071611432310833258927643256523704623935167501176285188105485309327986937889408338335542521835671237901877017856503949006174389505569523907563427594268141441895926986067109315193772670487986819296469030473640107104866770985116743460413316397302175447586717731307812162689158681801346989942428190396621478133206031475029073483605280516899588644144399759647496485330824897114956409332911993250868034297796465229624256892778297617649374614914712139721848805942634492815842826284257715846797849772660393325614511233399069665420108191565357846544704008673696647413809681096322807497497994361303045632426516555360150134682020915529692915515506410489863203112874038433178233712367651581649928234119530493318024579305984090475741314626060376841515595588415951857044563806524646936527939402813356922465990339891063075556266897062903309184317724611734530479371951131825881211198106685690079353193015262435830986552145234662621455062005651329662441857390341087116252117300605873402642195574671026174182917366513228328651265050240562891263527070584034555198293644393448441433354763704184331558079070421738673553175286683753963837822294874098331315526544287706638003152747101355149366787381631916026475944481857339460819227138860333091498981337975150937974715623949571942414194926701756)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [957903260386841246432690249253358284573450054390486546,51428197150765670558158035279942816858151873823502354265019943,265991427046904532900550193,1393964077190233026840677726772203355412019,1125473186273193690495435806302118689965776031868655161,9612937585880030404177053209725538007038655396531092526657,7871280267449522012933440070197977930347961438644809700955,117291216067217618419757989511375169434893341103712,2052667653387236356515124800078343146804838,84415795537766710180801705832625772204,1897365583129199131873311775492076597641098549839317762296877845572006576623949526,13738631220989491523634074472511866071485290202,309522645611320897482626780,231612009659332651336212120547086786109455097480936748065848759009051000411870,14317759062616260249318194542737426981751592741,706465419719306356700663246768853181505890800639121229,231611567812760138171535539578911154793325407894801616122511606736889574299563,231612009659327714822613716714921883779986369484633179159531760041041331197900,1897365583129212559190097782022318392650054146362480621461231494980729891806222312,31878856388623303710699,14318232740325989964080356417814697085817034734,231611567704900604645070357910788920156501167754769928958777380980922348705775,14318298074540438784279848495574699535410108402,295011108088942715088803829,14318319852611921724346345854828033685274466296,2535609513438380746313332135929,45677323562231731524274072920384882694458347558906,2535609509748491449034037270523,64486088666657395980890734647283187597991266323575943593138175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 452689229484934168983315189459070451373096842061570548302775435292672842597102889436211199951999003854802000361253380591381644198383434499833683977719352291919766475792430039243043303416790162321051152497869558733187241373007851964489467408972600387946691691295150162704586274354374876621419487475153513372753199920049123521913817756286063446336448496916268017017255036472932771736304340416034385122407228485460029448136093874448786516341963916909294296660773062904189912732191445220590559172910837101772509089962450833694245582006460351666882140698208021770982587945134620884312775257081662134565447138662546552025253776096550367556674365125460309042118318421019779439022989146468556305950747552716212316771870853246133138212811400367801688550188085629571848037073993973121491451973294132421422069065164773925866412050651428862758980309082795127355231485652920102284318135404992247893650313013167835056541531907333324479531394514321253892767732764710880543676865301414465745530925259381643645340636402031755203152608622148452810393673632664060277336000552561090742827701908805754488977807374998002566467898392905671937619351090689143613795268106141465387284852355883218713459845808658846144466915144327843213684197369426032023040864620518261734195915728751661125783110521727184353168668389585752207863818392736933671150057740952358589629992743587377827933073694811404664728901785289163873114309989567987561580707230294349455796967693698929849413822354237163832688946617342261007882711379660792329546644148878326077511872251082295736947400659538919579729929685542071868748335348488777761113693131155920788519412337568838991813766171282269938802192130110560364732186757407510379214319889973317479210930848102248815864063116763475331720358822024557266489533942456218550040789607479149928526359864608811074755267337376249117496913843065008098698110589913018678582381171670538361549322574916228593422993458988644350141119137695048336076707170410237018996014627560099197058897783406789346403663105942364827061601095128579436745906600264485248671628137337063570211923873464440411115110356532267031707245036349283050182964707851640680416432101846336293402345438997614971535139093626004638931889076229380752688500787633487710321647724246184580007143782568514730129257154861449391063888888155276426669868447827171484495528133957702911030674647757038066098317706135276500851217225217938263583983079573155713261533849110400121975258480735816264967274602497356894647245593392786416309098974252415575246289456848475079356084602654297982200577117187338389692182834011303269194388235011104575034531301544188190962587865609201416780933868858060507406896911748884750732119439116590328037826756543951140302371253847170841431436212039992884197535645900739747774339665029691489242574864603880058248501425044276630467764114737607462666731228251670606477402050871992439766568351211917282425980453941)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5397357526731373475494443725714463767805499405,295012731672674566862411790,3179170265873301733925773776916,231612009659327704979259983157021288165289812788279741312778225578381094656282,25475914766627096899847911732517149,295010370201160965587343646,15543189210600278656779560357355129366450545697963784084271239026451190123058804267295,631633201055779883844005971854961755232545,604413935096909969432821738572785043839290,24096770406033785638477357816879423,2387033729982698209565729757504,696978714185903634628921937929201616296257,20771574470294229302108401752348996,25962752096817538851017280992876873,696982703574217583366856150860193460918607,29518339723916216670544,2535592586705766480249178593622,15543218856994841242792523428658939237999328443204987893749952742382803328049240578392,555397985947615214664174516283795818289497,85080409585228759254296400410623383902,276876482834883922386098539,696978715322273238481558189741706977778029,35569087794527936715119,13955308070362652726132898336479600,309522645683378491520424305,3109856503562993133419739552114,10225193418219527299371861103900852836386578946086748232070,15543189210601493579842500522510749518152432830636468112357669076130051169725820410247,309518217924302857793477000,290167581445112009000786313,85080734113695610434880810926968805773,1897367392380431705264888995653057436745241212730524091620691354946056731759712656,1897367392380593473172414612538069688047944042100661136186065112849364805351348626,3060342538067312797528396536211,85080734113695610434880810926969330069,276876482852898333780482454,3050424501049752422387882269079,502932032605588156948683160,2270449032992933821782380903406934020233633,2535609511667114973284484848036,1897367392380418215412903302837475606820480156749628011264771106299318258434546087,305895130084535885419649449,25962752060549764298607203038566826,3050424501049698372593137064364,28272896438478695536577242536898162334514241696571721806944976378465851821,168167626213903181131345639724951935408,3050424501049698372587767830961,388084079850297963568535986,24989077562165678022353925388409267,28272896448352124590426770483183849744137713243938791681884821472746117556,1897361962638545761483956503721860520519584640838751065635674943906870000050215349,74445774203715787254945616538280204726,2535609513438380730910772795833,4327282089772413536474130110647077138121460557721512021107897733945789,696982703330798934589699265315005591984574,32617663014660034664895,2535607095586705468456820971968,231612120087265971860015986376425433919854553700368334585757133344390620617153,3723877189608053051911195859395,36602664199287515421125,85080895838114635599865756829499791815,127329805953953744085208491941435925984931532544533529114902313724580584789245921198053835,295010812923025336249752012,549939509884731427354822205739844720662991,3109856504005751019983640271322,90621264540162930462704832335277908382092863969772,3050435381382074904257051630061,3050464403865959064571037161966,6253324176131984180120802376292028316257200848959343401458,1897368296232607501105208173062701376883953309656781528917004936496118517111527935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 432074582388071054780368878405194688824137595698193365058581013542482380822362632056153548354163629564716690011485998578968747736571405787493320973996674982098222738003813339785043039250560939420153128890043606874541887715496520730271503485851471013635484069099384795228710224576415835292811785961577281044621645559908007377244096754778075836490489375372257715205329411740770416132414262401601289616472012977946450397090444621243434647826520871784645454699368861136218871500731888700289678353581447363713629508437825824227742292484044938397882858434108788506207215550648002927747526229679222911872575447620245409529349006282475389158583327134142608944977476639716686343522886668869911472537092627633169563337924862131404296813150927978695308536362899088157942485257340583700029966239914077734683877248519971472086910400523387945993062551850742194474675696954244207944057692795137818507632348023684273511217940372247094392396780973429869865748062772686693520338919655830870915047912631622334295614593772275564917619646348372919499223539437287632272322479904207921085531582379059083962610972512779816540339621018924656470454173146650605372720294892957239133165648859835322998163079371081182831665093535580854959164527758066391776027592898066044717854025264506165958000777088295948374954708970189977221858653543856800671450674134764812711204883312006759054786706684651305483733444062690069012576545936583037209884882693786772494621820573310209318623505188077427116655099189471647096327762721975089515655563758818335201695093534834618040345994259326935158521624724088617716278073938649518334004674174611910068374753881191468628586771306832952349362855158713711262148791973959674278401424468686276561208255336108225995538865276329798043374751222586875165283416960413698044145298831685708710227986724030088928902365088405065482779563349285767249592933346237091584719677191418584768265340358432259315084642998560836090078733598903932453201519565094091914320431769456521485831201798601184537665865620500955874709996412034329445231456687385682317657591025417758903489994771086864159031172129098380576386084350780605844660321256056860262818822094371685713908927074621488664069979038174574492343387401757786097083048018093933789796328974287210909661045921680265035998942509738580005008235190346600605332592014598868349701440612585960912725912656630345544875208730266068830641775141118879398161253450584308640509631203962994106403927925525294126432291923531977286931248142945416864211619497552829494790849497274124533970521727908768154606015701321874655487087676230325806410965196338955141759477857957251613419118235769911656110769505972835014297924182162676177384374054166937926969724101167529554164538006423564329617069613554045971938869356995798838306949465015348835380865773480067570662410381141755848964105130322894920621153202006292188149066398900173494881185377520347301109837504311342648917274617577985329199928635822560639137141704579043461041641471389023803336665232472137347230056178972856088968890705568893229117876397687716311552985582170970575271426565577761456796651920506605377869714018308936845468617121841696472474811041703243635909698792505209783349)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3060335274918953139165031373389,3451281296293102847443098693742467088512069105274102210980493170547312,44214974365898902536844484252674918008472383724147,20528215254729396253992505972136565,2535609513438380717724418382454,528232676876017020910547964086997822909143682213523502667588115079,1747775317402065267490605270938613531843214,4120019202840080170391631829647,3050406367162404153156858976912,24015403015424706445376282373134993,3050387024349290319090063022738,2535609512847994848568916417171,1938474340153056681988588876679491552418453,1897361963080163144824939880293001356476305245994634824812518315924305580343138966,231611567704907186061016662150561704827327522307766702814720519370215068244631,231612230582627133834300975399917229395318758444440882714219285888197362424475,25962742176372263129407868882033309,35049241881443712377145271124761246,275657520292902210743573151,84415795567531677508404396564602952353,85080490189924980418096507144166087330,2337443590648406740186889231011,295010370201167567222086308,74445774203715786664649797383481399975,383170293290662524400346080925110632539191517112375999,33797732162838648167108,357850307612056555664677574,3723878398533872664338930375368,37783490022612004641483,213351479115647768475856320331592932046,459410703171492704633395920,28272963877841088865384853454978098444182544510053322340515726314297072338,25962752021863400147132925269547744,231612230515166373654253508506070875268136166391169074326157028617203716430810,162184964348604985494857252019271506907,3723878398533602450560311925724,2535573241531037015198573435870,3723878398533872664346716019680,36602663981589582617570,299840317068524611945896931,307093871986212386994330597,25475914764209097524518883861437415,247857539806734889492552681,3882326258719940343936451812331,37635663736470386220013,299846662153929443692813294,270824768637645866464058351,37488324131594596031475,28272977357813015903995475573818778147758444729192856477258111346149399541,307089591747032948176329718,307098446184188333862722551,307104349916928658944433144,3549205980934085625,3927605124642085882,28272990837787755967017715523170532585928199159285382669847068138233895932,37340443892473248226301,28272963877840285200203294729006553593267548042742094504923890464676879358,231611567920606510274165222254115191888828367009924781034290413470366536014847]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 56186543206929132036816892409097208411182643135525353598629349135796235458411831878795533654970919736381275209269911860066377740108994588504579205355724309370101376280034010172631667828189165101151756156632178578774275799265678388383814039621720654425081660554708612220523055199444102540747676794008982018986975592377902977433176277136536402418406665732073454417109146474285772798206116924780996336930818785087897431555584279208902738305129938870198566992116755532732261391724375104224163877466083111030930334830037995635969599041546996205672487165199245460964381207863170817621531408070630142886804998155972682825519958460569900587432388083429275140907039523458472092872653925098443239902060700354976964918502237553830456685222054138276393782666720631213569960380772905859102611364890976571867302406961479448663632150191917940243725047851608366766215360883600644196225309337554333500917963871532619906273272978869175869844366129194268376106612276053246867813050514792188364226871927996384967788613328791787508705198647880312525920263332102019999402256496263139178983235251010527067360363562992332713406904042189209824647299818007666739660346257360333774283802650469761910077021161152281077597450212066880526368606978258656619928011756303597950733538912515114971081462881082275559595857542268938282041512664142383715955687467121873933584272414634052580035033639720431390491990810587046929411862988610575474971700397289440714416538622125005742263075556784551519729831301656084847340626727392717747088958391500987303741691520980257239977440723288719155257914456824788342845567556649226851893586461352599299373791618173689762207658614444683172724872786826941391826284265165378117946731961948551255128732726163819471639273503231083513110498954975167672785103878010439156885262485462427819459878083863557404548748197066056733644292256805678694153557293813142352954002556975689439874269968518602468451960329531919446001742631405010146052554391689839265110134701621913900233508091659287415612748929497281045948709737907246306585144732372552060664885490724727117237397327601741229841258635171210938116904814277981778169186729260759260290333817372459818580747841734019000006830140025167446663180261130817676400559007767026405973883473662152412171299998261203136507858548560682530609784353574145245331646482525917853795430163309994321636853221396506642096845579013487654377533528894607366544693862690287913941296406830011552258322191354606589427186134713170411047972437118731025335170821173619778192595517264981557648358096148999601046633512460065958155620576742912282238484605666462865419104682269483253847568880514457531777857619973237746540554320164812869629916879487996983319271502222210687781341796767284919450455896639976858468194935773853570457717613093433838517638282083322767275053264923067595279950521835241322210141045236630022967410995498992871244353328012934382547085357549378344460383372619153050267605969991756851949136973102641236207947010193582569288580034755900491763094938448664773827720606868886873656761644496207599610660401559770919248988528)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [276876482798848542256012288,276871021877967608932834305,2535609513881102575493447621634,309522645521233511772429315,459410703171527889005485062,454574999820965605759785991,1267801730861713414372449491976,3050430545678850495533756324873,231612230515209164205298208174120240831279605332578290123570655232912228588554,1267792054142494204109090364430,84415876746687694719104620514742606863,1897361963853428382856608242950208964484167903946127719847565613075072168760417296,10385831800987052239343518724267025,10385831800987052239343518724791314,9087618921352024811390322480585747,85080409585220290722954977637754510356,84415876746671973370733302711711669269,249923746626636680276808656936198347798,80427868191265308566993721445680716824,277154422972770233947747054236986678297,236630168396478300087043061359214992410,67131287827721168169719828957738572827,1747775317402065271117677877687680408787996,10170294133399294109292869080947827729677720605,231611567812679501417750233257231879199132287078514037482424872710900034804766,14317775398827192630992840816747663542198672415,1137445807864647083870656279453923267145172274601892896,1248192555934793988723529972610682611881254232887860257,127329806013242912277408662342498755202877211675247503768414769068420493076256151296777253,1677068371670753600593998911891938563759148,2228535090779325331316591238190,696978714916070380360382073191302124805168,85080896392752877563080789304779512884,3179184782133857213492353768501,691534862065506381993547226121776928300087,37488107697126567353403,37488324114002409987136,37488252056408372059202,461847149182795861154798660,3109912127876279968501304204358,28272896446707021694092762918508101711805831431558602510201976464786562119,204719610611981313057817560680578194504,35420847241015636302921,272040926085408733606452299,10304702164991035156725125017771084,3451289536472046850450409684193508388926662762066605805866019040762962,2505874764828293120124231490644,1897366487754788458622633918293331745940439051732645383713700892317631913292438614,430393531643407235837729880,305894244640800547561446490,85075865770821159674155958126072831071,25962752021863695295038106232691808,379621450422038109479050339,231611567556560008079819155210453086794236163289949561746396176417099334261869,231611567785795254388503503396158606169388283914067366041448734251775853304943,28272896454932736037829968373101631516284236169497423389644277240648670321,3050430545531222493145038888051,696982703249619783404944207696114732047488,3451289535869101855735775377073725640557061226864283533103506249456770,299849025319003227543575683,2535573241530982873046192790660,309522645611292308568743045,309522350535486500937538695,2436525943521749829174854392968,2505885649293406934004113480841,305892916078840100493892747,309522350283243135798516876,85080409416844729344488270072202435727,631635859755516942799583328910709858901136,383169560621908991149091840032848311675872798493056146,25962752096817538851017276697386131,3050424501787622185336264334485,3451289535869150934504102677815152401916835022996478448074964148919446,28272963877839682402235364201873899839143764887019315649330956085788384408,275666374730057602871631001,16771401888260292465008200579203912894803909791,32322569069099636366496,33059159596418252905634,37488252021223999970471,2387033729982662174168150744233,35421784130494945860784,22433835009961551174834,275668145167014355499392180,290175847388020042164214966,92816416381565961351031434622148400364758978829497,2971186667866800910915966475452,46773628005604124896119467856474943560161574460606,2535609513438380717723344641215,2535592584787088904016773520576,85080734143406172115689785660422921411,28272963877835463380648677762466523270017910307170134158163341240188247236,45676252935874829992570778231714462987175290150085,3050356800613450073411470662855,3050424501049698372592063323337,2505817944576991548189960871114,20528056748832210384516832245718223,309522350085040771729628369,74445774203719413442108641271005519058,25962752021863695240961919449341139,2535607095586705494845100039380,279811905220486822755186775288039218390,3842681952546502449131768650967,85080896392756504340539633194451148025,85080896392764966821276935598674091296,3723878398533368230394339827010,309522350535468914121022788,85080895838114635599865763428180499782,305895130102515090966093128,4278471909355921905637561998666,309522350535444721643167051,309522350535468915193945426,51428098921375019065187842685578375154722380769275880480808314,309522350427345129734839676,7061745375082159485,20528215263190548771623417768877440,231612120087274199985232719503180582536417818827360972424079254792247087963522,309522349724715414117588356,2525699946428766116524559080838,1897363773877858745038607316109992537391392692493512371662424933300484176511737223,291384329783294536016403852,25962752060549764298607201159257485,168167626213910435128985185269029707151,307093872184388361979370897,3783299521305032669462499663250,1897366487754855805828937429453047907097112097929923451102222023505019287855144340,3050406367162404153156858846625,8544983083797454552525459018080398767348470568581811932232771243712729204801719054196392307170759,231612230582627134437074291702224213846360567086989040654935822736610240208354,1897368297558578651841289344263958751051340036862690003715512274366089303916781042,151550166658177882818910834962390490612,127330109599732341538088794201164382334318512204211331998486661496112255235572499599039999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 161109200019559424172479697703782267196813704856387578931844554764670854616296294504757476891869183114487362594506992228815012588233148373642185053966376712182991765068886590663274309127101103388283751353430705345068064833500255334064933665718736283683056234877083008834695040346467019668745560990438898484812257636109576905956717840420015433898885555774353639645674816236675700545471014274265566941438331810853192668332776212482108851246129366451914349452323133766782464777183967385213366687889782387969359125787814930001219615039337588991226128906850856543207185863505500801934838636459751106230471692538124401258074663183952788516885798759001923463410533537156646611005687149468296813368461578389201889154001101888307041517556424197069203311851150674701475321553678168893964080538457833508879105456928780009779974147461680612225886974754398592789457123235929449679557988522497462517449474322075039994903052706587389430878398797814769356237532332984602528191689865362644789946400072243399616672494954237443624040266023557108015400344176886495592193482498505753117681990396124267687251910009842114965229332032457152231001289780722266242825734116328512596490414724073719461470620772168931061768154907608592045735778114211545420486154298053336243478605779950411740376838636969118113840449846402907117068656006185099315314149238557996160965830869470933361742240201694343392905765022458609595342797175670823838527672070067841999869608252189167224700226094556084397291743876438618772302288134391810613104381211865304342759478116968982432748790113996774992814083122404764119104046159326534439720468500985397509734686392976167638623968184538307395600838052776823860378456642624324145036157146147870095833532919105992498723932272239126904859349552902235718614593047150583135033135038578919028139805737277325267142868978074448308616968679087477891905007253574141225408031480353179108141039930257342028033665442208341395208851045278708129307966688022216973444347202832329882172025060609213971025922651766756022277780512972065262072736643094012737009323738686629054185392720147430195743742735453894024735012173394772462687886281398268316183850077521874690480456418103201204913411835193563486610308339443183303092284428466178408093834370272603509035405866710672345874897524048120085846937763215533914769952015945023508256726816255474501459070158938787460184816183268029364198395304467808177378737225415435892769945042810501174565193297180380291004575902493691801937501165593879545290087381154226644632001180746386820597757760562850256417095539331342197390365839814651280791313208779417900139018897251580866767250692490455913094611983339918867991594739112137462775179539794841634716724697880764640526610116730752102259311845605216170325870011208791978772836111127241079949484498364211286348031840525883876651155624714934155509455185701157167198622376158794054552024477804263070713973932809493706288472632970679409257371834381489384504234342471002178979609511332584668973218472536943992905958757907488915236590224709075266106813914830351009874446285823978600043637092628157377527567202381590983617364733835173626890354879599582085032609486739363245473417151374091010836050884945217298264121148292411578060578740495756481318069649934739905328661302644207744391107031809682267411776128327371827891459255432504847897444932858020366922575334561537354549682858659427359031851844833933994137505874)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3050406367162458202950262365748,3723878398533872686337485446711,309522645737417289002294840,15543189210600941440113360495295137230242786397298325086701536489863889818916867776059,3109815400085126236027799543356,102809329023408596409306574777260933027169826770237450495598330667639230980495489215355702365080657470,2535592586705838537842411216447,307088411101245885639859777,26043881727983903277318524911263435,231612120087265962619165939702858142409515513055347696344982299953718621085389,3050483746679072905235707633360,231612120087272553878147191485978636822522937801528632184713134221770093469393,3783299521305104727055732285139,127329805598198828085811476897132587145473690456066943366787296335370264903808450660802266,355546171882826614359959043768870305128056196794091046579058326023588844543707,362783177460158876573932230331913299368885570835693581831524425024083415146204,366401680248825007680918823613434796489300257856494849457757474524330700447453,358260048974326212690198988730011428191613049578842150633221841914168202993374,366401680248825007680918823613434796712546095375645002792246203289724594921183,351927669094160483252972450487348808230887347292439932287314005288735453716192,355546171882826614359959043768870305351302034313241199913547054788982739017441,370020183037491138787905416894956293609714944877296117083990524024577985748706,359164674671492745466945637050391802248470883814892314205291375523836129844963,70000300908838615441163081586514488235958368676688328721118753961875640035170563569812642493574094564,290413121686836254434200364701483357303640322584806011830781035144747226963685,1699015334068559594775969515610318519541704992066521332163194866554881735483068793338630184678,8544958607035963798970102732728850634349772748030961908868229526487829973468213946017505528192744,127329805598198828085811476897132685237160927464374596595166605237055553181320561851244265,1043085767460444799678967618741313970765927375239018362026679586229219203988303531862833438443,15543189159936380381568783800919535207470623129793537914128623516607147421499541921516,127329805598198828085811476897132685273083176654416553424363150021930130655143441994030829,842214023359763221785039460575321563358581803924694062893935954906161199566712824170836508916561142292209,127329805598198828085811476897133224780351749130499132653731793327731185298075202323947250,2387033736918908172859996249843,1043085767460444799678967618741315176190142920887141698906477292441127773551000298628667612919,56377825827973983313800,231612120087265971860015986376425433919849900591086703234135153061789587972009,1897366487754882772358627415410468246429939572431996995892232154318103490363105195,1897361963079758704481492899659513455587545578665522032049365577361538793188368300,3525799527258447132141183705014,15543226267687999671161875787042555874754064977362919309536447297621973062770232369151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3391939463861899650820505085978644064869731996141063985393751308393244982304904414018720742690637961143198609341279770580411292090745389293208379712982472091005326755288921304105260979111773142527207622458721118472569236104065814798585563222717617439701696602650278360029305970363847851929569032664090118112045504266350495491966306284181504053078814480624494186485276240530531545881343007664309316835263415321913785483258620552499056258531274497133869643445016725106309213565978223650480155733593822946233033923808520074501736930796916435702159580126859397993387765560238164466433160092838821779281460896158819460594383889171552938101478439069789759710467254439378115816861762616006134840568334884148397383671582407256808632139506023835359546852151788045352717159480300207354438130634864555941211138408733426319979154954094684342855382579361042848762288444816608494232872327410132031945849662156416408083910142255891784294293840861617228843639297191672766086870074645140633504529624522923355384368526429644711225647095701746251949108751965156673475915991232047824448294534961294389294235274295331911718253866365612668680754993835522471814588292263890618543963527347013887545801312612677543794725852084524465176621382317180780252461496351113634605110227869973205169889840898837444910140335524656004442275648549170024208557183065037827680688290241425979181480770443173464062158405543594625068696794779030595198054164696235336501828771287863839781294751578272314585696560867936193294653349427982492908546658756084832683507704433051600783031578415079817726273446327537031724225197689862200721268556484150815560006957455421642659017591744488369140654183323381164021098837677616406541434477868641066714183076168492487260043358661060242705534219094830333061545429966612381195484787789801125716014337528808554657159238258346362440713801873288020515706376035082420985183331372225442480239543126741074792799902793020939088382912014363127129215332577382191018966761146409158524958872177104406035967968880411951429410950725566049618515607584302017957013835366950152999123261853066424111032743449014188361158801323891564415861810170674783184038607801303368539717856589277029195328544476149295368112176490306476466701131241313345961930055172594407506011038589128765474600447934795807293901036978171436046179858307826532320497827961540398414086559125606049059240450124877044210850837708203762421076962057141687152724098028900317855316341984674000610745019285772588446105379493058206717970502945345153678293274352881549444999932059614558288374759386287183003566896848992183894596149527481125261781709824136828486615366058845223252244229370528226185199075606880041185454326403159646109994840850228162975934495941556274419544713773982100982338180348963214467643754534907445864979074095079435877837175091335626550262688552988151277250829419551582953490226666425986839443529683802992953023548331432495101378313555577106876516792725560674255843022166699245961006019544724827811050750967653871761054368254238534438372566160959662528614891760663375317216680987710507843664)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [231612120087265963422684010670223174613029732962890183333339681527816407457813,112906711133438861516108431621054600356096385884183,127329805598198828085811476897133053072012619047731728993050117636488798286845062926245912,31732093114755835895834,213351479115639299944514897552012353569,25962752021863400147132921242689571,309522350427382523064328229,10385831793732464285973217432346666,127329805598198828085811476897132145723894715815281749135612139541251498670701737595248687,277154422952952317414041030264829386803,18421700565165500312196900035183871742348697653,37193103907133142900791,696981374102704072153261735633763421200444,84416120086030929107583693624746057793,2387033727768998828933336571970,127329805598198828085811476897133053080990988668983582845629219308112141699172891524997188,3763492480381156550302202994757,127329805598198828085811476897132832413613033883558304775577379439322635745343082006028359,2535592584787088897419703754824,25317301363774532001852534943972803943480625630416293921508342163836249576850925494345,231612120087214952781407053282916370568370455097235718521505040552052600578122,231612120087274190945470616700433949458942519715415097012667849427133150502987,231612120087254444890782762227928089828751831509355304182280246468772967194700,231612120087264317918126689464181019643847175612385200597474047947953058848845,309522645737428272843038798,272037974948632716422619215,305890112173789270858408016,259946208121448173377921105,2535609513881066546688106078290,461828407164722774384025683,231611567785787025860988285876917338116415958013264606202147276989124582547540,3723877189607710707967549284437,231611567853201706891430527811388523044574590083294670635471826933821079527511,10385802025136883935279261779664985,10304672454427731124352693495111770,84415795537810231953011675853434986587,10142413171556249846133802480869468,231611567138677543127071616067284093842957643811101291141634047201952999350366,231611567138677543127071616067283959886039952246782010295732587182351804735584,71786750255154611560057517348058439777,15543189159936380381568783800919583103070281876281632322860641699636629211915162427490,10304662483201962970547867698045041,37635591797640520966258,10304662530350955433283740732039283,85080734133484513781951766325177393269,1307904426612338266212427943435717912448099757402377301639641784939899812545564288242508046457,35420342837857370808443,1267801731894731082500184088702,309522350427358332196888706,25962128096456822802554303682224260,10304583298561663710102259663937671,265991427100954327108984971,85080409486188720408187519901994623118,3723878398533872721526152503450,295011107998866309462499483,251482546468226288100483231,29856974723800339592255804840255648,3783299521305122776650426032291,127330231001710384187291297730851256988756802763195719370882619312863949273818148946026660,28272896379232495728288922011612483381918858898108171980950776211114041509,20121408169417104126361673997263015,2179031993956508213441542365352,231612120087272553878245369976547945037798794344191972235623091649037745496234,309522350535479910310224043,231612230582627134637966156958643200940169673034527134111766830513830860136622,309522350535468910897963184,4558181610442858674,37192959791947214528692,70000301104417943659733391307973438366905030301086611998002918244724801677714046761823367191432503477,3723878398533872699523302990006,153833931377792847520508659304428458485582438932668,10280480696136840216325720928761935152286949350486043387187445862100883913285790437178219021738186,209388625717680112727797495256625869972145621657402711594658951266855698942063117440360724,245252951014500257569193465950643167513,276877220794718876200476954,20284846164660682256897749648843035,309522645683385077314593082,28272990837787755721695707787911044507875275343314849981859049292621127995,28272990837787755721695707787911044512528384624946201603839331893653774658,2357267557714295065875093496132,309522645467177119419146565,379619974628471217819820358,2047347418577496177410013833326671870894408,3723878398533656460770491015497,197400175179536548943342957997673554250,29856974723799454148540266781778252,25385314061759374729549,3451281307944752408087928160265002772037442749260028542894149601304911,3723877190198438969444404994385,2535592584787088871020418605394,279289906697023172663288148,3723878399419406447471489753429,1742360043926778096590466979967491650855255,231612120087262679042997964458361647104397979519385404330529028536879207653724,304674690433802035743039850,2535573241236033231803560796523,127330109584904621514922413358582092745215714019740710785534699125149004944724617595953525,1897368297006344572763967772979580929955039344048629605109996499158777656880636401,127330231001710384186832922683123207200072787446783130531883338910018272133515628363358719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 525646117014460689374784648829770499970682386280897070871256501948163421183812764899774586815935281062597693971347363707613314877414490104332702329846171478703818235874891871772536672773076691280704915469813712735823154770351952841789641962846975970751677394252544178272244201383439602441994827872062660403484783611827102640422433508270497031234182978149927299900076777805217116051938684483620657237111073879135357297490504544544224722537846028070524779119978941914023851150808036983835103819076073955677459223052200716539364686991315438692142305632402007767642797955727951257831428483741967874950727857803910793231699032555011013509524532438324089741709308556560931243196090701780687608792621434595485041136121243787463658881551130898583646986039638584536880514626994069333044088311978339977749694205002335526271584245093448546660660540663002285822405143156718542893196383252162593457613833787750659955827041199358922674260189404598732392890989477119998249258529104173112139822904649648982566023925383908844730830378811621304397773274660548812986309434784149710586671604318656818409748521159655500881094510039533879008509818690448215277464879613700927579677580093664026393877353175353361151228066334733436516007628884055033976460976365886255262772890727198231581220615038062629530953749388390312357980600489412056361044199186312355860180805724073005976775541640020776429608106655458168261645505720660139845455119576055611781137205001779539495643234338518513388417744148145357663039880588501625239700393887172452081884551536056954898776726618605635931909797909610538878451952351024735911867168372833029849165085408889447933526766394813002708115459356019050552809590255893465585674502938605791099397647326113810526614229298535183697863731708081559300576498416468573252734150090623532916823475891791984547204248577332136049868804910224271711328603101897052243321449699079405662668382795590815481821620334191580249776018239641011199825801872664916429603714693486783170179244080715324955547850334434587046340369922735406187484364737686392187344309148335040627732213425073453556126698009418940925314974019387617685518149118518040532148269876984996010687104061475168529685501904288836095668728101828899876578645194062306125766515938552685500426853385046072867753089136348155179331391513275218675975977401389152737900362008697264403830911985446559072032828293766776133945656425082765868114044575341598324841059851755031117705455363791271064137135411164662345290092052126937861773976868372499148790038818625334421282664069758068960797431222303052098781375807923292328467103461332445036287066649263009061944774499737796807613886806860492128244742199236094882717521032137512438427561313777799061095783926031281178536501850272276785714109231736950122592594269435685671185605500357072119528491968294705870883883441180993390173830317966928995662703302562000705260143251611217165654650825726817693024854523261392134832205781821617694900900974738956127669576257901567968927385155671147157014776915463711497990093747816995371241542960918364414185644559706597162915810978101484555063122352715828941344978876435971263881464997373078108712774399077209851758933673582866632928173118259535093137517092259001973039557214144766442590141882189284480758431519284690604)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2505867516734332337680407634450,2535607091896852204368834634259,25962752021863252519130538968064595,231611567138677543127071616067284093842957643811101291141634047204153633219156,10304662507381364878620179015967342,46408252830416905764208795625849718115499338048128,250569781867939844448114086296733852301,84415795537810231953065727845861958286,1043085767460444799678967618741315377449822084948096835260380615580559888377475437470461141663,20771693316163154681712055216022176,1532004245303536911096035396985065398849038274141214193547525581834208003510257687543459029718,309522645737428285191496562,260551891181435958332511601257511134067,2060145019929785963570591343476,33832327020622881016240913838121845,2337507670653596796545680417657,28272896379233098526253859383213374009526361358249757116178294333782565759,2416735833167969238120587764609,3451281296293102847443098738403848511378703089154968084429793343284189,14318407026049481629844376046253218470037201887,34156647478486546852604745595626464,1897366488086328425802197325414372197600429722916810744072431249045663494895018978,207399332772078056033656130289823296417916853051554699107609440663650251351771404774384639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3029112199897525402520344124887233431603987108288423077691332991937339155995537361336967572801400965602308968270937689791693871824469766944374259718281467171622219569567832815310794650089592121329948136988212818346157930807747471018447108549507737456659234478976388141034950682126354723232578229633116598999755949845779766374869784870975685893251869952299089911905726281481474596154636156990231098746955626305731102475571122959361939967299290607794183795846895462652901428549503321891724158609583615509104826816472076982819077874625701782638339340472588971787481150330364655123150391074595070420364544367515228799130242745344702615765779243835124154142407113273777591320296149123569107977402838594372230315000669681129817294800980415170116651493975860617679209892953475565601883103579510068364714044868454855002016281535287824955651124958703355883029171243587899767117510503775040231302045768676396370682685925756332950260386214802366254897549966814016795626454945972612484089000819135077021688282949847880220610025742199202282065314702783851562400367040386600624428994287384698951421631917951368327355294780828315540220825443532747045581213736510498063407408027583868323868631094452320520162364821491208258005763452620026475575919593430287924978344510155421851543375521545081045994726743200708827479579379541988438440854168633745092280341719819186479178376772948948999141675238035623135930135423466869326221793497747831436256575040188385543819288885581136902351112759868322655808672776702300405494043476691229795494163640707938690251495194055951863846965000109918100450936181515150650792166956282444764405281598959991567673671095455908953159626265007095622689397091090135595832573920221847870996722537682127152517841450807307897406305619041242390915281348077244586522070009837211441770194654621793050557038843764567013962487795518841468705662715777572669709054072612074618476135928422197493867307607061179224452521068258042618890546812288832846942061680796422611978056398950682365846595451129966736726495303559148975150544233243280625345446712727633856762786900945481273906575263605083034067218845174470390809364415888866321773223319884925170345967954266841751676267285136060273526382975016709105255954305521917229513818547556122824434460997587398319615928759272291257381054942614772844619770814959787008332881126813155233772250505123200121303635650480082523395909412274071023311716032237077999282879982267680729364800734385978446475665703426637395354652903945659844592994721121789384932491312295999375108321311399547468989916386190285752610819840695479780799535946892647360187981295077441402416854681262274242856121768232787826865411879656288904642178925488095002600583975658871567839113577604823634258523915162808484035987049097993093430920044012239304527377050946238964422924417695419305939449881053091806880535720981985260370976190950117440186419370427155848)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [231612120087254444890782762227928089801521930183996255530611593640696215479455,30830530401702795198710924717499581,25962682755250377431154673724073150,3050435389646270299072333751493,3451281297096620918412290781458497551117739031398530455662030326310086,15543241089075974632234416031793523130207338063148191471607847628596831866889008293067,231612120087265963422684010670223174585799831637531134681671028699739655742668,1897366487754289646949530063955362893178937443048763842413537455951696271732876494,28272896385815518563633486081708011938761061603049266970709672167115564517,3109852876785516261938224768487,3050430545531222493149334382057,1897361958000046433297171987521262406569307870115708480369622544813847017335793130,15543189203358634741898542237271568222772511784811022008122277819473887576394772227563,231611567853200059779199552512291818969952162619465374972909091839219327804908,28272896379233098526259852271837062383744575687455976609997019891622716909,28272896466445241872372582878364590881969615810333847744082545553146095086,231611567853200054958385419735320992344065885595977567406300110490840821900783,231611567853200060984403085706534525626423731875337326864561337176313954280944,231612120087214952781407053282916370541140553771876669869836387723975848863217,28272896379233098526253864499628950349571287575498325719850645347424511474,28272896456572214528445345894505551159585808693462730445958369653040326131,231612120087274190945470616700433949431712618390056048360999196599056398788084,28272896379233098526253863403012007945735460885318154275292927561990907381,231612120087264317918126689464181019616617274287026151945805395119876307133942,231611567691359741415572354182692169838475767104963703742173671132677754824183,1043085767703293235309366886793558803657829692607560232429108028854948944229544050286210983416,24770925737836487439387515666963169295551595786885207360037055619423891950274652120569,23799591291723622903927784713551409842230392367359137599411149414554439807672047871482,24103133306133893071258950636492584671393268435961034399606745103576143602235361699323,23617466083077460803529085159786704944732666726197999519293792001141417530934059574780,2912634240064169548021730700456499610359248947706837082430586034244258601042585085,3001562564598428386107033216943171923590560295930049035612889458762335884606055934,3031205339443181332135467389105396028000997412004453020006990600268361645793879551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 58440353805318893668272815850284210234240896556384489670622905995921327590130437237691024523750419948166825759086724965650821550548616828832627307129684851418753196003752250437769824857176339813598262359596236974826839767850207510260599539819799227530595482326735292328804778047716819427985340795651350810663894560079233417782210971526619341615887724032817678405844848466769010556495393192305400065244686672198069216576094079684018886420840390678420008037016641685898996550753643937306028752762349477686230387832645592184367576276126072744108883347618233866150816293902407027551654635536790801383256216351086031505725735640249814327822211571726818433421181165542783473896297189707908759590960660791097683683373193229173234825402718854660535467178470837460127978409041043154849958395470708522793298627956706342766159532248340694470104382809260370785831472450048968427494519721308433930892820752630102494055716594091400595299199970472769282864194171659630218130145826883953050213089403437824857374232757764582455695172098753225549199440791582750418528667548724014129656256560893123647075413109705646074426177219477243046978094869052535315162349270478548975812695661811895213151145294720045780785938058337193374210636868267700897541112417506284041334841402702025783441926651118713399926497593922522948142158860888772279996461672228399799371624894090817248150340220214995739468562382068369774423670861847133258837788776375014211260918523213212144695040288118658905906589045845475622200932272038517415423182370992262002547494933474433682291002661052775113314852891789193102654861797516741479292803380099238420263176803124850448723800350753562730492326626828801849468974562053698300736661693519782293549854814596514376048991943085381868641798688297301959739100588983900880039196403731205704954914768972765506866541263488802896920205365186026700101226730845617391481054650920725697394866035924826292593151166296768509749956259281415417366790816537874497975489833966465184596660125847706267132945937202683098030235612096122013310829739882359014009007837934869093506803276484133571113846776911087939093519834243199735589735288155396078081977856914043145462032950823592579574509095750480082742794314593277098780875537075925785678968863732113490807017398559728508645582588282824582530373755153387634819140741416943969423287772022140784367739930516492645703946814109466713203749913338360117617575609151414720284011109457799397178235451575064305080722846435533442241326062256592373430450318501215767764465540386415031901856779933563615591861698980956391223902263683958192660569728887618384786010500481464427723143348865953722930122914769809834163110024967674337565593695003907101780914302437905688221077970738992797465445693813130187389902042485131244709982667552152898546326834446918931801252383183680391305992055184205837607707593173118765982736859161238376896604711072245664797947383643512589779463552775658106434288116647520542614582233385904070876573272751738269)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2942277014908922494050164872618723714769686063781241066824687175750284362230408704,28272896446699187184518109641441904370461168249640023872552405762455873028,15543189203358634741898542237271568222772511784813016012375232022496606678563203032581,1897361961533767527738527540074007584004229881406364566972682923256158428219811334,231612340943147422648256342074198636863006429800390298063364006566068331980296,231611567853180305488905172372763713437678497405447591883232736459360608167433,15543189203363162651469546385305098399578776271743145554324052655716468876163565987339,15543189207887063795890425860886951856586583034662990763736813249227376153113574483468,35418919665189675902478,1043085767703293235309366886793558803657775808137470554598884123682200312134968094096426673679,25962128096456822802554303413790227,2186386256367722370325093482482009052303539603883939464775108067346627451940906517,25962752094399687247816815367071254,231612230515220682737395616045646159378537674525601931902942122775092426417691,127329805627843412513350450048041846149637413648351145675184648294207464256323667844277788,1043085767703293235309366886793558803657841666690385643420309726601114276997988809567428027933,57121253253734368121437970001188155307624845374395606389723254100954549250564553707966550136869464367639382828574,2905223546352981311514622157415943584256639693281144667061033573085531582325827104,2942277014908922494050164872618723714769686088374149647553659999968063783810606625,2882991465219416601993296528294275505948811856225341678765457716956012261434959394,2934866321197734257543056329578167688667076812014329201192706144258123416866891299,2912634240064169548021730700456499610359248974958526212897130288128604095976023590,70000300925135898080496300331932333830676799090628884951120211058295872085887180981250344840986175016,290413121686842836854237744328181851925217395049267807108876723878697674712618,25317301363774973740583614328257283988044772851952005130632992672921033633999847663148,127329805627843412513350450048041846149638875328416216237830777172987582695405848990197293,127329805627843412513350450048041846149644356494844883913595316982203749668390330849469999,1307904426612367910796855482408868821241192353089802937549627044480762883257738760843869070897,127329805627843412513350450048041846149638875863710338211029340851160391321396290499094066,842214023359779519067678793794066980907569388179109637469113793149466488946050819870364548574586600400436,2905223546352981311514622157415943584256639705910352228796896292586509434788750901,15543189163555104066571099859380108172564320696827857471997612121597347564528172246583,231611567192600728073285517981352033802335272682128209301516155724015843714617,231611567192600728073285517981352033802333276568504656318719712531333279163963,127329805627843412513350450048041846149644356628633008258400085391335956873369486830478911,1043085767703293235309366886793558803657859633296727007719627864769921585975404034493491684928,231611567192600728073285517981352033802335272682128209301516155724016112346690,1043085767703293235309366886793558803657904535742950620502612054154452429333199683224984921668,1043085767703293235309366886793558803657907529629233147819489076003103273111126147463312811590,1532004245303536914714759081987381457309563345095550318651720073191448999301156790045747488328,28272896385815518563633486081708011938761386299866291054531214908610029130,231612120087272554480945207308818655491901983738425955760357940855355265230412,231612120114245665787156168383167497392171975438306251000911583367163737515599,287758586387105632583099984,1043085767703293235309366886793558803657829696261805018386611909097885656895026792403317827153,1043085767703293235309366886793558803657841668883396460882977886127782874514406659483943970386,84415795537810231953065727845861860947,3109834742898240070094595466941,25962603507745049944881226211927762,231611567462206777164829295550700880692867464768905572776067972523390724450003,1043085767703293235309366886793558803657859632565976178167799444708171828961809479727477401301,2387025271191850134064002115294,3050356800613450082207563687648,127330170293302979777861934671893157091947785380333602287984330641210137961073553968178919,1377629194755591236724185251129220162791149,2535607091896834189970325153527,3451291181372531146479085774063192990093595140314295443341234951661312,2179031993513732310275813943041,15543189163555104066571099859380108172563339197257746215144999761396166091017201788675,2535592586705766480248910161668,4576211408288327430,15543189159936380381568783800919556159923694344180555800876783564258289323110686500615,28272950397865545186241864174836018455441466137460171721677202631013934860,3451281304730214188693496979496241463071022125032215744296820780541709,28272896448349914633777127256033210072125738079233612088795898493631473422,421298987663595083635037765441027701218775692311082397492487104274,276876482906941517497280275,309522350535453520957974292,3723878399419406489252932527893,3451291182378338802447413538195748528608201049307155761599184202868503,696978715159895061379248536524209276233496,26043228021892487421968038851880732,10304583255039596334212659381970723,25962603507745050016952017342146341,127329805627843412513350450048041846149646915237943497499492614666920130254250129119749989,231611567192600728073285517981352256891466990481214316296133168525687384942550,309518217960325056939206615,15543241089075974632185044668139925588048019631018755606888245637532947536024280475609,3801447146244122587,164843014325508965640800897648511592415,3783299521305122719464814520289,231611567704882500680000321165836529332886368033614845853213581112607251605476,305892030851352330064144357,1383075031955436382873283209752802017388518,3451291182378338634828886522032556548344710003060381306301536676063207,1897366487754950246279026536264739743941707225610157249870530434636630348562147308,231611567758808976835999907708834317154636904953490366902858757285664284190701,3169280050826692269940902635503,1897361963853414871611456121718397309518707618347823913181618488171059700005054449,15543189197934966810666837005171061248925781608498930283099571481197211200785742800882,1897366487754896313221655776415502072671779725890005935719798428423029234552776692,1897361963080203601201794082859229188902754614698223645777047825334406928076351477,309522645683363088961087478,716788318031694613562157831682272087170407521607872964328374769807759051583814114226226236909401737537535]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 73778701669856697455061597793147131205391874954661569471638203219269503413738580264221256873111839966198679754720511540401017676635932214972980999457503794076106259816629330807509198982479685857236484548782062611056197202397825317015642327549360648072501129721582476848798419354553730967136292731444982831127177940976258068290744334006610481181673973328272658688956284230933736505343039620645148344478914660614664926213402103976128533747660827400315450260319124997248934899015617409192177778543920992490448403960580837485242412627687987724575099601962601743105275959978909309595692081338232341598492734373328374959677053340978853010709477420796857117164321847725119042409801042427612497751598268446300240897737156360737976675913532703011400658131766545726917745260371501011171740437983254158191297957103443683289209618180426740851099553660811336394104731028374725937773762218382044571076923234941083900631624643468525428460401895323531475447010221652982976636536701014492107685086666198714762117465052429096533247053182670445040169837154954825749825666334611254898945210979861062389786890164148410340397532972538488740155033423872024923475180545158270229286811287948510619589176310821558395834355836735641763793736939476703030885307196988407615040839162203911634668827480032116590529521622809020788615524659403335041985948787893803399295138116626393841105633207896677204296621190884832828846003508860995805679794351844754995649554086161928182363494726567607444172595863019936448540329277998989928060648526150715367762989317628180855042838592953894655651675623138953115655823176351215715382855091463117786458169551695510665425234334977982057355912198532119334243021872040954186580704110826868587556413603553555350963252223129952677038705931206673410396122532664350515228667606233767306290024543459884245527362103519959898980129791145209819559968270536086193234263148237636983668748390764260683354803117130370409146927238239780556975006643570725424836127488036536153670665157678578093235277458587181998663550467676903784518622777667998763953444581773457008222566904080542659999880009286845066590241483198407861794309403876604872605041287735755637394267631053928577342982184318779924552671615217105122763071166808439788134157121570530339804998552536221932234871882114389172322684597515210409724152363935592968629668762208375439390995783926418855053494674365912160403368428971177199715732584154063906856571935778078835654324683563536912240275175472026864300484390930293937376723127302500952873250596990896674556385382986756311308739593203785902122198040667771045493665491858796656828700939025355471671589482632584942064712809589384052801442260327412987365740729234101222396888498612853596887180243065614818317803433101102637512983848184849558226890722788699261999301701193052608913008092865737852664739598353847299082833317633096641359333933306423731853619375096692602385132623466091357901880537620343940014542357327616939162416405884506236729557836137876832173268258502140495646032910147817997790086331712514830924406561465742074335131258549245244476061762921833465124900454192540393519566544192109262134122239795733115253693902987425514992433133841806566019080965707124576884599953767148221776157345637475463756770231066954372668820585361426683090223092386813344219535670658789038287275853597488143778681939462749070)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535592584787124941598073858058,12549966921803050027306061890632912232094546976372771067395961695509707268824028921532609163077665,231612120087193560418643806635176134421263660583216187915038408327781870741651,6899547186747479862583362370441076341351731514785540083438368439087120396003353855154323591016042269958613147,15543189201553911324577487323381960528133265948945647478863442443168456197686137170079,8544987157869528667955221845068791698920173264904955959146471885918154746364868299968110453041313,3109815400085126236027799709860,231611567192600728073285517981352033802335272682128209301516155732814621288614,1897361958441785164376354963303235860908730553811994290598020347817267172794673319,1993708219876828221140271363427552373635698349400313566213450647557460004220053674,12549966921803050027306061890632912232094546976374233327345755593566701132152832401157455466178734,442485446296811936375318703,3451281303525231367781847846625955102910832075219379368470916384139441,1897361963853414889717228898981207514225352356856705729252182342932951212380629173,231611567758820498782644500201483737465584252631995776413599554133142499469496,2535609510633466722034417903802,15543241090885999022125406613917743795794012459296757889238535864997155530605098674364,1897361962638545753255027744421788105592229842445349440864252301315387721625086144,1897361962638437906882122602125903396832235029623833026322604591556256631503169730,851187219725428354996294591606086390721625105537834688676434517312574310143395324150681718138983338813641,3050424504739119251528302045431,1043085767703293235309366886793558803657922479692180387968251356631447305341924007968904915222,28272896385815518563633487543521919602110900831565321740836077953776331081,8544958609025378183654333536612833719565529397959269547218262999196653395696362397466033459800411,231611567839646030504938252676039091911142293226438293561698618626759487105403,1897361958441785164376354963303237688454935702300312769380297491156188492939110780,3723878398533314187198811384189,1897366487754936692251961716690057580237046266688389815581056102300523452722817505,14318407036684603828876869458523040495712250352,15543241093599876315845996506983617050770865022742137951534325650451206327155106490878,231612120087272552873614754394878880834926762561530087162306488335141530741247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 104685214063776868893554869498059457568593167530519893695539616569553607296183835513898825566857349388840275555183017455650393782929241484449236927139472198732630394064655717393748763675148042915147893254355854062861936361459695256607810675968272599579343165410326620896815432322718258096213420716708228225307498577484981509552254510378792149894055934876117011785729635636605127836639988874733392979411602299628705252412069613072677181837069547350910615752549659523498288574299923356727643986560398093640267966314419960859700040821701612420898825411152581693101120389117200559242455304347716482839293245951949717535517939742308763424895882411851726965811607684928730669132989967816552909222557539969365362013211399872596278634402355316656515454841411216599134138962386604666263141394611287835267535548407414903854416310714584567767388638384641521233475661737605091652438369473119174583310660266334820310866384287097697790322808971332068720687297259549157320956700149480320191614192294768300246028341551054187953641114189107099153873322243230759110272480187168886278733539306764471119245562380956510225750961280639294137876205025145826543912126790810311286240197966715494817123834507119529392434511096650197956230988783293358647073898762767733823065897025867968146196095903511924776252859537505368441934190142578550473558519757427614424841326721895963074928854928145571500708670653020142721435220893294451747991471867364082343276628372982457299996553992127453083085551073270741893769871290254797340436163756893401783404377053464282984890690378512300477573476855778254540587151167619429448868060500763318422037304526851597625650881186052834461587823904609014808265155522236615153960236660020042130933420019047146454809795984216147974755366466189531554542127516359197944367604966244245841683972797396154119727941670071541792484038376065673102561725713750764814327810174917585777541497990232374082491645103003914926549467887086820312246503015104845152598345902512441352999723554494213475799743904500051469634040002237855241046311868019839960851103090827449069324923773905043708695902661284524372199075805696432214858517010421871458245388659333526530173411381289626150673732523867979297757498596440742086856309898871833488188434511277134646063760908420187211460173090478633959119132795456219158048222960342854450326536584165607823967717116335146145852055903129787726350204849673855903819733980584481744690291633145382584136737291410193238833153950804593004103521506144462087554568647722965188463273066363871088180476758500513891178696680653144461308143531417430420131983500770986309361072441649229357688074977778682849397476041348652887868312850155671629649509899087280968617247161309742114072208420390179646508844320912880545452658433480967753569523554158704712133102485291489731837055279716206491709226311479739155710375217533033937154275133825039285026460490062423894047638645664828622216)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [127330109607143034034354040179950533211431587723256580121940794199620801932685958001437196,231611567192600728073285517981352256891471643347206067607077934142913332095520,28272896464800540833122345297368053211809361966074433542039396422419196684,1043085770860441473215590091349790367475746664853302790630819369092273005711051880314409298702,3090490889132687224192335733429844236821871686029298006381135544287676909086550803,18743095767405553096919518754417428,207399332772044584882860968577083670430062779203190847298036797450466894053741481987713836,1897361958441785164376354963303235860908730553815888572666670574507691889300319030,3763492480381408793662777600824,231611567192600728073285517981352033856789755904319219452159737866731714784058,36602790201126675032891,127329805902061697457568653161336646910711196268306602126184918425536181909115662555392833,127329806013228436499123843726654127185108592364454078084835348914771785321416685842836291,3050435387432661010227188247364,15543189210600941480579608569011819950853418718978268910205648868750947943101674531655,1715337483173640662478919193944225491804195500525484581216285090252447456654472701194559007561,1715391691406409329222914130609273495275766450245921492117486100825928811039647067332492110666,1897361962086190346188172438002295922549971454445352996981226477794771717522959179,15543189205172745262233973638020972044997760051725185968114886721220384081402611608396,15543189205173187297519528239911045405377126825589710922734838696446784256196257753933,15543189205173186974000168234103367869372945781354142839089105625959914482952934763342,1897361963411595222846269428341067978021910654080939297050484970164896945929169743,231611567192600728073285523970220858873114145027297272602900268177455573871440,231612340943153997234397172200537232358161982124998665050406691231997749078865,231612120087193560418643806635176134421257012009348110897473438425410069048147,1897361962086190324795809674755648182313851572899866351252066124652057412317981526,231611567192600728073285523970220858873116141303645575123679071353609034640215,127330231001705862163138754366437492061175097967062426810536635845835188756673476634323800,15543241089075312118458937117432253852903670411858162417729089513669504991324510595929,15543241089074870352817278613614321971524770933748826524643624018656398116160141241178,37486108081297681328987,36602447773617727253340,1897361962085961158666718856937770833989607911015640915379087319588330812459690845,231612341010568673443289662541584164798354074963636370729548824653526912183134,127329805953917554529317858674666341880280421238588263690111332131391295100064601759263583,231611567718387154974899329192789479399818873369828227016861311141270510349152,127329805872425254661412048216392639489860376605493067353507952245199260110060477934971745,127330109584890145073813774939431112823421448525635459045594550961855952798390247574448994,231612340970128753442563702849583642167824628953180654095737965931871496809315,1897368297558578633731901054496250229983496847020284262633805878713506243300797284,1897368297558578633731901054496250229983496847020284262633805878713506243300797285,127329805902061697567996594709985667509666193760105044947671504309855297231531598043655014,1897361963411446943139600099822197309438932046112234292756160997016250876072799079,1897361963411595265630191436763394266272629910868258855857732355347325628126833514,127330231001705861058576259439942204353770156255061767833941109534408220672098060546845548,15543226269498576699605201044877050092945040753273396258267550467855748523185287441262,15543189200649285573469668648654493575979318209349583189580104985494875080902101150575,1043085770860485937377967446491035609436936024595242095874251447399106787097715511996690967409,10385792173606578073745673296325492,15543189204263702177796154196993998516607225465816999309702359873114527792758256544630,15543226269498576793918934226134495092166030916489824543376830582316758457299917319031,15543241089074207650323823957171785729296511215775206530820608188505697161719441238905,127329805627843412513350450048041846149646549773309401916822760516900931315076854155094908,26043683637025878683025845081222013,15543226267687227053051427403266516224364683761812415411390299103644472081457764871041,3793066179109021519387406778209466877586562468988983694368990641718733507488639223477778227959897472374437120207763942275,1897361958441785164376354963303235860908730551157432967341385083432332068081609622,231611567192600728073285517981352033802333278516091354498363352870961235864472,28272896385815518563633486081708011938761386458322616083059890095697931165,15543226267687227147430986792981609978204917752491285663831358353450253862788087655330,25962128096456822802563099506813860,1897367392932881406314652168892337097653836478431490229110070675839656941405055966,696965421338087839006106409514704732924895,549939509884731430982042440486895825726432,1043085769706700175001577530135948151106259481917851873393332760637355900158915020126642220002,1897367392379986813482306810603683273553217555360744404247641008133904592391875575,1897367392822453464766003148293381003857404071192272020082635721960471258008103935]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 563612409464319541600675996455918881351174060533592655873495769759632989024336608690134236967620203839802668139261511037189967122363508259881498692630751831913813485970493760265598186364739160474587902194106852921772894059847891168796001891796627523918329595744570124724074085778250973112524472632037123036674658526192949245085998469169531545546151306244884228418543678190396573208654498881146691123791498838282742952328314734798832775775929626315682922425110966323659638785095507604161614194489068685569186846347577808194024378164260276178072374869648606792346765922523976708678758910399047298680872856351108610956768629446771981690521113051723531580199434031513281158549577264705602646799004940000029615663270388496951765342588087943718875269189145496199307095821496085878531687282434766312723336602482780732857598265771680543764735900214249944184160311197319960679624092592636279595137356863341769300274507705565423891856348951876596891870202689389666880334103565359261387132613008701399643157941670035968581891805145518088029078338274596033111754334613142036042987773279805318395172381676802226199581257791565792014696032025721516633489212509824403081783612828506205885994439832969959188279345078135865973615917264591448630376737993060704112895121227183232321522686207210978957257167871562759376629455292555409199112369428974734490374694112515574996143944988405321120918482773168101757580208576862575115277336182868698392307740956301524646487900155354870643330372574975655660218664776154036110551858875979208070414844000403959409713943671695270853279028105518654613135082529930868030218548208974220968316989550182719337393173423211486216192169220488281464227473697157216126797728480770938790815580096873243448352904293993243553197670097288673139615233112979552490075613409379803610854800668929001951086395341547596055261081985780331913153797000801825239646538602125197825402024554797066391714439092416127491990521487008636008647212475620619601291618557655019736405026498470991887015931709280501102425323744793918440628885632814826026575975143449491482759158714681709567653180940966033702581495783086416803226986662896140789397938630454478341339562148929840191713793047067130138353951082726395418110972306087898668455516006930319124857295119091223109826343510517173620906403306940892448663209755120234948177831617548998189919647104089714417352213440544771107124945995507904569477610457696125564051044878568367069493009038665423175092908461416093966915975397848935617437725769410752377837204583046818514718946753270358561130336177902333378168301046406343690708193745375981469544770705991036851969913169991949531538808432477464543083975267534646171644830276721610873174228747505605302763987914717736051953676807789833001099923764039303243851043939645160035254383375054806207991124419195858977099268518140166581222988297236280973228117561370189347811461391350230721678946449874669611707341363139927380438864134129043627854529723425866537848459070386348357133230880673049149117211962108302327010575011849711505821502338338797787912274408691411019480475253546109839467680576005645959529)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [372367600248352166950612117,438394519944272678933171153918058053577216089345946270309306545846971045165636283773695075722745233312178611222391967,28272977357804578743611377635653067731160187056018872488788069428740730025,3723878399419406489252932529322,1043089252365892890731843846567914300131093669471734793025200769876857767755888540505414282421,127329805909486867499275807106661937055514275850663968372422891121476725562622666165169334,15543241089074207690763743957897745421297033846297339190388500199404282821426474364098,3451281297096620918412290781458497551118055951302585206627535072243150,231612230515135109067664405591269930853664251876128772940511774592109690990046,127330170293263171387777494159076338703957673595957249825852923882786397099171199811825149,8544958609025378183654333536612833719564940778977928159270718439360768680443275186475249682394623]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 15508998582960449556179913156162314316265231440361930814495358622246277953573436987488229459799787159469306199097218305914220973177414549241442275660371040414472490378904001813586276613269898592247401686770534650445364093672769134550505777127145375835389708418667719276618078099267987779411761197094593044082760621815089486830210097943877571491466777085695778425444375318732418243799343987859150038910690650398219356825232549063181586667805667051349199878215794170594873873448760489918919287852478185718413703535237039709182643421054585076605093551921298553480976710689252021734111703030687708226582738503600381185772623870028753222054611009928047092529327537494269270462850134317574211190213047855486874662684045491060239844001574714907287657973966359046360429745094880560140358014169322266472432889571327324569250739828312316475352172188920117741814643966153071463653698483267691954245326708882647603747121712891699440247652976189752881820921702865927542530571766951311109716676329826966822554567599070327868940094239611396756425264845928280826663417430938732216706627643685627926446964328129024911951232535143995561869387134903872424855826731493567848043473190450776032917003125644424705854399388824059620560224793780221919096720781208060894944292769906302859457807459287273627113442223945711789317721327846853944119718050860146903851627738739692729072549599559490612752714855791256885362306183123694099637102860743890062420316254335390834395400198907019368191117194695926166536681724578137142480623676499304941107927078754337047451190828053477047982114032383350636997863099451816302825834107597660867277891808948651746844125150456998887153815762013709799328283110807691110925837159843146971138118847921388811176350688170624045039525330034873511234241026842503455905202831003907674107697151482886846097581058997444775025482851748775599719069719705680742967582728798325772394253352954660967550132140216190865786973891668105078824249077836980098432518398284514178531265229236498282148798913968339362700035324650918933090244829277292789499279141049457470305659057010242356509305816821099222833281773344966708938164901354692889861847646784636904553890431855174742396592573692307320290289421808896810773156798157452709352351701716616465899719479699555559876476066646713538590705874359819104386536704694209608983379455621579031611315123951980913389443453466088651733490286212883759306245234549700004351083174968748631739607585942717988318945702289207611330835807916499922851692997618387458679186298750315942238132303786523857122808080821628404592236343195972450332095830564858168921197191701266338747195741985927637906687472788369548255038776307542144456022765186024460611771115957225634605293281110153783667489358523600706424093304989886214244407714259338199884294808434319204147480318486572876233510164473102223412169278711976007126471358404722373422617014569596904275870319202404344102956920)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3451281297096620918412290781458497551118283732269813716598116511100664,3451292826877186562369540401508863676876894930477183909926162194739087,28272896385815518563633486081708011938761385982946386999780258202642263953,28272896385815518563633486081708011938761386339480372311663383705382006712,103082735364008462314237821786454519675987674984799442318226259105529884625578639543770912909434007494,2582555272497271742555687353098256319421440169460333611894711670251130283391931710735680117922368883137935658955503022032,231611567192600728073285517981352033802333277542169263271454699960123033366522,62082549477777359641357751911253421969352159080057527100500858495526682692204634368504563670701976994639342710783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 186104563548813896324868266525407602286021662839592365025095596604672802728132946449714295310879870128893713520184157554327213761230752261474623176420243531070659649755342811951111814562326263367603430040876142044948002952492877299238238768443534780482311525191024855537254398255868459236484553703629835507965491565809926634470095109551801998329842787075901184502407916120200984631639908322463295613771322761550771354041947437655856646118158873969034965007379528601485113915361071402686225557767272492266068264912646819132397405143054112288614945804608091048696226078296597967791274457654221333752211942591893028516831961048879911639661396672103067864049221046853532924932996158078207395451681565939480739575609522747700990167053574859267378855368696207888630569451238959230704317576134611557646189003510468929566022746126861840964152837813364499964488985498097159501793010605882584825594475760467002047844203619970291329609496839796483973843435736249047827131155741941952030046390589644365570307674021087642177212202320481346829971957235801320313461421470968408897142757611000293037805363610840460163306894650312232739306308820578758844306647764237222174930777025407226656518737700276170120581429623189155758245188022904034633857559630708427312620199920524429929459036560564578894161415468137199859022402747784291713291681135805157550228475711663921844342746021969294126633180235466339167649595643015759237841544131624175815388218444346126802237376943689175767727854815868107496805263368031553115085506752532189415542074151766887858478708522675723970547075045379506209627077602579464872994755714333022240353612850930377601505601808592317779033331640485468513519546348635676599182853897570742996427190015175132768312951799362674725438455675947694733011586885854321513387195683475887940589289426562278543164444232521221862945589077813615590622396836019627976897525032700032131492954882052477865634007515260572888382522444180395685762833565883411570558479035511734550829908352411136221094150382735705003793312510758861579192841682088338257970745578862999084328461315728113512705280156213992775568385270454229188142174614636351326572291012320108566527628654021524748563176677730129646117892211148880324917479419766256894856289463195778986005554743714540524374189547032468182726913592696304616984766111844600151284153253480814208523280944299878898950169445734818375991582750196684373204267713510151267817847499013521637405794892010907066258894371009533717618622311935634659363741632236160090045364611951698010822261463570426876839292789584741740219785260746428130735877262905203236240916653944008764397764295502753399075692429511151769698321315817835959531402356828909271037614385287602917294630605676125814805488728349524978526769741531835571427290800701324264913)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421298986461989858204625339533508001845427127856265924763431448673]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 98 s16 12288 (Replay.Compact.unpack 98 12288 1339336549852757051522919932300979372746520431754234900649759893128635799783036365038956522330677713229852810377374459053909104600452655684395661652641772147181389427243227330158219540221211068762011504557040145122019122503999920481374980412394812858614843829771240328806863073010989439793311454016126107676064093724202218259878099335152691133782710568678495136600795423661418283244776486630805002939918928980772777058071880360945941157892424643851736623308751906997842566561340962186007847968478774983877135865553913267440)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481551798289781047272851931653112744942149566464 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12385
  rw [show get s17 12385 = 116244402085899461818724117706481551798289781047272851931653112744942149566464 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have bit15 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h15.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461818724117706481551798289781047272851931653112744942149566464 : Nat).testBit i → i=31 ∨ i=41 ∨ i=53 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=142 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481551798289781047272851931653112744942149566464 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481551798289781047272851931653112744942149566464 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481551798289781047272851931653112744942149566464 : Nat).testBit i.val → i.val=31 ∨ i.val=41 ∨ i.val=53 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=142 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
