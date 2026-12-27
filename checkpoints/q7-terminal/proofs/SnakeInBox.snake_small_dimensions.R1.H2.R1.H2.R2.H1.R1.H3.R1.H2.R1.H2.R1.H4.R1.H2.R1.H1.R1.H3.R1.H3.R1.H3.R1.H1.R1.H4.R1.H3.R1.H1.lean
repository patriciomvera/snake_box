import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 11545476112387)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 108311090339971))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))))) (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 79791760605864921497911300))) (.fork (leaf 92918464454789) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 24740957888517)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 88520417992841))) (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171)))))) (.fork (.fork (.fork (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892))))) (.fork (.fork (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (leaf 47830836387863) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307817394327)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (leaf 120409073901723) (.fork (leaf 8043492070650799079562) (leaf 51129237020685)))) (.fork (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736230924))) (.fork (leaf 1302559) (.fork (leaf 34636696870935) (leaf 86441664369572614550798358)))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843072142))) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673)))) (.fork (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 8265006124671490523280)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 125905424130211) (.fork (leaf 125905424130181) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (leaf 8412526040113757855906) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (leaf 100617059360931) (.fork (leaf 127005875364007) (leaf 101716168335525)))))) (.fork (.fork (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128105521160359))) (.fork (leaf 101716705222821) (.fork (leaf 101716168319113) (leaf 6789194545579406164104)))) (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (leaf 58826892337187) (.fork (leaf 102816082665643) (leaf 102816082649251))) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403915789))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 131404458762415)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715618958))) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605713))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 62126769446929)))) (.fork (.fork (leaf 97318524526761) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (leaf 132503030849681) (.fork (leaf 132503030800529) (leaf 8855301943827497320592)))))) (.fork (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 29140480991253))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (leaf 1499191) (.fork (leaf 105015777091751) (leaf 135802102669463)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 136901614182553))) (.fork (leaf 9150449853405299277976) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))) (.fork (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (leaf 9224227823600260169882) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 33538661785629) (leaf 68723570810925)))))) (.fork (.fork (.fork (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 1564735))) (.fork (leaf 35738356146207) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (leaf 105015911243935) (.fork (leaf 105015642808479) (leaf 96716463925156082222497824))) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381)))) (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745223))) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 119310502125765)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119310502125705))) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 51132458688581))) (.fork (leaf 42336231399437) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (leaf 130305886871693) (.fork (leaf 61028197556295) (leaf 1712209)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 123709085556937) (leaf 132506252353741))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132506252353681)))) (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 1744981)))) (.fork (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785989) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 51133398294557)))))) (.fork (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)))) (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 53332690001951) (leaf 123710025195679))) (.fork (leaf 123710025162911) (.fork (leaf 9371954918371161194702) (leaf 9371954918371161129118)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005126304))) (.fork (leaf 9445746396616225063072) (.fork (leaf 1859683) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 1876069))) (.fork (leaf 59930430971973) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 130307497681061))) (.fork (leaf 130307766132901) (.fork (leaf 134706081079461) (leaf 130307497435301)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))))) (.fork (.fork (.fork (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941)))) (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125)))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 132507057627309))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090855) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 9372026984762097385646) (leaf 1974385))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 136905775538359) (.fork (leaf 135805995376823) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238745) (leaf 9445854497302812360920))) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 68727732068459))) (.fork (leaf 68727732068443) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (leaf 9445872510601273245884) (.fork (leaf 70926889590897) (leaf 70926889590881)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 3195139))) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3178761) (.fork (leaf 3211529) (leaf 3326217))) (.fork (leaf 3457297) (.fork (leaf 3408153) (leaf 3424537)))))) (.fork (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3440925) (leaf 3490077))) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3326247)))) (.fork (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3359023))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3350935))) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (leaf 3547567) (.fork (leaf 3342661) (leaf 3162439)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))) (.fork (leaf 3342663) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3424599))))) (.fork (.fork (.fork (leaf 3318163) (.fork (leaf 3490145) (leaf 3514795))) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (leaf 3178857) (.fork (leaf 3309929) (leaf 3211631))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3383707) (leaf 67))) (.fork (leaf 195) (.fork (leaf 1138823) (leaf 9664782352)))) (.fork (.fork (leaf 10200743943) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (leaf 16107233392) (.fork (leaf 17046683655) (leaf 17046757502)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (leaf 83572547584016) (.fork (leaf 92368640737296) (leaf 123154966773776)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 139647641436176))) (.fork (leaf 92369177608216) (.fork (leaf 10201194520) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (leaf 139648178307096) (.fork (leaf 123155906297886) (leaf 131951999451166)))) (.fork (.fork (leaf 136350046027806) (.fork (leaf 139648580960286) (leaf 95668786282536))) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 139649654702126)))) (.fork (.fork (leaf 15033172047) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (leaf 139654083887216) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.sepC 42 (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,46182978195470,81369497767951,362878838411281,433247582588946,433251877556243,332092513292309,340888606314518,464033908625431,464034445496344,464035519238169,376077273894938,499224186818587,19596021788,23354118173,27649085470,57720213536,62015180833,53959954466,62015639587,57718050852,195732667797543,230917039886376,230921334984745,230917037920298,459649822396459,477242008440876,442056560644142,477242006474799,512426378563632,398961164933269543421546546,58794086451,55033827380,63089512501,63086891062,34536232497912903700536,204529834561593,169343313154106,459650896138299,521224621297724,486039175204925,521223547293758,521227842523199,521223545458752,29798928450,490440443531331,208932176760900,204533591281733,490441517404230,486042933760071,486042931925064,490440978436169,244119231500362,525629111111755,543221297156172,239722258862157,244120305373262,552018464051279,521231599505488,31947657297,33021399122,31408623699,33021464660,31947067477,31946543190,31945494615,33020809304,33020285017,33019236442,26577834075,26576785500,22281818205,66311589982,67385331807,65774129248,65773604961,65772556386,67385397347,66311000164,66310475877,66309427302,67384741991,67384217704,67383169129,60941766762,60940718187,56645750892,302267762492004626020765805,274910391472238,266113224183919,266113223659632,266113222611057,274909317206130,274909316681843,274909315633268,257312835670133,257312834621558,257308539654263,556419732115576,547622564827257,547622564302970,556418657849467,556418657325180,538822176313469,266113761120382,266113760596095,547623101763712,547623101239425,547623100190850,543220758712451,543216463745156,274910928015493,274910927491206,556420268658823,556420268134536,556420267085961,552017925607562,552013630640267,25962752060549764190503218990452877,3723878398533908715133967536271,295012731564574974149791889,3367337155829698736959615799442,311907879299243541086212245,23909610725211147210902,2416152728,10469216409,36780085403,38390698141,40538181791,44833149089,37853958307,38390829221,41612054695,45907021993,116561923903658,116561923379371,411266478346412,402469311058093,402469310533806,411265404080303,411265403556016,391704363136410020340699313,31289353326164871090354,33650536567599693697203,394124871286943072905269428,33945864629959086248117,191337842970806,200133935993015,186939257491640,472847183614137,481643276636346,468448598134971,481643813507260,472846644646077,481642737668286,508035851194559,516831944216768,503637265715393,25962752060549764190503219527389379,25962752079892577304348280902127813,25962752079897299832976133247766727,101210296521,2079965361398734984301899256013,111947714766,658865096222756303902982649870322852565203,114094936276,473913975381508598435877077,494455678061052546466844887,2297839181240535331792960917720,295012731600610359648587994,2476152119350389026210031046877,113021456606,116241895647,116243075296,301056917940763964056211682,24989077512599129068293972283920611,2416744296976998214624686018789,291385511383846930658562281,20771653705709708026163038458679532,85080409585223917500413821525277937901,278084965896596592349352175,291386101679666085457367281,113023684852,28042366043830084112630,229723062631056051436032247,301057360662582140735721723,3773395991840173693419877044477,478750269027835068952154366,3819501137640591616,3773396000105323967912179667201,696981373615926277934134157719443315626242,37783490022612003590405,162185370026511246986551563982979010823,113022505224,37783417958417406103818,67797605706495997883648211980384342287,301055294375075096216506643,27009186215327559356692,309521760077484981921517845,111948763415,301056475002715806500065561,37192671763905632932123,111950074140,4129922732009881355041239863581,102284038430,2535602259293131203978389131552,193449531919818659144962338,2357267556681259363553881133347,1881880445346907620353327534372,101211345189,2515715411848028972333639930153,2218609806404935159401411449132,2377066125382031045289468236080,297430878405763610013012273,302259054439693164347756852,2535592586705838537842948084022,2436495720376259463441191571767,36749283289814641971515,302259202175839138057359677,309521760131528172617109823,696981374102783336584288512231770889916737,3763492480381408740881655828802,302266581756288516842918211,307104350853677382780358981,33650104160455031427399,4159629665732441675994727584074,3179170265135377921183987667275,4120019211105230444888229417292,301058836456188620449812814,2357267557714295065874019062095,24989077542822864908519858592584016,70456386216624323759461067773664432468,23041728506159402222755218484400469,372358007887384040822149464,43204940494870398008804077117526118746,2535602259293131199580342620507,115170382172,297423351269384840449134943,3050356800613450082208637423970,1938453072505124126963317885601132298506596,30506011840789780536677421177147750,4129908215306549972306515071335,479948568225676996370370921,301058541254246842370396524,479958604479581744309408110,70457359891139638563532955323616924017,110873776498,696975387951878086046353748768250269405555,309520579431803470082249076,115168022901,116242682230,3773381483992360453135567294839,504130922225378620865122681,1938453072505124126963317885607733932200314,30830530399284500837764636974944636,302259497341767518455140733,301058836672297609680687486,114097164671,115168153984,253228318989209752806616308309103350151,27585315141253940271372237661835657,3723878398533908688737902825868,115169989005,3773381488715303467134850044303,28558900509164714133691707108659600,25962752060549764298616000473764244,3763492480381408725488492253589,213351479155282403686396023352931914141,25962752021863695313034906650448286,30506011840789780536712618435154335,111947452832,3723985993964926174641589588385,162184964378319173067663356096038965666,257527470516024240295743907,114094018980,309522350517430315079471525,3179136414621700494063458062760,110873252265,305885979634683029876969900,109799772589,2535602258997712979467032629678,249922448552422044946299815446302036402,1822468994867658184605565194675,372366714822651027402133940,372367305118461386107785653,2773151323824055724554484060598,5397335743342004957008384139956039195459457463,36749283289818937463226,309522350535497500080345531,168831915742770463283470928609424642494,305893801864919384413311424,34831632655246777520578,3050424501049698372594478256580,111949287877,2416744296976998214634350711238,20609434051421427402014807379874253,3733767407458171298338078069202,1267801733813660860311990473183,287123632921345234632269049637967237602,189424401348636873194902144500269453800,680645824944624516937202231289189549871601,2436545287220325404174139560434,489630011036498777707057652,3723878399124258614864468775415,32470161148251430588921,454574999821002989960434171,275160580959274945966661293610164687359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 14329576555938160008546639710520981223287955718734070700986856399154039398974086079153595000439797424733359773169464455999799654261189877988327949520411005403421039459031128596336647724673798158558944851564046104779785050258691619905062730324567605078819077812322474662917693603426705639302060538235087374372765242853609130992749447165355042416091628655305724270088577618639782324192650563752148485397857810707110162395627036845813019999217320948496123316181644734288749738369526303787511721672209817978875041085051034728889497263175091562543784519493292637244316630976051289472250893973624741875036994689619776794552484211763064870447521018300170516850744436767770898763042798338071400954556157127473421045580195873284972504722213328325467982985110189291615422939582692969843931235576271977935253265939000772270411692342112766355003272142693427878784083409394182769363106333697655292955333919571570504475340187903950039061873312451821328050340046437824827231641841173057900998752735788807196535499788037277900820055091939355467875548955144547745119422750404976731179772930480040490652809802508720770839553506226131739656629477991794715636792371798866734744988004899457630323251996681021891771786738352144996808497963234187941631724037302658493612174079069685519916617443647622781825039727432628821570322644080785525818571230328222449910897122962074665862967380040421901667688871977849128028175808272731560049067751088849118205206676937152915466808485124879324289551990298882920902363310230968971166812077195594156699331529773230923045296835294465263815767801747644151595480933256825303580747757413407086563412359811969900661887404236163890792521010046820189994022179939872854310829013260593222385557671724815803786889858867391325462950363555330623657071311454477870755672927457938938816797185235218455472201272708065030679292924855724939695008642681113494332925489604804676257525352327715105739673116186604752845738921833873156965139541793346109811304898575107348163286544390825705911029286316608477372359032385179534092722617177993089407927340020356480623487200221078406474848970626130730873745232022726288115893874572773993605297970316258537756322236143604258294925976423388724780299914439421308931734689606048611659235905565001297706616379529952589676248433357108497508269036073619916162807807385786405644477132312542467213852523062902146769859576066196134879954367460351749714951642286939687993221659271500728858337536129460574351761663464720354393804448113135785281819817177730418946738650416623557512489027053815962925161448737859908784040898969266188830647707756440531264664667095216690247864331731347478710896563254083253617816176024809398278165236310386962264931566512202656984372293245560940188809110318224447581708252246567277909404514476995790637227154350398743826008585416754467462809913387894223053455163520299220859648015005357368467623199897903654564417283036274647000518208569089123574847305719949731226071363304080804515520110587304579052214422141157626290580555477795423823829619370283969850517205237189475724610264975195601880985964990862076785845841715339785256191729029717014553586590727712500685409871891686293018660172022201099696808344123508710258545559124466794639035165269159142521673745346579370621073783875869537593244568603927017481275229948286650578375146170546833748018070408357932763681283383882044904637221057709320450876181461029106458711369453796858670385166115990939441543308996914741848625250260813691718646333762290575555602299951047972211666834784249886577677840536194681186467447004595561838664434156854451904521647856340134546909638962986941511423003639872922437562936638439145882704896951292800629874688035573398558771028940529326036435048324091116336184168496677447196216682396806217574217355990710995565827019951472952203659567650382521360335466751365413104181320350461680549368793573718895001041446966198655694777344796411020744601049124695693582846027187422541887549915186575308102554006904679802574459546952601533639995547333648999517474781547356237259138189806691606521758894689066618002373308697081307266444880113181621742357437757335875325419886631483999620019110907273164878640914715160228308800566275631742978)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [277154422952952319776017004200585204224,114096771585,32321614270791040504325,256314707179050564649095686,24339961183164980600127593654915591,297431911243254763545629192,2436488466673677744489534001673,37486702611429177889291,470287197922664710911758861,459410703171527897864081935,295012731564574974148907537,3723878398533872701722326569490,2515795216302895317848187408917,307100218765186194992992791,307102580236684398541345304,307101104046732557605081625,2515785545339276565506351370778,2515795216745833482539749020187,307100218765186210025378332,170161792854898112226350061964475961885,2515772244793789198634036695583,2515785545339006250572662641186,32173968282603196322339,34535439789602838221348,31583672463447323906597,36750039967126250623527,2515800055105154712158668263976,442485446296811935570006569,319167042423459685991584298,355439244482730615270085163,285340291935918021595533868,272040779628476411782599213,253902021312832249476518446,151133585431458815287267887,279289906697023172663087664,20609315186210427823197134721585724,3723878398533908715125376586301,3763492480381408787059264885310,30911660032861337989466484223644223,35049271596843900279592537636475456,493256788495342665231176257,493257378863210619048628802,113023029827,4169524719433412293938318611013,475112864947218479671546439,475123491568991181428036169,109798789706,307101694414609312078828107,307101694414609309931344460,307101694414609306173248077,307101694414609314226311758,307101694414609308320731727,307101694414609308857602640,307101694414609316373795409,307101694414609306710118994,37487999806470862344787,30255578934535570723412,34682797512225863111253,37486918810602523529816,37486630549440046240347,37783417951811477475933,20609404328774917273009451337454177,2505885652097600298778958631522,4169536812676645655879899419235,1383069724131042505990439598776483183530596,305893801810869576514277991,30506962616218127946426125511299689,3819512132756705899,92816505671730828561276782608026847767988627509871,2416739461273719756116578144880,2515777078578137912323472298609,26043881732822558899625518589284978,2515785545929572384664639705719,249913038346299138246847887147439755898,167502525477800362327216208234809528957,295011698492852656843919999,3723878398533872701730917552768,2416739461273719753907621892739,268409573888093161519682181,2476109802223759500195002421894,264782796933714012697236104,2416739461273719729718365950601,388084079814264776556417674,11330139854500695758471937907618995791575585420,160190797717480926928280161294508757648,696981374102783355927101626065837685740177,3763492480381300689674970960530,277154422952952319775224271699651990165,277153449070441320806481346283101098648,91546620571,85080409565402373451361176314947867300,2047364697973484414159784232609026472022694,356648761246757522306831015,279811905220486822755186768686405522089,3723878398533656513547049145002,277153449228916991009379161167478526636,2387020430027524740010880537261,304682365432396758633714351,203121971115918910366683824,24989077562165678022353925388538545,299846662153940440689709746,3921925832277013384419533460148,5174273840196140618334971227265175119138001589,82955899574,36306615475246240862904,275659880251032605258060473,307102137424734840655123131,37783490024808610927293,309522350535433726526886590,95841587903,3060328028448395935792596390592,2515785544158324533675864036033,2292346735076584550212145894468149568475846,26043881727984345999176293940335306,19148892559436573398894741836927691,3050424501049698372588841571021,85080734113691976573800178541722211024,26043881727981984815934859117728470,11419364609378130425914511752423131685494657759,1125473186273193690495435806302118689965776031868654307,9219876341950002712538610774481967670696676635023635518182,2069121502376488532258625379062502541660944,25962752079892577412450068075025169,1812557013401037635675843236635,2515775873342153523180559340317,2436553755900015493231129432863,20609206239022718814655934214640418,5397395639021407137048467986849182812005929768,295011108088942715088802604,92815881169190190158531238738314367610309077570353,1393965406418228811757142728058202581046092,6277862084912497289846449388144181931316712787501108892496,11419277493768641373424431439905209921667863382,957903260476044227226812761683362037675830414041650007,10705354159050819778093612393343774894745719646,421300192793583456231223342258778270038469531993126897671528256360,92816104198392994771556729402308278991597825102698,11330090844530313601276215697489144879672922988,231612230380407784360111915025594246345005815465333299846668188358893332501440,92815970388481273401139562298652107845326308578244,28272977341358372408648323458168900454983831045507717394864110421885785029,64484617800207909448111517640029050902483978182678177232360405,23071979794668927198728736565794466288107048569260879016939450824316551725616142652403,19489279856667640900778035563601293544415546131215081721820635602269859438283270886398,307100807313386580942820351]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 215131270226287278429935643066231145577724386772380340740042601903866836157397061376205550496448966984814122221044794085238465650410917758148910117697630740331714189689875527310488460852648727488758516064546459600892884974584082619565126686553777354500325809946020656091964352615047430847010068447816755620422548088226898147562592438267087518723471510807368999447127744104586566311012683459240362716669995695918634495804039425823949308773542251488672710752403043199949341335813583058532762227893917222066489526049287239800566584488574908485585790769772021713527670337203481674799822142066459949428525625090362117764590501801722387487552883477438663201733211518365416004846810433820348896236657330467931355132749088991423298022438841702126324818335649839735676987021301694330455816665851442352193707569245302621186390547767697411776192296295477707290711790787442619645201462880390752305700624416163623241458553391742995849563284120538607298074249084295221107957769314065114039042741579062154149970277712142414823435717870673126718517211660215584021466640001385811768715041241327762963877105791969180380094941375296960221903830092780116513679750766521373509795640204897678236416283715574954015610074235238708049341627691818878895565093273623818199488379676892644422290078228932539119418175791603438759685218271036824423489167726255835139088363585555790578478194006451435051916893945673233227910699723319505308961008798847584850626922124496305515654722884433642370822092860584288219370792675749635163307136928535171198949551177455778145505354744748275011505356725305556526144202717924339493488277283663484696747041428630221583726820699232904942133859726455489526656953278397512353699154641839521466967154037331813352395755258460485750727550077252026440672862087592797511030331140506305434041752826490808551423952950606988222504459220134738321333854358551464716068514450980864340002234034168542229410626262965353235417670819077921638306115867033529818978719132717846811214669392617007251224750847122627235736532616849739346087729267877041931948808765831971971299492993170754990190086594225390933801986040425267575011818476632127695504382366108983953017981538825222737484394915508034311671209903684353349581604414021880786255963581306963483987561346958417704075482919454273899345401726472441426553221001763149591920227786909173889451098150225457468001402206143118855371185363982900789499066445949900080072298654024749260054252957018278763544378163218253505723193735566720722044818677280102502468352793215583507836997430231677530316414456307388409964371347283104028551230252003464686228207445639303097231651890401316947824412245932648429324905685853890327173592961860854120808029870779388788594111978080656567138348053350755012083309283498562920594818215569004197758455608957118941390288205827932577593503464144575688522475221053289626898870183465715303121721521872039999667912916108299897449724982303662469087362924167147214917442397900630182622659362800771702324921189675469265034519342418559636088002715636225940708652129871339729285904299849790076062956995285237629566124910030684171805812800031356722789013598554936045830071286286711253326618318307683992293026094432656239275384801237195843810390763563484321820818228404966279676955932724590450825392892493930282715484311365004127780721932470570910436342672644222743133032957405591098900579423177105082417541740858952462508730795660989020635854960808213354647203479715319132)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [14273859952249642492035679984417140337300968524,7871657445585386065712846487824132302883520629402932778112,25962752079892577412450068075025537,64283750544675535306829627941951885658850177395192874304246917,45677323562231731524274072920384882694458347558065,92815970388501214498423721104311631006567112512733,418005969778284691680464361020707711288799666634019180073423181047,1393956766192807800893858451092503752316154,7847137517660587806009475904863627871302659818265622058237,11330090811299045799189253364418182683088655619,20609047752469526722811401292682500,2371653599810804812980188312330364525199194143291589816500934070379390285172938001,766340586537170079326959104246936557039103471171605876,3451291182177226177016818351453383100146478887694601150778030594889077,2357267558304572857436169508215,2436495720228595432264582239608,2238421686427551918456736683385,93547434880025644449052033556400676774702902875518,5397357526731373475494443725714463767805498751,2297896001934901052658784933248,20609206225717450402458794507310465,295012731672674566862411138,2069121502376488532262019579972065099388318,1897367391276300569478840620205770338641642621745007759424701405270636540080395768,290413121767798379707812860338752717498411464365641319978439686896355134903801,64484666887975801087898388783415410572260271087680329115211261,696981374021534866810227271243579339707903]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1992355894915211373834106282383109532735710735177028336979921283126621241944358295902438465128499821362927936799406406194728584031693751069638838428464762911404277117393057781753486961568908537667344860760355615590557977710293040452523455800556307973522560463753896435853041130567606237626079167063858631561199178933558228149491028387000345973475555117706242701629031099535674141641734725274983295382678979917093329606638191458625320503895167955881447935154511220098311568831262133010473182006677878376796514014276935796047355026852469319540791635126578483445561040598039401556560269500034774013066655040568695027348036124765508209519812862283178796796864731168395657894805726802176484980242628456291455042844143384272711674475625635923210089264128586608501804691078717330814700111053199801274761006274453629640221870233751795902191951448517150917956317579560106041137255965676047347793237086949891373371235332805327535075627630919289869135319457973475595085402076117837410388445098984889166793255159566203513173369409744924558825674404296838649020275511661843668546278476591489195819108173007454242406474376688396239782730254508777636248407654601181903088503399906936292117646538270646651025574762839656543102002639662483992449170882668551771914782404509405862396130945714042143953046892444641768038589888411371825843456173784432997021318545512481598901544301917845369097741970272419374831063918376761580398736391513525067760446816555980747908712309592034421532310371365892064783818891069128670574562205805588944334809735437634134284792033797181619800036702281272857058707223632877083088259220394907459122962775819253064456660569191209446835248733466017164435934640714892307254849456870781279064915891902433652397998386464916495374565183607859226857516411797985089947441372030959332657150381305296456925124962399461607531948713235252988269622187331004502332476773659650759902243733324880521855781156980182824650570587780266688679770623173278994176471528714712084373895330734750660036447027738591393055107273910380353550060004630068779951576615707071108333274592170820096995667241005683491586176979740961002817727420977089733210132230821658708622042659732881228666657067190696206363554868992437721822685129541193208453551774931263095025154266110723126332124987844205804773713995894172289531954216582726605052394710775100314731741778793599009944339746349471545308775197537740477918961184858008687873331703520200854264266922954940951366830162549489613103983252307385537974371950375754903047443361397542212472159698158537063240367359621515577644342460493800498384870946866936952946134081253957563495790958737719005861524621292836074215557327529243034241936055226222715870278484277946114697603975105014175570512205413542749300491954777202417047706266407546224365935617461616782965273241087422077115100051432292409728511024691169261)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2387020430027524740010343667324,2228535091959916952035344520829,295010370201160965587342975,37487080986365644445339,168829643746372713088504405507180533406,20608780311478317908179814772053665,307103612551687619576010404,2436495720228595419067758450341,277154422952952319775224271699652515527,20041100651352135686653646905906969,297428959638095568348845883,2357267556533577324573147830076,25962752021863400093072131648689981,24989077512599129068293971209983821,302259202175839141010315105,2535592586705766480249178593146,3451291182177226180011436053859843643465235014261314266728563792058366,25962752060549764262578406019340287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15398277719872263270175993081471196063416308320228928872197169119197972084440355212713757059722919793028528365653344752158281560490165351958279633553060353782451245862821827590915054867037622976401337404696164099354885909059294170890358552390699968032660334988772496203073751194840432330822415187374876249093159961088743615914652191756987218589012694044008310660312501083630556606320922573895087862418592779040150366383761757108633024958967173783671632896445234032343646642920051188917769728695933729491559589076468662344178001606672821647500985093813505685573360820673940202344750987197758811852578229751679307565271117122255642157758864141963026307049475082123859222702063643833055334152101226635650617653445225355797985502761440457234827666344546259957455175724317569748358377323081775819402809530436232808641321597258555678076259826250606185509785556521768375442911767143938456956064314035734013470390146753279508730636951540571781968579007194624663820263979954629929958035755698867250240447908417554537585634967607763802640988398678110166107149046751571148038189469112810276449734269042430863264356263681643451729582204529756515872669634083478726080067760109805444649170755983730326383555208786846755068003972655255134350655191189384918875454486146380809841219995821451003112936235786405227262173627592297283874918373731603385338681732239095254757187114675077398755334030098020505646878840208706806258172689118061425304126904224072879631815263657733839261705264886504770507044725452729326961001355287172543441713671036414940738646744959855635435400439610645218933510855912816306028745515057423638360606264917650239803408768038190414123677297052096224262570066847073498113799430984931840302489267869104180254704591550068971157735159619972609567472149930350712688461304109717200222112147795329335064622480320983299721298616729769998362216107664349868582748888305952040567797521595930439527034829058762816003681731276464422618475448689188358883578865279056515784555407855673550636350963860038832698273864583113835645240286643730038195818973238252620611312217320063452441490545886124704167183869883924268472875045241828269498698447383918353539638697963580833735098011427479927242106351899035909867681235809208396827033242106198780710298056256305503812917663089270943819744847406636846331102712154385751530654966000534273111835374622486413500401084637278803221013932223966711645244242893200091153874247689853857039364948769271728059227752391955121039034651681577985082626687418357354001034786188111631359649290907351643385074961091546693917036636273868911767194931537251846218455077598657524354092886874462472467591046555639007793671433405921629477381260447887958801660080616928579797208340790017073494806350883689544838066090770959642261309011174102307408002182876261976268269666348301385486026122782230705348098869469018137215529327001647921368625061868248617554647601648627150752096638445474375029254)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752060549764262578405214033920,28042438110221288937474,4120019202840044132796371834883,168822178809387606603971444087015479301,421300193136868430177177252668437944758939821076802557208226076678,33208084954392925542408,3763492480381156550297638574089,10385811996363685016678019982039051,85080734113695610434880810926968805390,85080734133492979066594167933251491860,2416720116099134423836301367317,85080734113695610434880810926969329688,259947093583189105867266074,276876482852898333780482075,35421784130496021436446,301058541308287839143499808,2535573241236033231802486790177,309522350427382521721100322,3892234614885201898028365322280,273244834714925284021344297,3050424501049698372593137063979,4050661917871631396599383660589,3050424501049698372587767830574,18243686561005654557808087485114705637470836787,1065681701128784267321395332142932783121537472054204474,3423140386208716860,3763488853161210035830299433022,1383071717486258352878527037430444842752067,2515772245974452876945485928516,2515795217926497160851198253126,455773889440793453876877383,31288920883831541241929,162184639830034395465161396604795721804,696975391846130435672271264922239427549262,2227012519653604516969650643044061765900367,309521760167585557207357520,295009779797257610433042514,33059303711606328694868,11330123516954531262815415854332307823038240855,24989127097901136677734560738089048,301058836456188616423282777,3050435381382074904257051629658,2466267935355065087440246282332,309522350535497504375314525,307100218765177398094665822,170161792894519448808782882688110368865,309522350427382521722148962,2515690028687263336808105056356,5709649621959030277442704766348045897815595110,93547434945361851847420088073507519660925055342698,2416735833167915194939288623211,20528215254729396253992505972136044,297423351251352848142473325,2535602259293131206177143953518,309521760131583148199024752,3050406367162404153156858976369,1383073048012476926995994892501838012029043,3050387024349290319090063022196,3050387024349290319090063153270,34536394557122156009591,168832483650232111235599511287325956218,309521760131563356989200508,36306507388855183972478,1393965407067345156909687223808256202709121,2476167837747515523384649160834,23041728506159402168703226862934148,2436557382677474330519436204165,1938474340153056681988588876679491552417927,2535592584787124941598610725002,2535592584787088910602568505483,168830941959292249014740567889524234381,24339961183164980600127596876306574,297423794045288006176938127,238184952586128548187150480,307104498662037080103655571,2228552017807249618943145875604,2476144861367676229619079420053,31288416254140858669207,307102579966246306663405720,2515795216745563167606060292250,35049241881443712377145271124760731,493671858133208324219337674613453370904007656660679965088390715552,2228552016921805903403476588706,295010370201167567222085795,3723878398533872664338930374821,37783490022612004640936,67797524626382444011397843746247809194,3367337155682124784364033808556,21418937649326357709934685665237165,2515800053629847685761517689050,307102137334656255869786332,93547434923587104975843461502591170578651308660959,2436545286334863663240038783263,1393965407148454984653493697601423164709164,6277862073949004668532872878005134817191264790106027760043,92816460906888276295316599123190282230552826485165,20771703229352808909852282549705139,302259202175828141595924985,127330170041316773095637098660589426603565916969428595390725110481015837404303128867543551]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 262442269688122954505104259742957692103428528494600397014429410493139170680861526394355340631838166339663288005326613184674635455288802974138412040199321982557508958116905082932583677510581618801256786825532424099190733135976254637671738244194707659596024040163096242443786443922703646400724222440746594661279370955065161883600395518718516264424133905343500550725507221743877609002913080677997817425974053376440563155798603308683060704968999662195995183615028393991923407022331804055708710301170635234229443564503498007332747833203179711813135673331182239618917894716379604827579137109867124837208091282916012485780947857906239880919616429719741228565417368761037684801273453640563938045964600242015850933801347253309285466595174990111654120970260431181452707875496059216719766183323487052933547457561984884225662849462025506621770268065189888097682607805035738985429663341410699758446173876868577545425935049023029156408714684778487996503526596894388612746342078273669183843702988557650547583290754003478090914112644706609903334596279596189400182171475740473570446516459436692374982783849363861322155259430482559094513030919135003002961451891369339885347362692611866820838970413573101585688690333585514895659560581165657177123617205833502977389484565618528763412803050120580179722401564981498785173346343002545629247531297460562172993101028323974396379777760462018098651501754040127397832291570670967367303882485968901388738509332688745310838771336255732613718552020235587823487965574529310985806205052880713567653651575883450220729843066791434385035439269516131291241048093788115968831443789698240673101544321097899475110092851877197286108629892344971178544961014044907665054367001288451351401751583872403564041932684897754927982226244784317417323406022494035896774984542074435141114784361616646922604473655048694026394987465772498982779949822526999081161890427599283793440941211240876751300741875693072239251347573642471497153403141529917925166917487278443793936803510871133960515419924017297755823536725320851780698051833086269863615627975359213440592203482323548075324325932607348824031360934651348773395737284516060096473545920884529536598389475821160834313275674732032307398956556451158232330762088280658407967734240705724070307342268254010100300174451425358125962362542971576789527682401426771608738634713359746823542409841240270707323335109110522141196400351096248112967326389157027246323104929994766108969922259313524454024144390716497744243842462935222934876924738972815407034799445802055463641788787265670162339100445157039894683151484248628137153887327406963539655691077626907880539032536918546619993358375791115623493255228040667624151496417158442873410570100656754085489456983181062911377433079771119501642884417806314294023596223877357668993342016937342616991988570354593997508283342290375483359765844586419611907444022968893028499043246323878524504303907879354583500247994176749696027059452206779616584684332766408690613764149673743320616940717788188311099461416402679444484561210062312237207525717442347300529647902793961820845956126269862021155809908934480663389339534042783515970889616204085657288084765415166908521365331075022580022616390122895914388784959817625373832)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307094167260240339969448457,307088411101201899805121140,205376111180557190199366586613709806206,307094462660316312129247871,33832128924828120125821589575047808,3169263123504034417097611057794,36601078573765005843080,10385831803404314033131170755811990,3723878398533818590357076351641,25962752021863400093072132722694810,924931777783629687219590047155542843048823326352022197,32616690140372225661623,11419364617353741680589640379483151222303562433,3050406367162404153155515980482,2297888753102746234897924627145,39881383658228796870685496806610442955,11062509097488693951017125307846814380531063501,307104351286022947007929038,2515785545634424411323082152658,20609364714693660068783059453811411,372357417537512892522470100,279289021235282238562310869,291384329711228145885453016,264782796915679820830972633,454574999820965605759785690,170161792854898113553993180336493632219,2971186667866548685143282326236,3050430545678742395942117087965,168828183274257356605098480239309167328,4129922732009214690340228733665,23122858178429835316226752189700834,33832327020622881016240913838643941,20608176124192823071773857920719590,10385831800987052239343518724791015,19797929666752245540180834546457320,1383067726313250850406370346163240058165995,25070296340730316931745904729922284,10142205168611741242949953351457517,236630168396478300087043061359214992110,61151628056164430698994070552520235761,421300192793439770890001545186555026020826061129348819243582266098,305890702577699229794441976,658865096222756300276205136945853451868922,23041728506159402204740819974920955,168827128519616391881061304732077693707,276871612173775768615230221,2773168248785530329362929556238,2416744297419774144188359547663,372373504827760416759913233,11419364617354472035465992840817351168297474834,1393965407391903324641844829201336811592467,170161792894518231913969863406955469589,2505892904176598281485359749911,2535607094701207700931704888089,2535607095586705494857716996890,20608780327196124522704843686484764,307102578254871849850673949,307104351141907758932073247,309521759915375181981063968,307103760846097400226421537,2228535090779487476296339364642,309521759915322405422930723,1267796893830737750308275657508,307102578525087812459993894,1383069723644116121490634894583681729370921,37783489987422799665975,3763488851832612035582506212153,309522350535486500937538363,631635859755516942799583328910709858900796,307103760846097400227470142,299838396859524362634795839,307103760557867024074709825,35421784130494945860419,307103760629918017554520901,307092838896418472949947207,291385954105731089848113994,2832519253416520878227651763020,309521760077484977357626189,170161792854898112226512224536410135375,1355845140529606680952472286009100484778834,273244834859060263306500947,151133585647605209121987412,309521760077504764539870038,309522350535468914121022296,3763488853161210035821708483417,279812878904908069673603906664735578970,25962128096456822802569696576969569,3723878398533872686337485445987,3644650234838854561046080101221,1812555803146926324958976580454,295010370147117773816503144,9220253482082586650177331047241863325053355502015925590889,307104498607976291046988651,1897367392601543722666673044463777061781364145205395374218597265977376507215911793,1382991288806503280558897086103778475776882,3892390569266348255525801696115,4040943373981891083555383417716,3922101130210494577165067492213,3892390569267645450567488510838,4050846894294876930712889596791,3932004650523480424322573671288,32129852458684814496178774289587065,18243686652724415062529621628874909707189558140,31886463543443355724411431713414013,1382991289131061448299171240866089973980030,33184537758073519901795621150071679,18243686652724415062579188177829000440981953409,1382991289131180305051529005035022633343874,75532316525220550016685889421930369630420856187627911604542343,33102090922442304257551995165154184,10225570556159635828020713816345790667914735241093663890317,271847733314080246300876212493806148502,297423351251339651318586263,307102579966246306665241497,33059159596418252839835,168832159161338232522555082785645599649,2416724952245188803124070226850,4040782583748739252703300098981,10385792160306032874743317551553447,213351479115639299944514897552012352429,4120126806536247862609309342638,32210982097091155829430685559626672,162184315222353895374032518914072779697,2047364697973504235706489508288067883637684,2129479336930903436314551294902,37192960000856573123512,31436620943808122166202,11329464653191836709877480435895351834562468795,85080734133488140559410610212701117381,696978714185953157066639443543866603248589,9024387426292149115675112204876121785485342576423749032911,85080733895756500629881883407323929560,297428959638095574791592921,256321349069896370627353562,25962752060549764262578406019603419,10225570556890609763041801006404886210389649104741444295660,7552898333620499594064843791054746994158568075653242100730,5122807850630279740664305158727227004937239480404871754958600958843903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 168839585901115037438554714692827856313974236443507472528432120628628773240015390913532589432779016845791721931330583539685434042110515558716345771321754036521007504505183649798145654571847369399401574523682447926934250524975829762080622156662778126740208032201493092532195568046930927421101565784664915230193885161289605162546959179299322161110822499316689619146446284290780329335767119953945676799041806681430411447535906091320202461433886010233208976520340740304247876789461789325842302940047398751534158743795631523459181413853198676544695026184659120513053748524869922435977665281188119242609127135443900815481795580025792858033513700725329813100725899226609652394372432000459748954542580738496087841863082075910966622991593022973309667676539502824392705639316594369207288563295233362448917959021318149543774740182874663762156050952827431358553593393535849058235649000088429355367386888260509583169964671080844697025040921755000859108905148552069891180292981423659717688883807668841514712849206465157232634687587971310229330130703451388078829852199560795546320643625659505734612974992721318789765847921045362351009989166297285982283083348997051048149266172540404148750500093638033875618387898926220052854581836130540801283911241301183769917231534774625206950695389877578221029118625645935803581905671921766588603418777853959744027394509324420728093707290151507839331872483450273414439901773591014745292122349303095749826273119794431627911890111124295635265144117099519455472331432629685853320358563364343075198943285207788900561269350212390187429056790031320162609893749080958551815854943437178046970895198710312652397701319404841223152171071769160997805436631518148013339707151992119570608143299222565794415351964428095977794129820730751259715594563959665539093181436900154441522815382362948976258476850429047738584419003510922963731488228968459834338278694200258825963180237995661615955544731611653612421126368751153503352374940870118557155708314792006003288468152844333844604089827129454550824945297332824565675191036995782390887413101511195247552423661321817980802811579902932674045016689123510275469716180558623735029174302679800285413115656555169369038389050095734156585933050043557430755037357190983025385827915928523613052181927397791377424421213548772808011500262967944692596455306368424398868392821246320378650637342737090552357139753891927347721849907135460283245097753234272882545954980064938052245098296874119439169194985507821906785537253408780983915327209207579500390415626146470530016931157872046643337317121686254160228881440329022971105795683451727536524777102900748773989246882129366461306122292775002860800063624235338898615104957358635779632541745842159371590372466160188098808931291410650794530424630048416731893502180178965827908409480975198433933254509086800504519512034005535230757778689445773783606977344375536707718283661757880250507256388495931343201864837654610494309938842482476931189774261864010020492132916436964276845228911001658800654193870898973051419981497389890236008943366768213521769554407453020766727011576271249516143829035533591609897502807649205778257922317819143529835913177165778878212638895021818446650609109085204525441845149825290020324346607952576024972871722520987420183690739684836089566073686411845387120198513793871976652456507968271317950301204806915370258431518244547646832732022542674175667363038939143056639165289538330837020)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696981374021653717518250292483452143016978,299838398426777032959728659,30830530399284500387288126004829209,696981371100481597020858298937996871638042,307103759260823717947415580,257528799204034895367740464,3763492480381156550302202993721,1350403942564537838235371818403174439132227,162183666145628870042725544627421125702,6228445048007066219117593202768184001301134108171585133659,37340155633507915406429,33208012896797813873758,309522350517419321306487903,305891440447448977056439392,259946060457416992473521250,168831753374525893736649767404965928035,3169263123504034425896656477284,10385831803404314033122381105372264,10142165521884764038231549381876841,22798626846204369433636498041347178,71786750255154611560057517348058438763,165508440006055502898292060618570374252,249922448483093774197918239283424664685,20609156692401909655872634504551540,168830941959287411245138540543522839670,9817854989305323991041999526206584,307089591692840209402731650,4468072241212071044,307103760846097400228387973,307103758792315214134680711,168830941820621201589039870310636002442,309522350535431527503633547,309522350427358332196887693,168832483640331008036491225629351517328,3723878398533872721526152502418,307102137136467085403036819,309521760131525973862292630,302259054439493047862271127,33797804220431612353688,307102578254871850924416153,81756933848534357692519516704634182815,2297888753102674166295080213665,1633514880913130091047262714618770631695524,20608780336865759597517717926223014,307089591692866605199039658,1881894954818214500703236725932,307103759260823715799801006,2416730996874286876269943757999,2416739461273719729719708130480,2268149173217211279009762254003,1383056430065777002621896440215063121304759,309522350517465499452087480,299836037099420410060479674,2297888753102746234881818401979,5709671416650001182430174320750046927195118788,116931460783279566914089584249976766060498091154630,307104498734112266327629000,309522350427382513131166921,305893801810869588326653130,302259497341767516307954891,3179184781838330948760569814220,276877220794718876200475853,3723878398533656460770491014350,2357267558304716979222925647056,2515785545929572384671082159313,20609364714692627014984982046121187,1383072382911503036914717555622558452063504,2535592584787088871020418604305,291385954213817473924832531,170161792894519449251540806646143851797,2505867516734332337680407633174,305892915628477941418532121,6228439061330805841986454953924310082958450865571698515244,33832327020622881016240913838120237,20609146729635817703698870047776047,2228535090779595582482363751729,236623192436027309347223717750246612275,212686865038518680231740483573186862388,558585730014523,24989077562166415892116873770605884,309522350517454505678576957,33650104151658129169726,217631442927400348351372607,275661653156333624854224192,290170534095339424681729345,475145333162396027285806407,494488146276230094081105224,479981036440854543984631113,2227012530850148323062697952743519251373387,1361294976367178526699416910607175887789396,3932004650523822733084800490837,186112041659878626689416888997833350491,92816237932108053189382604815299544168064171842919,168830617391191971697460458498704743791,307101694540747500609805680,168822178908445783765782221576482332019,493279220456765016743615860,473936407342930949948317045,479981036441004095821847926,493279220456773813910510967,478772110621398263814036856,475145333162554376289918329,3922101130210548644553071959418,168822179037210892288051254092087631227,20608176129029116718100327363124604,20608176129030887857847347393600893,4044409983542396978299191848423382499424181376541679014709728762797445,1125519223887034505854336759774839425540281178825432455,1682524844398426159441623194449839920029065,1382992619981996676706121206209139687857548,2139948097126256152526978866514435475676557,1382992619981996677917555783017793361583503,4040943373982161332524548824464,16771837469621556293574050204520228269859839378,18600204488194521696693315610446398189069966740,2416734624242149630103517404566,34156746505225290970786595963870615,210377886208024209373011352,168827128529536837156818920956612582809,30830530399284500837718460707806618,81853548034146537164925943344196746477142664977825,117296835871347851378053223984686734177022763638179,25962752060549764190501019967266212,6228621665000823138201251267314012989021259022201288302015,6228816240928126843480788530091164450809293175236756151749,170161792854883604083478966511450660298,137397033422745309496569450081211245731788272836043,307103758846492568335719884,3050356800613450082207563685326,12489854722386896706477320971326321229964647887,20771703234193382939554736840318418,2535608304364680813346959924691,20771703234191169186135310455479764,170161792894494056791778431995427626459,421300193161361429567282047798823994997672281144981159879713398265,11419364617353985178460541916536493582116134397,15543233680192288036136225971487257179547492311665536210030821973716029985993473826303]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4173448934253622993582291839250042075641069873838488356106980307952966071426925464607562315441074678891995165508690258437047868099156631679515786206527629264789968324527811639089456642782648124004214961379992620996758878473693010922179709901119392940873170866034745156664649686417623405951848836916287910314848630076900618470594815434653982301553953856679551949962927632420089603131392417270198232291229700120813144321753586465957735939732566872747773504094782871718091090957062768314332460946873200504459885225566561924170181926201490485788895309848597632805334559804725762354249405174910012201421706401042076563250675745691471430979799043110447339829495247407440096789623993599707993838085275803326132951269491584320428547201811044925615492309893530460287612938338079723306316016451332810667463868134891576812201083372057528011852606125124331299216026624628199029714250757582647901279847424252990956514768599341833268752329728333021749674101769024368516591328555346861218173627993730055780441418682590279235179758802306541604289497203899771582422437075845728311987975786318457991975271042875890871277351592816925447847621980323556099552437675178710803175301633008097779611457773854870758552769112812266738616825678525545724653349784965350217515003494576684599048000931910703741082882461631657925075778152929067356432710637706179334571179337855245908456410677366064601533670397962136104451521622958094688774308487924696175383136454777033978500492429873572357532015633312798598579842175247171684704933682407961519848699305844549652928860582083607031903802832199354651221179222611504682888075685152187241394425830655273858480999347498385876063357387552068026164791855896447745168560196207314139816984771491057934392915039432646621348372114401824197484820709766110475291191944783882935462805550186041922382118791878192031346323938256775752953365481463346037975409234266382631993954395565680833980419553068894203768812545864846661123445464331843225736651411594031665448977209040874834760943223158869386260174545845322548243120220587576090634172703776447047668828350910925848375965076277067789573901272655037950047909733950993712969739544595589061042855893000839147658288568664238516183517117304011184666508341162689232842248446490049685448800110883691842771358609530951494458224848650943450511919155728674544829103977609739155640188747548943725007829950695934769586985546682824642517599327210541324786078487688593621561010949604523019938379587505521387855116473430189053601407372959147360001495032142959287265439489412644986644783671819557647465703000994998771941556149268607467209780297746626601386512589430625416606411968921954463234303894919731444296692112216917499748418049492930442439686860572893670791896751000392767630988171035390545041742886633649665725788887664158933876375275899065844909336707231848954317916971567983128439305540052786069232469730601370841089393824074885743131492985370694474561128982532009687709760232265975071526008240167479221586156335414042033773305333190792972404175269959174735909263049182503449682336676143902839144869810086809809033819851982084526023817285839903317187198114490185461139075318207928389659195080154653714050601774326775170677626942893732589976967882784685939873918040592720360671283815081521301639442024215181739666520870790451048496652076740011726572765072786800967409667033952224587214835106846827167250441824014143821430165476347412088279444732578950890244579037247465601417058221596645989282450855696323263130713378633833597569664548813424519099083438122817702614823577266550338051856426600698322248027050591896045201224113729723588689)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1742414544708791609933802768630741971410454,1383071049058662320988269606530334989458984,11329475542892192177747569232481349686033948235,51428246235517751517682152247341020492898813928935318763773605,25962752021863400093065534578925237,28272977366031298036666369134402285744596853329738300001793572851199811283,127330170330360970688740640630986014049825011129340757972637595091436603171543221481021252,231612230582615605458874264104483257942877222473920830923962341264078832181089,170161792894512194811809977649881620325,51428246040947307565954799736064719832863443317816565471027047,2535592586705766480248910159720,443713261852574017747558249,170161792854894478807468821420219244413,760352449087366055381402735787861289791314315033124737,24339961177118580614623372737945474,1677080336345555912310940654032208698711940,307102578254871849850675082,2515785545044128592168283479947,37783489987423336537996,309522350283216747520434061,276876482852898336198139790,280504588657459513487662991,20609434047798192979021174663061392,170161792894517030957143561062997598097,34156647478486546852598143961931666,11329464653191836699964287533923267351308705686,11329464653191917918734384969152349533610352537,11329475542892516775572912093328468231771168683,301058836456188620181381039,93547211562161028175344414271512174780365220519864,1328619227943772031500840377853984053305276,2268149173217211279009762811837,168830130623263794265350190204893208512,30505942512520507894598563736068033,10142274488417794773575698454847433,152372875156399819111857271120865502009828360101845,696981371100481597020858298937996603203542,277154422952948685914143639314405400535,14318461408745953486508019356868194380121153509,309521760131561157966471143,2515751684937207484802423267304,309521760131561158234906601,212686865157380271538707378892490711018,760346237036341481627960077026610729532842038752387056,37487927740079657656307,36454819997761696735222,20608918990986306155097875397156855,64283750392024612246262777588984845193071624263614628291944442,760329793090920775292798317733503962860792541961035772,6228621665000823002088304174340787753553213663592718311423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 72100953549320858102654841915504988489720750499361727975979595427639659572941999859952574509179309659290581036791667563936948087148470284345241701238742758251746340746274203288112886835169815484244204384096717528813763311629883785839228515920764055814648107872571686720177575794312131362389817660518149478579721584853944279012102603371726125915482110376405382290903135095479799402521195631315780553284837576845889299751065613287403509546543048237439064220556814317929717771620842071008458805886754115529915565280175326301856813787581971575227334491082426221202486409114786609636928128509527116784828786720873398008893877891882194074891002927838537351173542931162710751821831998612668304943663578750614195304746313615348240587107944428937373605213429690715863114113383824482405747021848990591026308563791192648349390346052458689173587455669707704777950205902887002127019846617851044924799500160506448888885542594194113368362098033753128987648423310802324185220999051236281047813106298492327999073823315775016897889284399990223590190039668437467971849056513347473797115338801844357150866163080505604453370456853210281561653782259195601899399842700726663057087074530425810943520681868831811829988688843298347703283515920539985964446703595762950328886472197017480430767654268016547489851355925011014015971048370785995107038218870690728897983536924114623351081644437372199086195642155261328438993346870692028123236706418594451173965707845982940979352290525151420853920111174678841673506125568923479166206591702049168736133840199506855037904284455014514752827142197100246043901868346393400752028837475630820948302528834893874753459820398827052679661743707109118191089981771202820856114450467376779419869762404644407741222124394879492950928395483691356897056950370848388142970140078329886401391868614052151885157645400369480888403935022475845798484702983511181161893723302831384576521889186302008719643752717336023600192097264448844010176838303813515870128600006706335105564387100452464904278593502652130645505832732757963980467389284979703375394775806476853826834625399519270931005919081013634026751296256459092338898318385220044932026810519455451079816795598531195857175639798060911453154563891059726612827190214268672308226530679425846640521444042494418898524353220452439587609662290541380772045618963008729291257640086739244057354171579139969573184003769812843030594460789739254237841138331168151569976253491216261394124938896046322702848870856551857777641220693747890046659780092682257183457876329589591969051061245910036757918307359263821449081901926035084406729317134200848028202609372638002255479861628005467383954246654501434777575993863098136440634164547759379245653498994239494933015974356726385250760005337597222030195642125192136994646508942442048313270777392217636969818402855395956855548750420697669681040425662944856458184295071738161093406686435590337213759329273337158771201066672485634172848190639906718937668565620090795564592130541522521069953861887616311209268595999788468037268960526649034188134594870582937020653768059307740229634577007408)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [305892030851352330064142337,37488270086219105247235,37488233954063429869574,51428246235502771081276240028095844242264509990155628401565703,307101694414609309662912533,307104498734112266327629848,309521760077504773130822020,291385806531778500171702664,421300193014131101761656474308286766535608092510906130623491907977,1677075682668208464557948565369922405441932,272037974930653506043421069,11062084382554206565533878598488546586602905998,127330170293312930329193025286776543245889382651295965378767275236196992758745984855351743,418008782165133283990278273631145919563733992295756040023200506309,4697654128525196639179739024534520512053732224905200780494324055772403085461227517653936119925910134194086399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 418401244641780446166426546868689866943113402062490468853274346008168609633493082663346598480099883072972514785534479813190744026005356066358581528247436720308534985914112420339242721835858301681443603686790541155256213768999830354977011176392148958540238841903951239141674187221172604051313480104145605681470405219762052497211801867214308344009757755311079504554178271526901144105476813270576891450118315543800996704115445174259255227512230463609301907179574619781007198533982272853783361832113394523111233671403344721347725027988369321230710619312329622892931459911797373376427811618590330474237000500730364830858363521790694918102335163222999459582650742210102368381331522148023401290552075535848551847789109074462933125243969493022406833550635147531832810151316787735307800933944345892107097394776893513299968471933278269870530848141743759913566269913362223400012514691538873827507872830475442561692280517459167991785552271366807187042381564491528993227388824957864155153392018890434576256482386875361084582895467322832404307172695716063894189759059685027259713409053773048552606551692168061502851272963400499118929518999043067225196226648245819958243181982513928258720084636196299454933041603987774668602349481777302885081874954888526384943355584755056353624465886698142790006363817468661298717213036848929632607337396405550389670624358627422681358642462857662085104272582002791558148686128340909196145495134675492815401752239450756063400277106158096134116616389728317181983550529350906837122639061515741723853348702055391216427119364555376766327196812532512861698225461395406888693076595715851907808129671881556166250227092159361022364098773711730194450732922811705449645080040926941338214961385682851118148110036787964465909864479441104549902993916509359161657901944548215921679660040540078529945030100436178889438649505793042508036926586289714057058046281445327585671940775967002808280268546665545998549598650170342570391213625566270710779212024553391354446489740069339683564505215291311944764238312176083999970978474251528409976940654290785590784916894929017619741801462655239707726713092145317684500751670776370994109821905393302751923041800313816795509311572793448459143592802439594739254379316120417980519375031976536193827610254369052678279799894653155711092944314966564998361309036996087030914562280192130432645794899190394123522093804267847367923370337414089059212373482594473871298805980382979821335566494119505578315265036115053873520994525830452448342206029719568307988628320697091778123731334826930115575173839997430211241095237116791118761501297713544604432349482897026479343215680841786474274735225371413096597217139166674289667186664216438745696149487671267695341205090087316211962883705917781735167592138557317081721608329712923783617475881019681001722565207032936827825148946104786325961707549721240659344949142427786277543769027868168482459180)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [37487999806470862348843,170161792894518231618803935027899867698,25962128094038380723412692691296819,307103908294169126286336572,307103908240099526104261181,170161792894518239440655778847609791040,1238070616261937829774353146433,307103908294136128857907779,307102727702515411446604356,2515785545339294612911684526661,20771703229358122436918010466738761,2535608304364392585181377012300,231612230515225620054830915769286802721378601173634057788366972217255013556816,307101104244928345811133009,9318494873124470042460603706108570177590300937480368104024,75532316525220550016685889422741735352503469682507435230405223,696978713618045688164392671673345446290024,168830536004060818813296697948206211692,696981371668389068341547059902327607140977,249917580774117165003100735619352633971,51428246040947307565954799736064690142854239402138663862051445,340167535111875397357585212204189449626632498551288192445112252481489804894860,168832158596829110061288656220138218133,51428246052919928978675523896863399007960746432077482831913753,3451291170123964848641699287469379237173028663434946278466546437989371,2387027685648748032800162620413,168831753374544029395011693849220162559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 699499854418138839972554015077452558001079504883301377603845777419882992678417478227976047500119662387603619477141514206678348393618457509553381266303255394400096916674457697369255990193626474215679078927110774849474396311802145614150147353312558969460602737430512692955155441946558040246702485235815333954576083283851795074367958848806663978259781146912463769720575808055057746377079833625308270275353096848765415755671832544733860646061368988510244095618714760968581483598377780534136451895052230362154186692242706648165301713957029158133929705129782810940892887877421766750541202797814346693467492537237151070101285512232422099186544007673610874715887149015304721222800282710979911013387547945800696215288564307893583782659742109506339179802097106005899748202160694859937943889590553831711121896205669945646196418185500124652379206053340985427175778907024748059595096106714486272289698579101808089404526543267530054948518421662410074699391442335133350705140665158605370887696006252180264957627223194311074616959124465759866298859719257020084463561063399881052235730210396670804152920760121772896151231271687651700444436290807358495465609315167239012043666228978384130797769628030536456766670541932454134026672894705950811874865283698908652808758198756305017294024372726662598593235713211328388431059185974768518364176466590916394377644247448216082110331605780602578210422149231418164050565627454477424426165769701114838724865005082349718793920903555903248787125536388531228332416545786926940653592017824212843692921213980748000674535829519649751917559767020262307210569604927116382737958470728584356547672996603234849228333641891475583173468558028689189846679541089276263847903512717871484503722980011436160511362292323063427952895678741675605304207697491698316404468457139550948869735332350827438905186649485810249954849647805098088939385481089804401928752160992941470376077573198108950329133426915953144737435273079314614178510288238157573689674290126146578552277746827223195150148223741997887753506799579054561192878084914648438252579038144225789468989920937851768062249074260362555653226799482208518979853539017435661496936504448696231805097509316910340299055970251828159886945508750534179109784438011497790192642461473666117800037047863952987632381480783621719366696169281795195599209853186855105641220135438597555919146624150152537802183179276232617131338087483428955408753403479826640572365245327209026199159166947953575288121158202483905430530687427493089507209618594408395879472671423292827157189238987291827734063832511033226923601257987778274331351430761945643341927685611918425755040278549315490319894026471651644140461886022440352403415568549663740871050003037716537368065441416543884485612644510332156717418408680251404651640804114662499794102080060467624524887273717392028819316640041539401394614790147281486185060017054962803875387546098384902679102732440666519376844408509801952613630114037305)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [277164645317115212926848343834870326294,92811063647375492881827495481540941707226123248664,307101547038738132407690266,11419364614695528998662153336757037243980588061,28272977357804578743614370791229263518832421590787212587276901784893695109,3451291170123964848641699287469380567455907818146991705162847913682081,2270532774437807824302792218812226380539051,2371653599809995932294902049360140032399634927298679582016089213377167156837131465,1742414544708791612360656509048761370027210,25962128094038380723412692422665447,1383073046551945342150262412694983165289715,307102432500479064091960573,307103908294169102663558398,307103908294037161268225279,307102432518495661624665345,307102432590553255662593282,11419364614693987238426674351405990372829308163,307100217071630412880585990,307086197492080202976634119,20609245848266352927900875054163209,307086197492088999069656330,20771703234194119980543186956723467,170161792617184605888084858130910422285,231612230582528393516370895949023435589528057475067478273321822492664284357903,170161792745949716328923301324904736016,307104498662012866151326993,170161792686522549814126974983873242387,1383073045659113232943266605119985981859093,168830779353352309083920691990942459158,168826803951552391785102387333725431064,1747859058847246344423048821797030407742745,168830211445876151658917674997626971418,36750094003724708783389,20771703229357679661017045909054754,25962128096456822802563099506812196,421300191665523052812707432552416648291657825179230408096789472551,7847137499026441842904251662042589331876055228062651819308,3451291182377750168515642846131834764798757462713248211905857557800289,28272977366043550963785746307717345911527104621945293811850321922915870061,7847137521679895790850309843480867155284900732400193938800,3090490889795254873484430724294074564263461216623202008435803476535733127637378419,15543233679281477673215235673891912614721341252538332497607339678611015729309841008004,1897367386195968165218520123084075536163159197612305903545514894146201848990573969,28272977366032101530220401002004109431619173838402323115519619523964347796,3083080196084066636977322181253518538250125713084375207474516609521785425344898453,231612230205095722395456567883079542600994019635912930828293153839542633932274,170161792617184608101568028594304198131,1393965407391893353421241835675984120423931,212697087977147413321997399481073444350,170161792894489222121968052144856114687]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2324437477540680619427693687446886346902788849443413757019673678215403220426361117384891393949644455916740054640202659984122026405371270324197025425908138303336262538336465375215357173794534890111815123038848481313883375953720418133473638011488032052431452205903514396305768849581360724609832473853872546627963799945561385161606244079974961900900490922496002151456137634204712661999339599451512039992725826825402897156019554378885578457596149264217916306062010453079282830732203504980596937073978382879852946445694746875256425218428313502893435933284864051777122818548213632083297344199111005899511207884100686425281772836285070442217442085158235675021672725497209444779603723953615452096227038551950873642543810018029450169522283669721977919973678863371850799774631473412909549239963760034553165255794996261747427371884185598064570204324430853549526244805834830550692797829963995349317956040888029876105513643678805981130680411178386280407932003118069321376924259007455735281854818695929890203200343880610735431985024870755005868000995845438849995728088522228656846380712510852029543211407682970430012109927084393490948611655184483495066412576269166244304287867359851434281939566655073367152910443031434356735229778523974187347395931116920677463593002268393468995608770507802855297784149735858310410260336447120143242522357035021189210063665100238029583652963964710318065252479426815586198611115492300116947575838022640204704048612681781235486363130604526068707461470287860914040910789313991386264840693223007139721166068382429753405504797523073416822972983133917619732976500783622736582683902352432172278628828184678913751458184958675695642000649908541602718196975354511385263007197714652337681974525624692256825659999233731594895170785843211032711232857669972706811711239573809296498075883350120757689986286367587372003959323871176782341793545151734592407931988900133257180980314216211044941533867357216019312938306506582011434136050046957187192885812455234197571956912008300063849749094852777000403641401820047729460351183052516914246931402478839862398680483418149907044630229581402734488485699069772947643454698490892933248167594548196539885300735602517846923090019833266430731003015232020766990111565343928497121413045871714274571192480167869005599390509011821623025192212791193446838650505103276142700667849877119318091193781130995527284103591892489991021051337987474376508169789972828767429078505498424096367001483578287639459016630658476156687152824545433467877554075725280752111111882773769828303810238915927467977093449163601728151500794043672069012628279948947352330768575928809228928610336656930373624692738164676189495651882804657283613233602051324897132809006360513186709012898040445650920429633858121314266423462261539141171440105460256431321214625301835094976906606676892740820178694555698664736589795355947018242625887481054615878618591152995542411114527005872271094127601366319451693454089457107809086705720593808067801317850481902348955322111447288217244746785284758044629569816847119823973553235634355334789283876333836233486166009416678978891652614233195903338558)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277862067006871891211084016448474782515933861390381393913]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 506 s11 9728 (Replay.Compact.unpack 506 9728 131361039219253592343257614524256183226096872792480181223951426757864709170168046047597695385956332845031535700650153299555904495742522449511573202518005125130390287153726363563371964726168486393934607967515376934523787307080848521934918403204995956689840544437104618126470238927182101584019691676296961943773897585896139578715736951484892420930050605509866178461451203727470376148035466176841226162517601792174554949415645557161924773961368255335325399247865650372030085198606018903688217790061538247679433323110723232797027937371588441615390635213764383849629742919284669729497076822432694660134745319229261058457243474023315032540328050789485788020073804354772087935489377168052238131568141168266186044088844066725903116747715649590035275765914750707553179413692485085104483270595523500780116148587096734716293915658644763566926285140010429586004160045927331640603770358449777039175380284602710637253190111516668327731937767917433836543830217540444680244565665081672213060610101574027894536413225991687462505819340491777077946188085145919904378206193588075139923223662380371497174848163581112076307757280246073502390358396803167333496022855917872132700819839358111782288029081571921924377887431030503333370156768821543423882030132104523012713148611707689850893230661641133681714998264979539181610299584779564978231264825756107153528846600072142638943046519361536851864678615382927831932076351515311746161459193038921533269358302991599708617862292720518593515739321389390253575274199962109710113437906949944834020001509073431149324646001997123806405935372479754228178658954697069208480824220819244614031541250990488599808217576035490961714393187227707413581263261731699097680073605369395086233731909838232189835834155155768747239566912166819296351785103695034555540301584101270422176199864026215539443103982922959552802923674058295064194502872238888543457180025727154882147786858161545593288045814695250995404393230990172483405673136356453728010368026045950457069358625285582961622889824986461691595022124262052331530586484986887519136557231273779535572143652264031604971919255361085645506630008785381398771482736534143543540168722783334736824692377177994455135045929531333116574672374629639837498605204199680948118921358825556975060515289320359266846048324149556100533586920350140153354079641977788308181050871687932700691944658734432913409012589502387570440686753369500001204678652307622552248821368562794632541647277149407796751411062798374647609729110476343482600861601943627590084972002468721915594070680183538429088663905497600842662162273344289096719595262095322375657681278101102890364404734247779692216949335866461516924713778809124048434480570111017079248319803993571415781282193697979309188481484310081766076174444089718689448208925507625464697808141547696607794085627076)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 144740111546645244286343103743898203754176352661046407892534013801591134486528 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10233
  rw [show get s12 10233 = 144740111546645244286343103743898203754176352661046407892534013801591134486528 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 127 = false := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (144740111546645244286343103743898203754176352661046407892534013801591134486528 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=53 ∨ i=65 ∨ i=126 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=254 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (144740111546645244286343103743898203754176352661046407892534013801591134486528 : Nat) < 2^k := lt_of_lt_of_le (show (144740111546645244286343103743898203754176352661046407892534013801591134486528 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (144740111546645244286343103743898203754176352661046407892534013801591134486528 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=65 ∨ i.val=126 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=254 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
