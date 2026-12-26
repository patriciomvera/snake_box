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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20342374440963) (leaf 77524764762243)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 1138699))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 7527046286980775231620) (leaf 25840603766799))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 29139004497941))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 117108257235091)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830433718291) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119309428007063))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (leaf 50029859676187) (.fork (leaf 50029725442067) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51129505521685) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 52228882882575) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (leaf 122606352326807))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218043535) (leaf 8191210140627843104910))) (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 53328528793629) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 123705863954585) (leaf 123705863905425)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671490523280)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528894275619))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 125905424130211) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 6641602578041397330052)))) (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 56628540203047))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 101716168335525) (leaf 101716705222823)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 128105521160357) (leaf 101716705222793))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 58827026571307) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 131403519221931)))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622097))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497320592))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577)))) (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))) (.fork (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356146207))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 96716463925156082222497824))))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 57729796874311)))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 51132458688581) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 122609439695047) (leaf 131405532717255))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8855378520966094717072) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)) (.fork (leaf 121510599237829) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 48934106488855))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 9150593986187843141784) (leaf 1794139))))) (.fork (.fork (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 8265145767599913156766) (leaf 1843297)) (.fork (leaf 53332555800657) (leaf 53332555735073))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 128108474425509))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 131407143526599) (leaf 135805726941383))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 66527500738633)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897071)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (leaf 1974385))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 9445818464107210014928)))) (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 9298276040562678857908))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 65428660215863) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775325369)))) (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))) (.fork (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3178761) (leaf 3227913))) (.fork (.fork (leaf 3326217) (leaf 3211535)) (.fork (leaf 3326223) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3358995) (.fork (leaf 3211543) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3391773)))) (.fork (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3490079) (leaf 3391789))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3359023) (leaf 3506479)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3195205)))) (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3178841)))) (.fork (.fork (leaf 3440993) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3178857))))) (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (leaf 3383707)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1105931))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 1105999) (leaf 14227767303)))) (.fork (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 647179))))) (.fork (.fork (.fork (leaf 1138767) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 83572547584016) (leaf 86871082516496))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 116557896908816) (leaf 136349106503696))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 10201194520)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 92369580261406))))) (.fork (.fork (.fork (leaf 95668115193886) (.fork (leaf 10603847710) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806)))) (.fork (.fork (leaf 138549069316126) (.fork (leaf 95668786282536) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 11677589550) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 14227767375))) (.fork (.fork (leaf 15033172047) (leaf 16107044943)) (.fork (leaf 16643981391) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 131956697071716) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,46182978195470,81369497767951,310099059052560,362875617185809,362876690927634,362878838411283,433247582588948,433251877556245,332092513292311,340888606314520,464033908625433,340889143185434,464034445496347,393666775060508,464035519238173,376077273894942,376077810765855,499223113076768,499224186818593,19596021794,23354118179,27649085476,57720213542,62015180839,53959954472,62015639593,57718050858,62013018155,195732667797549,230917039886382,160547220000815,230919187501104,230921334984753,230917037920306,459649822396467,477242008440884,512426380529717,459649820430390,512430675628087,477242006474808,398961164933269543421546554,63089053756,55033827389,63089512510,63086891071,34536232497912903700545,204529834561602,169343313154115,459650896138308,486040249208901,486039175204934,521223547293767,521227842523208,486039173369929,521223545458762,21745864780,25503961166,29798928464,21206896722,32174977212080062009431,195736424386648,477245766996057,490440443531354,543217001664603,477245765029980,490439904563293,208931637792862,490441517404255,486042933760096,486042931925089,490440978436194,481642737930339,34536448719079703908452,512434434576485,525629111111782,525628574109799,543222907768936,525628572143721,525630184984682,521231601340523,552018464051308,521231599505517,525629647851630,525629646016623,516831405510768,31947657329,33021399154,31410196595,31408623732,33021464693,31947067510,31946543223,31945494648,33020809337,33020285050,33019236475,26576785532,22281818237,66311590014,67385331839,65774129280,65773604993,65772556418,66311000196,66310475909,66309427334,67384742023,67384217736,67383169161,60941766794,60940718219,302267762492004626020765836,274910391472269,266113224183950,266113223659663,266113222611088,274909317206161,274909316681874,274909315633299,257312834621588,257308539654293,556419732115606,547622564827287,547622564303000,556418657849497,556418657325210,538822176313499,266113761120412,266113760596125,261711418069150,560817778692255,547623101763744,547623101239457,547623100190882,560817241297059,560817240772772,560817239724197,543220758712486,543216463745191,274910928015528,274910927491241,560818852565162,556420268658859,556420268134572,556420267085997,560818315169966,560818314645679,560818313597104,552017925607601,552013630640306,25962752060549764190503218990452916,3723878398533908715133967536310,290175846595386507745562808,290175846307156131593326778,295012731564574974149791932,309522645737434884140306621,1851340786573205404646491160354512563736767,311907879299243541086212289,23909610725211147210946,2416152772,4026765510,6174249159,36780085449,38390698187,40538181837,44833149135,3490025681,4026896595,7248122069,11543089367,37853958361,38390829275,41612054749,45907022047,120960507810016,116561923903713,116561923379426,411266478346467,402469311058148,402469310533861,411265404080358,391704363136410020340699367,391706724319651455163306216,31289353326164871090409,394124871286943072905269482,33945864629959086248171,200133935993068,472847183614189,481643276636398,468448598135023,508035851194608,516831944216817,503637265715442,516831405248755,25962752060549764190503219527389429,2525699939344351588937154498806,25962752079892577304348280902127864,101210296570,37635807919851809476860,111947714813,86177911039,114094936323,473913975381508598435877124,2476177510334555939557612818693,494455678061052546466844935,3644784427818549221701916823817,3723878398829110705291095970058,22068380863841420033864592079065362,295012731600610359648588052,117296390357397353511685126152612004619517305622805,2476152119350389026210031046935,113021456664,82956423449,116241895706,116243075355,301056917940763964056211741,24989077512599129068293972283920670,2416744296976998214624686018848,291385511383846930658562340,20771653705709708026163038458679591,295010370147117758516138281,85080409585223917500413821525277937962,278084965896596592349352236,291386101679666085457367342,113023684913,110874038578,297423793991242605182685492,308311653576219430940381494,28042366043830084112696,309521760131563357258617148,102284431677,3773395991840173693419877044542,478750269027835068952154431,3773396000105323967912179667264,696981373615926277934134157719443315626305,37783490022612003590468,301050571450086497807700294,308304126367774272855937351,2525627403204806843238224007496,113022505289,2535609513438380717716632736074,37783417958417406103884,470287788290532664729211216,470277161668759962972721490,67797605706495997883648211980384342358,309522645683378482124132695,102283776345,2416744297419774144189433155930,309522645683402684265075035,20771653687573164220604610439745885,27009186215327559356766,105505788255,309521760077484981921517921,170161387157184808187556202357419348327,3763492480381354750471275680104,309522645521242297663721837,111948763502,301056475002715806500065648,309522645683343297752043889,309522645611327497235796339,309522645665370692764242292,20771653708129330841086737917317493,37783526058004213338488,102286004602,37192671763905632932220,111950074237,4129922732009881355041239863678,102284038527,2535592586410618522293267632512,309522645737421677652578689,37634727005355653271939,295012731672674566863458692,101211345286,3179184781543543384335481311625,309522645665377284733538698,2466266734841771506305476989326,2535609513438380752900200042896,34536232493505190302098,297430878405763610013012371,3050428136091370625695795515796,309522645665335495506235800,2535609513438380695726400180633,2535609513438380695724521132442,24339961177118580650671964993720731,2436495720376259463441191571868,2466273982050450724810612576669,36749283289814641971616,302259202175839138057359778,309522645611292299977789860,308303240906033336071000485,2535609513438380711117683921318,309522645683349892941975975,696981374102783336584288512231770889916843,3763492480381408740881655828910,302266581756288516842918319,37192960000856571285938,309522645611314291016176051,37193104116044647141816,25962752060549764298607202233389499,5397395638355251557166957296275062692178432444,3179170265135377921183987667389,308312391481982579375968702,4594126867935236546,24989077542822864908519858592584131,70456386216624323759461067773664432583,23041728506159402222755218484400584,309521760131547963826409929,111946928586,86177124811,372358007887384040822149581,43204940494870398008804077117526118863,2535602259293131199580342620624,115170382289,94768239058,2436495720376259463445487063507,297423351269384840449135061,3367340786149004507199608328662,3050356800613450082208637424088,30506011840789780536677421177147866,479948568225676996370371036,301058541254246842370396639,297423793991242607867564513,70457359891139638563532955323616924133,110873776614,696975387951878086046353748768250269405671,3060266366442401038075685769704,115168023017,3733781910583005487027845075434,116242682347,3773381483992360453135567294956,23204007592447390939370031166296557,1938453072505124126963317885607733932200430,30830530399284500837764636974944752,308312981777792938081489393,302259497341767518455140850,4248764971648702732978275488243,114097164788,115168154101,2047375332365407694500056957029573159162358,27585315141253940271372237661835768,101209379321,30830530399284500837703066202313210,3723878398533908688737902825980,30830530399284500837738250574926333,2436495720376259463445486866942,115169989119]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 263171364244936922638097697623833403611161794897151850597802969311011436327912937301783872054973399064823360089296576086478992099503500548392517595947812997025441525372800937461949858840090545331758613026316003337597564665006980732823333746003440525435842009210327653683196488740448664332528566699590332199513977759966462579093294799446470125677086254429536511006480897585273674704470547696371324817412285861608343292381225122829955572361315838678552212870222548628009194141449451381606941123046752882771106249013710563064437403242466055177372528059683225982715410617662102196885339608324029208955620161736068638548336714717705742234386711010824065217955794936277307578062629929438131014696975007288896033145357977951763820644730953856879277968096748787185588505164371967338453050136854672582194592023457411483442728811835766710063668451757779647923768799418294925490068167783531715524752227585392310822645248128542589863162988918989576628491063920543283935966587809258624004294199841469152110290831514716274496928551650576787431221520243691453201731501883259769028036622081751706878519260645081108146843246600733444272849101476669957332046775646529318028446045177291140394549313469294389628889454165758670742263804124457089088956500153361423102563972452248701093339244049749316128204608750044792763619843725535784323444454460075322297882450187914125488131456588073350872289528178779524684949741228996593353921750719390427037872891187251689601547843750231797333082763240091229345922242534562766408565520938846929037299117010716923259891288896438069008521461380658672607288707131144685982931217850962937688979726875482173756647903232605381453368239634129542631295247435036817075391650734784098978101501187900867751425101400190080246143236464827554165383570774435300232452177288256508838997552234609388013471536511146315800237065653276216219335981057585058137760006982667312238135768208924329856911154529694571912356635340261098048513998320958174624259078875588757777124121919562005582692314758215035368561018938189735071368176469074412332772038862153332017337753246826123885651724241303731299521795769206328733813595141210234853295939674193306341971000002650216873817082055100903066883882431874826085891344521198620794800967583227407071447112970800331807322415069067140620238335999578647840815180423457699985312385745329358962930097338829062692216794182164976679355009633285793438706771900792823739638251356128367817986198066055196648705427747614136037411135518061266971803363526905465095352185970967792916762551451127288823735651506922430830978419724809452605193224716628734802886203225680669148830256257168670644953695733095030485840669605879712961666012754465054882200249782688402540051584764118436333356199643774779658507157355070822884760410597184303205140171963400840125974498053475777913369346733083119816531848909935414556624938172306254575145456650666166666666349466415598154575216777856955151580772413926454737353508877932811861968050446747539798501517036547669177942430792400989964833606694646866132395675960203935785438343871707217815966606382250440039854643491976140284856619824009282339585680311484798738377281952626069820850728537551517803784663260518930732003823470276760438225445375025557305867257629494714436349445859049640342569082588355174149638394825342501816683892021748727306186732635693820536496762654643918375003942797721291552050517226166562840939384202777164530789823020256082825601226064957088071366696218214975000504928825125056261364803781459596460284588323944993734188275479186399420872494201807278090039681476075139863720449130535240979726995960572530952859677612927994017834856251546434960651469832038821409119370124961388942099027742071862204357441505848521907020803771542702070133685157946343065061246946189378128107601858801176738918581694368741446341193561233513822525133648368233958395764404075668837664122828429761945148411954396634430350451842578771607762126669962551244755360198064460637780626658527425941078429185392958844456257777770513852632880276201045492444835491416632965570622907919160845262280342212954382379067902763838920185216316600788691097448197938428556151679276745160086023337366426479588741029052789842653970633678768538508648363961793402432321331679220467532343102775109878715490739517633150914633466840822760337894979567604219785277631587077706712782733312002)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301050571432061101766021633,25962752089563983969367094224261636,111947452941,86177649166,3179141250915274771736566305295,2476177510334501825987165655568,114094019089,113020539410,110873252371,86177190420,571742174032912832430850755511723606807061,249922448552422044946299815446302036506,4169536812676645655884194386460,309522350535497504375312925,372366714822651027402134046,24340010715273661904777133165548064,116241764897,36749283289818937463333,309522350535497500080345638,1388515571635510650633607840933509720117801,34831632655246777520685,11374708673137828921610372728881611745115902513,3050424501049698372594478256691,111949287988,3733767407458171298338078069305,285340734711801393967174216,696981374102783355927101626065837685215818,3733733552221550857218802979415,3723878399124258614864468775514,32470161148251430589020,99063206493,454574999821002989960434271,37192743583977506771554,696981374102783361978372380764608531010148,3763492480381354750475570647662,114096771695,2436495720376259463439580762736,23909826915584906826354,302267467254038449236808308,33649779844097590301302,85080409535713575534610490663407587960,35420667275173707649658,36601258895891119215228,23909718829193849737854,166172485690399667443894345174160052865,34684040540910610682499,33059484033738884518533,32321614270791040504455,256314707179050564649095816,83086648750900355681845256565642007178,297431911243254763545629323,25962752079892577412450068075025036,2436488466673677744489534001805,37191554706249824998031,32026394321216353145489,470287197922664710911758995,459410703171527897864082069,3723878398533872701722326569622,25962752021863695313052498836492951,304684728561435151883965080,33060384698677232177818,20690524050367925738105448935133851,20690434893295736751630762505671325,20690434929567939099079283324687006,308312538371311057997337247,2525675764665116270663521473184,20690434911430361987699330923598497,20690276453897735985098218466644642,20690444825833960306440382934356643,20690524053996474570777976478306980,1393966071681323227816196159633080719708837,1393966071681174653246537228072486766318247,169497097608493557199087528651195683500,169496773119668597587072937215399170733,20690524050367926206488614327751346,30108185147923100734132,32173968282603196322485,33945143970446965805750,34535439789602838221495,31583672463447323906744,29517817253581004346042,309522645737445879256584891,36750039967126250623676,406215605132538870822867645,336094070185633119124132542,319167042423459685991584447,285340291935918021595534016,151133585431458815287268034,308303240906033340366492355,279289906697023172663087812,3723878398533908715125376586437,3763492480381408787059264885446,35049271596843900279592537636475591,493256788495342665231176392,493257378863210619048628937,4090253029095270880087980479179,4209143638755366494641562391245,115168219854,113023029967,475112864947218479671546577,475123491568991181428036307,106577564372,109798789845,109798986454,2525680600958762597132964565719,2525680600958762597132964303576,2525680600958762597132963844825,2525680600958762597132964827866,2525680600958762597132959847131,2525680600958762597132964106972,2525680600958762597132964172509,2525680600958762597132965090014,2525680600958762597132962075359,20690375483055364093587541367329505,20690434923520948349390341379986147,20690514151683462613727934924198628,30255578934535570723557,34682797512225863111398,4863988760683451113,4863953572553265900,308303683627882308738454255,308303683627847120608269042,308303683627882304980357877,37783417951811477476087,169496854259216580236945366285227987707,1198451700629332496592531133183,4169536812676645655879899419392,35420883269812655395586,20689909975282580537198839435039494,24795342688717003559691,305893801810869576514278156,291385954105665107338072845,2525675764665116270663522554641,20690157568127469057285643047670548,3819512132756706070,2416735833167861145145346495255,2525695107773648276458404778776,2525680598892421007300298117915,26043881732822558899625518589285148,308312981777792936201655069,11374654204028798420775458724212060162083001118,3486308759976618438091416277791,167502525477800362327216208234809529122,99064255269,2476109802223759500195002422054,1388516236492808304885672372986581270860586,308312391481982578569745195,264782796933714012697236269,308303831273901288814613294,34978161647371867460399,2416739461273719729718365950768,2436488466673677744489534296881,290175256011325970941252404,166173297343346817027320409715485774645,160190797717480926928280161294508757817,696981374102783355927101626065837685740346,308312391481967185406956347,277154422952952319775224271699651990335,91546620737,277153449228916991009379161167478526788,31583672470044662272837,304682365432396758633714503,3842681951956134581177951195976,24989077562165678022353925388538697,309520579431788082558931786,2436545287220307378776486646603,279289906678997778231399245,279289906678997778227237710,299846662153940440689709904,20690276453898178706955987495883601,37191933081186291553107,5174273840196140618334971227265175119138001748,277153449228916991009307096971806905176,34535493832798366831449,36306615475246240863067,82955768668,275659880251032605258060637,2525684230097710927229972484959,37783490024808610927457,309522350535433726526886754,37783526057994817868643,26043881727984345999176293940335465,3050424501049698372588841571179,22717170333585195676965467746669420,26043881727981984815934859117728637,4549874753373461475668332866597104210155803521,1125473186273193690495435806302118689965776031868654469,309522645611320897482625928,2069121502376488532258625379062502541661067,20690365592833528667957867938255757,169495231507966570466725913925148414862,295011108088942715088802703,11419370059877770550689170370101530061378360211,20690276453897735498700655906493334,2535609513438380746312258524055,37045314008291889779609,2436495720228595432264582239130,2238421686427551918456736682907,5397357526731373475494443725714463767805498268,295012731672674566862410653,32911838036754411623327,1851340786573205401017204944316600540599201,295010370201160965587342242,75529227005228871135702049142757231277619619600500240580481956,2228552016921805888008971621286,11374708666489579354168457000366527817269318567,11374665109681999248355989831126492074232419246,85080409585200949090504828480282989495,1388516896887678726222996641882120607732667,1388512246374733717622160992943907962819516,1350403942564537833399225782042702287705021,1388496959441267902896583670472919889351614,20689909975280809595744359538627521,308312538371311057997337539,2436495720228595419067758449604,277154422952952319775224271699652514761,1388515570986384362061768571312693608158157,297428959638095568348845008,25962752021863400093072131648689105,20690504250582622977139904667128786,309522645611320887280112595,24989077512599129068293971209982932,302259202175839141010314198,914746799889189085788320324952080806712279,295010370201167567220511704,309522645467170511610942425,25962752060549764262578405214032859,252563705030938630862013134181615440860,28042438110221288936414,680641837260320210849177688211651086848993,4120019202840044132796371833826,3060342529211758617482721498083,1388518230091492301223247839966697245545447,290166990302589734903616488,2535592586705766480255890494441,93547479514185142738961395964931473022974708356075,696981373615926269470915442552304879703023,10142403264407387126731452154549232,11374665111677220861871748348035168034734937073,33208084954392925541363,3763492480381156550297638573044,85080734113695610434880810926968804343,85080734133492979066594167933251490813,34682725476627695506431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31479355575197741086208089010509806986609074850331591342476948357148795032451605181980601459334424511250284191724723107722503437028945522555253907338665207358703167897733363137889505074389051100697288051337095604311882401005088476467875007883181903894550762313978166671399737419608331980259314935630628600953022155864466884419954448386695880484379739475711672832650667847332068511511419130644423004128970894567959863823908680851678134887768730599975447682076172056954733589186659715531816497997966858405714506182089528605760212145192120237180234267915511418079506715448994260863948523993671922060151699286646520378939509931741729606955401959230928274427023248672100598459568717864275735146122323008944542120721748942034249488473525382694578017647011047596245429758390322886984680811616427155155696871068023811063885809281480520151630852588197840448107180030212006886247895879369838804619808384736248534205586129445604707644624811794547307555390187845934721632665142043281349408095013561903187433505576574220430475671971829811461734894941423991603972971646433729940134648656434926637571783519507555690568511836884698072350725548547426748747398968723362772482876619204285489495667284231975952191155044245801657321442749984141264715262538489711898486538162680824339432348046328472851303189786042893965083743217988631462117892223739582666692528818280318204130957648076551124421609584387051219548355619713939246477312697720578593478129033269172563011385255153856148124375405235416925041240402024388753218858441290002273770069948322542684282680508762648091784484343443659841717538209379935754585179704887767945893571163146788539991171281487467168941115839140960321822395740376815125829302106415977989622837635001161734319986691432203449755945677449707418051818117455975463655587708509220683549955059973229556623610722748257814705261096530760252012925850487496893034267039952044092407372982691512229401076219555868473290329939541286966686077687727668322331008255039164731377867887368459607693366811499272181137871524452671385790069737062682639142396358439856053918323607857975062914673212333785870378181925435306875090466007566383410322652412336384081118695815171412883312695901423742079173605376033112639960248508369094354239864768634521784708657743998879273352319982294803117563871874804167889685224166976543705983668211635420566866920600224046475891295998577865338280942567343323790283312540261172987602759365826699730970958202470579049115447530082079487648265657692087858089137643044931926835261812647976262020759602959070635508602456327026739367221251460773899168014153017895929898562363586670551079196621931713413914025746978685128540317570318277486484044061576925612470278447276546920898687719232495046262762532490307334138359925935726147048563462219416639417416768805735131826712179215399107430681557093556709645960850289651714055019944181567244182273543025563440875350589470675137503155259908343640863354305137302687666828824479705485764127651359414273748174121905997253014653356960762009204800567688954587422084044628766021022224610474513130514818765585605804822985108956036036674463650613001608927820681560297394191043310342674425819207538450364749225888032386387206831413696705961366214212999444129580981444411385248472890650991563850676058948249452874854129605335369158170929694199630683674147404554716967555335342122017697260177370575585449427897585084021205835505615780463637414105307139716794322050499011774325925254856281160785821878599759226289138886980017335017361581405549177223654689316934795460538704327386477470738651090498915173960864688311268111077567144182819272804647960248707529383151404036160543149209763285097516828838652971418054126646894316989166201898669663738554614074313714796872754721517689100482434383479092361073459292474622712685335650922715493409120468867299570941421761996642015460658127264594037254149298304658673012705138)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [11374632439914209446384323556419604703181214722,285340734711810198651147267,85080734113695610434880810926969328646,259947093583189105867265032,2436561009897618968197820126218,276876482852898333780481035,304684728399065841694839821,2693894148418124077380078539792,35421784130496021435410,309522350427382521721099286,229723062631075845329589272,305895130084535885419648029,1393966071681323238692248603300462378292256,4143813095423579169,273244834714925284021343266,3050424501049698372593137062948,3050424501049698372587767829543,18243686561005654557808087485114705637470835756,1065681701128784267321395332142932783121537472054203443,2832676409492885720764097696822,3423140386208715834,20690335877437325262230518394721339,20690524063668471423505368581608509,309521759573011450078991422,20365421138231644363140675460994112,2535609513438380730910772794433,35273309543754053522498,696975391846130435672271264922239427548228,2227012519653604516969650643044061765899333,80808416326,309521760167585557207356487,85080409446566169586263853060223276107,299849025120701881922098252,33059303711606328693838,24989127097901136677734560738088015,549939509884731427354822205739844720661586,696941492232277942986023552320022304396372,36749337333015270102101,309522350535497504375313494,1393966072005901217099486115176491118335065,2456268905473147156973986944090,20689909975280809523666974291399772,3763492480381156539303864472669,44214974365898902536844484252674918008472383722591,2535609513438380704522493203552,2416735833167915194939288622177,20528215254729396253992505972135010,2535609513438380717724418380899,308303093242002159461766244,297423351251352848142472293,64481527938966921497869624522338571712732813491945415402263672,309521760131583148199023739,2476167837747515529981718926460,4120019202840080170391631828093,3050406367162404153156858975358,3050387024349290319090063021183,2535609512847994848568916415616,20771713134087214659384079620969604,3050387024349290319090063152262,203121970107112593835693191,37635789863667294770315,270830670784978366701147276,763336468449536744883698176350077172529818774156874894,34536394557122156008591,43204940494870398008804077116720977041,36306507388855183971475,23041778062448813709110373809427604,2416724952687964710671736804501,166173459731331928607828339608989144216,297423794045288006176937114,302264220284781517201020059,10225109599637741990550980380364518357369782053277582628010,238184952586128548187149483,20203657036208627144682502389765296,2535607094700991528149591102641,31288416254140858668210,212694653870081251430629978591428777139,20690524053994260475091571724981429,170161873984518386304315128464988640439,302267762492004611255801016,35049241881443712377145271124759737,256318840042486368486102202,36158356792969037354172,295010370201167567222084797,169494257575930714157374182385143387327,3723878398533872664338930373825,309522350427347328759076034,22717170344465970757331703403484358,20690563677750318923542118097589448,2436545286334863663240038782153,34978125583382422361290,696978715159736605054662801764389818602703,149555675508627120747522684244203803858,2525695103493445145635467236563,33832128924828120125821589575046356,3169263123504034417097611056342,33832327020619486815331351280915673,30830530399283172329856187434964187,11374735898385395169626638864875859078008739036,13630789516704225927292148277974238,470294576908542163070751968,19797899940475415060339222150616293,20690434929567938324451348102485223,36601078573765005841641,34481304692310739782947567937328362,2268149173217337386396398392555,308312391481989175639512300,30506011840789780536712614140744941,2525620149502224913143017247984,10142324010852117916111627854058741,24339961177119318538453712347698422,1372183347169914163839232727962813494891772,249922448552426884191353136115234936064,1125472090146976587334541048940471128627731409701836036,77466366885723369278095657106457959172635198100799,279812878904870586479869875017007011140,419654285864086360481830154076479047862017040167943639984161854944,754352615386809951324656337589671562801419963698419174,23412772774909990526908639832451325961352763188439929515047425045126321663]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 256319832171359869940599299257104445461636197643926695457842750208219149418408609187976703418315259066365761342142842689756557420090858026802010144090766713341747910336647082466608228003166654298848221422836427640660420875560565338838110768283085246310215808266822108778671479197293364296656336693201579483727204255115115592084695482990759589705181706419357689456931091026518276387286726800378294224597472932352435403868559474355392492005763546603858296556862086182493519769489819929933292246479060152495376480900203732665618174452694459002412043170231252738830219508706104560638585150109029982990330435197973043957701271447549220253577235991836136205979086463914404284157928570594921569519513595014621768041885971415257271014559422726931138118265185879061577620860541662398039627260244100639169694512377085705473537855261551486396123251107404564834551140912464721922491246732639831128503680250536320212360966197401150897250427668964144706775726733318912428301043542272200691292589079250544544648946075772344308769911646678547559510932112355638580378423214204487246610470036643047551158027501614602309640510014904957216793304528322024604417835349376999721378850755159434504591683923967968318446725491646458958773866233774832985977781129153196797543605582655989635082629167816523418477019339157522487875989428610453559831576604972169545777720610842252975660715479428878941368542745622502748708774773181752128598198902729934403779654773850559737252274722756573226230896809456076049278306854193450721968431836146634841234372437975971060138158611808747643450496629469582694356176375077458637190004325799670433915398680143969721095040289921350507885291357220010068913429783042563866162455444255452373175599405520783253263127955796081617120885035503872031708372185801968216092732565484960414258816773077212547528775918239402454752126524848654841266350315780497283425733913733436588140288697934684712148641133654347417238239862570395049408241219778942980845243392574298026552671221870523677308728858369644652275333855420354626969626154837678384600132358996343631306560116263615879438274201117516680829508120768041763932878207074969212443606377618944962620767500204419571794020703926465633751072844290299613329935144115829794862125898997519785836185439756885663549502485294757266744865655258911816008092411027928943387517068179010483939057364082117213928212204470728116992655521952830160660609766801248958044705904970321207276264183960179652784269101338026990610786395695728690726530691183143939709768460598910625382382297409871304789873064419539112516112451704326993943449474840335239770733266295109203205875547088958753028795443433242886061968214465354195652897175656543681946146791643790016142833122050464062583721523319939735360836393669984753348602240529936431243835946741760831801488593573577896476624795102227455044327893710149699666556044486926965350884314968127201582022551079205850106924290599194221748109474237744637764930790149133757314499617286205339464805355583059622670065535000519945423416109474765341019775696308087191070008892872504435092903982674941739961506527578162439020845921677875464022226169602494848027807002543864096389175136041151630153337048979036260001210012143934838806876533214164313524522670106928016974017339911326338)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533818590357076350502,763346700745319030560045289196226200662065269198198317,362693684952237913229596207,32616690140372225660465,3050406367162404153155515979314,2297888753102746234897924625971,2525687857612427035717242426934,1388515571554390866167158173605209110681143,309522350157142350796527160,11062509097488693951017125307846814380531062330,33945143977044304172617,170161873984468820345710939664747959904,304682365846738904432776820,3060255481682175350000681490040,2535609511961596273141825115804,4017553956854798031,20771713059125106403545343357654745,4594082886394812123,37635645810052944598748,35421856179289668884189,37783417916627104863966,37340443892473248224991,2525689065948707453524424234722,20689909975280809361526392589784803,37634745028553745962724,169496529740662921219922772770501629669,276876482798848542256010982,372357417537512892522469095,2535609513881102575493447620328,309522645611327484350404329,309522645521233511772428010,279289021235282238562309868,454574999820965605759784685,169496610751428862415634980575104931566,1388508924521728423871580789932433114044143,1238086335987229865071686883056,2535609513437822187798076266225,3050430545678742395942117086962,169492797272154650982860770010588190453,4129922732009214690340228732662,2268167311384726566704895465207,3723878398533908750318340183801,9817805478959668766838805465536250,33832327020622881016240913838642939,33832128924828120053757393903425276,10385831800987052239343518724790013,5274040587752291319977939710023422,20284846158609854566378692655388415,34156845569442210263649387090319104,83086161774936595842370646887915394817,169496691514600756586147933799960254210,11419370057883928557002119546306631042655786755,67131287827721168169719828957738571524,85080409288071160260177547784528467720,1248182324174529051580930222212465619796093981994129161,305890702577699229794440970,56249648879454869873399445644853802684448385757524841507985164,276871612173775768615229198,93181836479573157473000050178228349839069296138002,93181613428560375361113286810290031905751706048278,85077488393296385530404268844738582296,1677068371670753600593998911891938563757855,309522350283243140362934048,11419370061872342770481408254811081077880100641,2535607095586705494857716995874,308312981777799533271422757,2535609513881102575485661976358,169495231398991576725942474093935925031,20690325976334420130755793291253544,2535609509747968961099659712297,309521759915322405422929706,309522350085058363916130092,2535607095586795531661597349677,2525695107773648283055474546478,2525695110135119790055116445487,308311653576219420471170865,309522645611314299606603570,1238086333625308026694462641981,37783489987422799664960,2535609513438380704520614156097,11374686884429682032209631377652180895551330121,3763488851832612035582506211147,309522645611292308568741708,309522350535486500937537358,2535592586705766480247299544914,309522645737445878182713172,1388517565071786808872118071954096317994837,169493933186131285987079646092422485848,37634727007558166058841,309522645737434879845341018,32322569069099636365147,35421784130494945859421,1388476354703482058841694996425364117362527,3179184777706134175465432160096,23319422911065019684706,163512407106055497606972960848680130403,290175847388020042164213605,291385954105731089848113000,309522645665377289028507497,309521760077484977357625194,2535609513438380717723344639851,1393966071681323227817524595422365449656173,85080734143406172115689785660422920048,169496773050288340224272526659784218481,1388517565883093097747277417618429184251763,233954512812614968377731549935530973045,3496097430124663032834954893174,2535609513438434796092506740600,20771713132869729046109493878724478,20771713132869729046107291097372543,2981114375553048459934852585344,20771713129242801815224304665991051,1393966071762502398335646934954306506528658,309521760077504764539869077,309521760167611957567559575,309522645521213707139389336,309522350535468914121021338,2812866950717532497529962633115,9817646992406181923368472708716445,10324027474848199497684398499397345489719334343210611546017,83085918346412106468435813842442098621,93547479524999067929911102460858457784740437399503,1897368294465787402856713274347901392908635661437391579706713555188643945836287964,92080312774256887347400789415805440165952755177449,28272990846015077641052193763020274028049621979452922715922325564167657471]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 490290550328935238318714624448168209773911571905858956083821987704705323740575337587536124132653703526441600679106501280668128194678170214339410834589621054474005613824928426571344789807488887277416036300801385114469944844310203706193321156933471188755003671095400423327868773050104575708898008815454672160551002218943821761666196592235873616976783424179747387720508894779870702627700804868253848556050152182219079037304773579466025500415719849921914698039395112727374611466663446955217035485290576467502671910773811475283047524856327979819259596034747335611006781693752646455527115040096217606263236953156991960371697990286426757321263730844322449556174779285593162698672290556675831108624398874574700710321763320771664401644048637208960038042507992460805824600766393465699566401981497174712261311475855381358402110658142992640382872110228638719702708207338743040700733946816908537043674221796885129725953099062790809821942384416375410810517543682937007025224165472371466485792150073822466085662438144287956195744940819697397929312333061558171754109514422775390844216841687279513861438628060996390960496070155838130042725448107400853351963908173262573828842171597802006831202484179672928718130601770941007899961539429890741998834769039745886791376101571853892969563779219724242433077083348596832650666877735125208037653405256464538438654992440996307079819068186957119331389946767524051754045677100693394998284608244903123225112145757469358479682789956635535559851010070474503363356794635051039424029738556198643791165274030902850774488113497776863762978939876439172591910725758662318697032973477479324515916232421263090029430703254506899792249276292167009065797262484796801146483329407538045733537811882911781882831782502496766409199148032227727330496250603761939235142764278139400255683162511135851479929749206102110887400722458355076109896615841742509667938658746269149462152027002701223643531440843727138352032860631802285644952287182909060905103541161960654430937084989217734738427026341271216526264853140400085730536765701506479711793640205536938341547468513810867921339182505366391565222847801018124088100347707386016711638360535770375421305729458707413403148904859221955308896055377049615308923870624998243418063551980301941744219486528944432328071299864479940476446499773148171474002497955018759957501181670424616845480222384258027911278047165789314155504273993654984047723108673145560909894515299999101905010566582037334076652479820627028348165240878876614500557890749054986152106804348011877962851413982174263500457309590068975343872656978545503367387348520496310399810894348024477573871195182330672101998387930352041324048474383417149718274934195230203066743446713450508849143126758137571813693432466158980152776530149627495857462210130133447910756098774974844538425071208699261463000487914042858648634276753181102116411277916191506726865704188657929456566571153324598961122482605459416569780310216190909636319490441049429790980525176675277162183862713377576034592194479542800894390599059688591736622271750303248206440329630609418606419774543790359858553496482208406799995840379261319738843596488905573621448485443561409401427545171215148951140680448969370433269514903809103864090341509390026308890855882329851655590973396661982246441537547748326488737076596058522691456625700061504198528945227456700091931823884)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11419370059877770421887789498397496188541802657,10973219025011673613057445697631738572217096360,309521759915375181712627891,3723878398533872686337485445309,2535609513881102575481635444926,309522645737417289002293440,2773169452988929417928004311237,1531978384434090556780960644423697390599716467419748229876548259138499908993839136991405545670,231612340457791035488803307258982888284435813090308717671724945523004175161545,169497097717451628487369723898272422090,169497097638223465972637003128328820939,231612340134270029174307086677551911387424649704709416001586281212877111171276,646734719297794850528322934549593670917814452181716114463606839501,640152701068510026359703057819364268897883508719181795010212403406,671417287657612941160647472315206104529627302284042055793383479503,651671232969758468654787842124517898469834471896439097433200171216,640152701068510026359703057846616444934955320837004038389759908049,646734719297794850528322934576845846954886264299538357843154344146,673062792214934147202802441470511278997538226031853392277184583891,653316737527079674696942811279823072937745395644250433917001275604,370025925398401704412752257319565428132057733814587569709643516516367234963669,231612340134270029174307098651634826061290330030439312107749036129565601306838,25317301370106911895498233896899036327400442878917754119129366424428833316387892107481,231612340134270029174307098656019866245621624075577628380839245570403664599260,12549966925284069841149629599118935606815786169536571929241879506340330761826466701937376330193120,26043881727983313431868128942266598,308303093241988962637879527,169491823686778278318394820108381985000,308312980876996044913449195,231612340134270029174307143553350120444024355468180177311123142070732062922988,10385792145795971596338167433435381,297423351251339651318585591,1897368290379940078995923654062505258085782730380979535884994815822023073336596728,643803781651498107510304053497,31732093114755835894010,4040782583748739252703300098302,10385792160306032874743317551552768,2535592586410618531096072558849,309522645683327902709422344,79750578311411093102654151767556527458220873491729790101821706,309522645737393088470423820,3070215825937757376390993778960,309522350427382523064326418,631603954388920033909855359428586725710113,28558900509164714169720502517012771,1388508924521738358824556930977926756899113,12332715314162286802272137536870707,25962752060549764262578406019602740,30830530399284500387288126004828472,696981371100481597020858298937996871637306,28558900523671824005078462306883899,696981372966463282975253967034955984935228,20689909975281252371625534766127423,1388512248159783844033963022469429513623872,1393958760278249887178221021078019966638402,127330230557019907089486734906691840112320298225357594078362354901407697578858577437858119,3763492480381156550302202992971,20122586818915908034979266218957132,1350403942564537838235371818403174439131476,162183666145628870042725544627421124950,319176045011081186993543511,37783526016212301486426,1393966071681343034858890995240915198744924,309522645521220304209156447,18700085455963022247678816777394459191707460855600702430683501971596393795371850209632,37340155633507915405665,309522350517430324744296802,309522645737428272843037027,33208012896797813872996,169495718325406301742136326893095524709,309522645052762382226626918,308307963849053923833485671,309522350517419321306487144,308310325320560923475384681,20771713132869729046107291097373034,170161873984536526833193920339644225899,20690177390885166746469683360897388,308303093242002159461669229,259946060457416992473520494,170161874024146974818928713785924262255,10142205125085246017967721440156016,45169180346484583058197297036079682508508517809557290483165919306143963505,11374735893068158667917598254547710883125205362,10142413171556249846133802480867699,26043881727983312981501561618962804,22828642208927702694417896010740002921468903544304548887152373722115174705587611179381,20690286330817106885602353192147321,763346700745319013944369852680950245561528338298476923,169496772852221561306618580287561374077,10385792168765562006875540051237247,2282725275386111114218605563634810486385553289544369391033310553371660438170966401,290413121781196067970094802632084460742669098805785605679297618756949170657669,7850782543742163672717024169863427083123497351,2268149173217337386396398950792,309522645611318701143824778,290164629966060217620404620,5709671415985387303434368606771769558005455248,169495555818513659525491784840993806739,309522350535431527503632788,309522350427358332196886934,12549966925284069841149629599118929023792828204373125826429125164238632706678575251327731674257815,22717259503954093552173531802114457,20771713114738202953152486660086176,1285060426521840917223159052494453521684902,3723878398533872721526152501672,276868955662447781113239978,2525684227736221441020489210283,1393966071681293466476088953827778500532653,308310325320560923475483054,166173459780896683451999504693614680495,309521760131525973862291889,4209285085732682627055917472178,33797804220431612352947,299849023030805142542391734,2535609513438434789498658199991,169496773080052100692613398362446797245,2535592586410618522291388586430,36602664190497867602369,11419370018667321136099301568252372657965898179,2416730996874286876269943757252,11374708665826020081195514837006946667455486407,20689909975280809361532989118880200,37634672962157171808714,308304126439840662987020747,2981114375552940355938724452812,308310177638429583765117390,20447154954256502023191889649474000,2297888753102746234881818401233,308303831273894692818754004,209391782613976139369663605286589041737193054405326185561580633471061944866376003929446876,20690494353107233696689569293081053,169497097638223466563545311851509717471,4558181610442856929,37192959791947214526947,2535609513290716609567498672612,252573766245130196340539482967005632999,170161873905255165384075912776381569515,302259497341767516307954156,1388508924521728423871580699836249968646638,167502525319324692124102191981284432369,1350403942564537838235371818387785034734066,276877220794718876200475123,297423793991242609478179316,2535609504287732717482803698166,20771713103857870558597627337349626,309522645683385077314591228,23319422840687685442046,2525680600958762597132964534783]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 115512282182130851935656630664280698111031433475791294689237652431600469798649617121602322118494867695326329921036380227241084001836699591677640237765684531442095764217908383346947627740478408893571642318911252768317801759679309581985915562089240873354769153553027663778052802313079483258606281955627634406336133491549395367186820718523539819971025078272164395011677695595168987905782474386584488963092828803290001048698469558171359802801447746630915237811647873882557970365626063194388802855563535633629771696487223622119341463798519448742445150091895180579180683036192478586027271477173054395158325896409098522113549964330383588337009260076941807063752135316270357034893046147845015895972056710431494800654157201674780144104745343826456121716652715498347015641083245826899408518163358696227284767039894828179503383879974509713109093306872746274569295334716602269097423221994880355977991286583065761696099387270636589958872572665978146807523833378238916005548037296445403571937638062644182800739200413321411322275193064728857573964234462371995946363760750042975083279078600447160185512982340447334059887538692296627962181845363786912943192555381247750939694728656855455726436624402423790880475746915496004347436448513420428614941919119732193553657181486602207004025975780616420252284922545920644007160726633602361284808765489805122019975812495130565897387720986756155661207699927785654216247636666169440204480098973989177891740783436956006689999069833067978249061466163756137365840493074588201812274078325141453731453686877113459362794430296981641430641993468063095899830985376267112837170486009718226103764725503899055482740608495773992874981479171736027586713700021559162968663430764337523740736193620214982574497756489240988205306607085770135231408098685351480675412457063617448930275674035785081874115609536524746673393548185561539468793052123402476147699503584780556313741277402804518867047170188738693801585360649807939165626264900758095183678413898491919030006952562666751086306344101935559489423289777467867636140932922933822274210384158044316898929771736476753734356459504475247376843430498942967496942590983755201015261203773318548416248042719523586504717213680108667052278418948672812266194041705176928696678299827017385608731759964816110701476863934087641033543719537414677226756247106944572071930300710204654419034265648055064650265794719949904604944370109666510492637412274731407094843627035250334488532216529736586531597303020120067888932356759832753136579507360080522485718240436699532583770531699243949509591475170296885345926954032447185702073932448548028088880222003363821422736372870299102232566551336359625855218274557080307142562660105232329114874160881691964936820650455381489361984143197484266098024216521782613819437911494699924327220916900142226018593028340408814731464072416532819279989063208257290564855202980464656819299295095861239773982109152374589838312757633266918103646862258080155285128116683973220665796226023117217779450609288622167813751562892663329459706581482203798922234595502456464164626848964144155913870409230424584328411054440031448790012359099209150512538676059704181456199843032566603991493685850880551024728252544020623504956642965981102382597244664697363164523880543976334967570432245601845492110377056145275046037879341006869075527599819266838453273306599094393778835753231468733229764917893557869219969443679368143876221489938077602509468004531938534471924776717430948504641567028317243766854964124217507193434610019148121962670577443958227007409156040549842924073521654416106493564316766501419136208734143514152)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1017791214227927064858658581561290757905919002899257865,1350399957476322504020524118605972898748941,15543241089075864190766813694683169077186069066839144797667060856280453486044209125981,19489294693429724682739848177115109451721892745317692965573220290234358489992615107171,93547479481510056414246764012086777813570061507328,256315592190391944733563652,32026880723170248694566,11151712103540825691087999020226725076443994921,31140950614475461434154,10973240797101630572086985925557503430237100867,93547479481510056414246764012086777846555410340707,299844891680778949317237604,11419370053895270558379731935069186744011627366,309522645521136743473453928,3179143669062061910571241380714,270825063190952745406733163,207399332823915822247921532089021875399774173062674928264756738597041932547328578540477303,696962762638974773158428107024908833266552,1747775317240073450998956097252609201281919,46773628212524385550025231023449312197206785268609,696981373615856914604979621026630468967299,20690494353107233696689569293376388,1219710258334838891068355997659837873003399,1350399957476480992978432993286742789233552,24340010751541436493220407257996244,1897368297006331077974464562339254037742336623137313168714778603806127919733709784,3774812186882994236911292969266930063280704822540588693695829690129376,61873368043136786124522978606723004059854050258025424491289577,34481304692310592136937383686118379,256944621566795949745242918133561216391031833671413739629152536224089698868207,34481304692310592046753240952675312,31365310249853021209136093289184764100407637399938733632229776252146424822,23041778061239887655308564011523064,1897368297005630058475641434777674830876253326135991613075446147724371132728679423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 126904525440291580798704524340444979534480372297145920121479833797997436533633604401150178734956571895086581043346775768493510108003988049989955032485439017688466828860101157904095967215590822650232125558804767250477005853551843717429793176424975950134740523575466190789939662280445054706284791245961130680778691249279990033470258453473792644226726904970744433471171543161345485706132655893458244291870448423885228619845580933727132243309537515820759499526840466886692198109233723822616787994102218728743043403937081175467866845741436075072073252369667591133461751555565648526220849749608296780897723452925624108132213815086100535422207094196013714028567263291795529384311484416937749642187530752745307930846067380102424083567697889323837640941561645646180781524213169946560205530510086716030304119754723139619877160275505018691925557926910194347215821933383056450504324879907272798833830198234497901115592525978569075992549059035950406679774338488864093661648624737120554352252804038880218192712574204485403367257327425346353213319723262156902522382947941540427103836195297610842294575659552246915919286850401704096697255772169275612966299555442636345678166693576249452281541060249170675504678745063907903513968701246347214037175145322282510844276721493441665873908108565913052528653226572819223646504750434883860285239205025938512043030687642427277034318003334550620953790003827620560014973340432936507968362915235847525273784130097279287297739499047946493817777577701749468636306516727275045692627606559286410641202332378243854500065375052672549198782100496665953890461666596584113770212386048490249881499278618379874993598805602316858658941818829847819672333890155422586879122686051499068893653273126067930762732492054260865617769149777911486503209628887470424347292818911348247897177312529887170795960118389210455653008929035711163507011046328973071309541264657607207038053017242378373279015785069699103289773440048729146307429500105866559565868731474881661616468843278421341072023983839554550046506926821505778648841586179026982751606537651483089745330731779427461227370450092677631185872366550286278144474370067464767370349289888136141323236380173563270391128195167787458867804106201435504832534113953990872714558760937783001554628585390935726000564385163637289625367935186049021700296177842716391073982313207065307296534078038578058719280449048201873735102292315559132407733524902074731607018268166009798255165305898313770666459643310844559948255038180496814523746271601109422579858461377513968852433590637380521981586454238871240145838160300930689041687177659689300647775493734681647022903710385395497971369090742685820486548797460243142719079463047802676521204503568750867521051613640819755134931012968334661887084505607542763174550659288275824805974389517138984140351311900580066065993261272242573061910359303328521451073157077975166463960315184372725227079231319463297140339876142819003147573838502880619029393674949313500303728)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3451292826878363626700710596813685765923467666894374766678968382692691,37634745028551598251355,309522645665370679878851932,308303831273901293109583198,37783526022810445782368,166173459780907564964967657078699662693,2495990595001978371718526410087,1393966071762314208481560778050256882572649,2505867516734332337680407633258,93180988947786508624149719557089307095523752353131,763345239154478736807988253600659948580645145332915564,1388494300660787494806156460806721977785710,20771713137714434335675980838018417,226096285172231957805473138,15543241034792469127134611194885219599599996951002667321000487249054074108394487356809,170161873984532897251145359728645971341,308310915688428879440485774,33832327020622881016240913838120335,167502525477800362327216089487285263761,14318407026049481629844376046253218470037200275,1897368297006115345744178029388271485908383684663256999316259041493139376233684372,2525623776427347999349089082774,37634745028553745440155,1388504936837750972644276541708426576829852,212686865038518680231740483573186862567,25962722369331634563323470496046568,93547479192922694746895657872159899123755620998642,2525623776279395674012034506230,2832502324618123503888059145721,3486193911581033170746695654907,20690563677750318923542118095363581,24989077562166415892116873770606078,93547479508740623813174618266414629215702998588927]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18293814679168800698674338476677335955028123298066453860808036613103282020588727590817108608764975771352315370365966962537512276888944362691344984753170669419852048361727601124655595390873952118024954159948013649827386704790365277061886074009008635460550890236723018284800944021326568012728281748582589551995118778190411815677473791161717886965782445205848483749204487565668743222800383889049890778808921335547234714613940858206719701164675042197208080622502697261884293194711110399594196634465129945950890508618170352416101479736989715228750445502795480696511492581044307298767056948192546526574899821431157583444070202139575361208648026016576557335784198147508206601217303056984071114842805319070218796294408080773290680002628264861983677758692521235348271738306607481037647942299304098230005029937181282741663778489875487646244840797587513050877665554631326805193526206608999577687663722232509154798162064192445331817233161328795534844794311659594233581704412947351498814330368992371895287550899801499825277150919151389103621380493725001906340812715314756386048601008222798392674895886256549670286977279039786034844418896437284065787044542112782317340128080411575582796236780234473152187933260380632352677143293555255698681741656919092159248386146091948787393891774852423959263827394653268308037402084269949489701360534431541322815656084937709023185655756501736491592157201586867840719266613123658443013156929104177423408383138225295695654473856139233612087656742452620340118347795474168344548601502742879842237987352333618036955797442565054011388455709576304110403099007434339509928208282237101745367578055175541366034622141557805984126637956477790163533423098733389006472810453987347109737007638272208583640953071020358715551219468660079703039480900825965260530244468382146850631272297321856754787274620156074905593658049837373626212533030296109973117810148091752454062896232836401190671867905645093491021460812059969871953327947713612567710397355390410526262942474354315031950620753306619102830671527587070738178512501101032426568775715566015282078061053553757434303784536895186329580253728010175654422098570779258552326478068454035601309389957320151737412776033842534563654142826432830703908280071262781876259135000212299568481108616591052180224437843943993311613569540610576997308003011829851707953573739271847376844762969875093825725903002332521629785537885230359184928847219502592968119691718350254821308730434087228895500204400075424479600112875859920804607516171085716467872226989448939448585879623261175298616212111082533032405633575740305281447153019019455889479429133859427220240421204035711092443505024749064588712872054386541870732113111007161006197809355642902013063646358623608327262350258628466193913503416710705750538611995623106238135572303811380164210992733510627569766039651072052789444312934071784463660748979305529488764575471109305173505446755999730576798279957195980932413)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2297888752660024377121647533629,231612341010568679871139925279933248875117984929110029770919311546086312550005,309522350517454505678577270,304684285785520988619185783,290177175950145438522711672,304684728561435147316403833,290170534095339431124180602,34535439787401395215995,275661653156333624854224508,166172485690399667443894345171471867519,167502525477800362327216208232658148992,82160985377799578515967094906068271362004177982403978549403266,79750578311411093102654151767556527458220873491729789296451203,45169180346484583058197297036079764176276578834788521693071718324751867525,3090490889905628893493436754992558145434624374867889907120283987357035316941823623,304684728561435151879806601,1361294976367178526699416910607175887789712,9735178016529674451007586885688052668239852721158421651089,34978161645170424454803,34977837320018503048852,2495990595001978371716375027349,10973240797101630572086985925539460442811178646,167502525477800362327216087286110658199,6277865060162225144900260497594955365950036229169018216300,36602159508052907958126,25962752094399687247816815367069560,231612340188191568817296981167772201241482320018614476332544735791104288497529,5500250420491263296697257569627302331474906753845471071462541619011450,5500250420491263296697257569627302331799464926420858208873011110387579,5338490740488359457929255479105184547757642059885614773986389448892284,231612340188191568817296981167772379669224638202531240111692699467750062563197,290413121781202650189289503539996600584266146136863779332101820833065803227007,231612340188191568817296981167772379734568158951272139826426597044713654493056,12549966925284312682175473011485134616686660980231367394929488911167048438972566557991303811866498,1531978384434120200460873170347306471763496445989484808890870497788900718023650144113018412932,18700085455963463972931572150046095874710396455881894145141500702400572290164258021254,2282725275386165035758248553472423812652431202708342837641737075712177723230953352,45058051444664428926543934010386860712071643837816155664411216258165284745,22828642208927702748339435653729819576861245087621712732939413702207461905325636755339,19489294693430166407992603549693150431630535685570962550003763101364492182706436611981,169497097638227093931245922902211043215,11419370061872342730914478794010720756775264146,2525685431496448285460685856660,34535439787402737393557,210377886208024209373011862,6277865073681293701619877306317477032145365374213394177948,2416744296976998177245586825118,25962752021863400093072137554730911,231612340457797617707998008173837651595992207108441812518484431230563525763029,209391782613976139811388858041961619778167846543666836932687060690968072869956951045087190,25560134981635569754615922008516647014888057133850757936146881519815133437530838179799,2535607095586705468466754133977,766340952447813623058902308141905384797431585886707680,51428270755452619028745467511756200197465053267406236123013098,2582563900855809948649618855082025925157108274814869298231871918599405517168889009916672766788408053267539474886442262527]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 117523651205792873417267701327123930386714673647790405677545403705733263329869839576418963565689372331626814503729868188122885061944673614288407728750160580841427338596771398152044733994533747950135222911142528305518459820287456921669459358065408366445827834999674557972667616498792276642830032747321034399912772750003485367451818017303239712214498519280337895187359768661668239852766393793419463196850230347504116658463721877651838567566106249196461348867878720300275081452412876089440794765167788259088134242854193370966461454525104665244410867817422345648636737946810199415445558018541205018591153702355088217056196875129545251605576116496072662939685521456584219381829175698173229112854952968678713289829538257212508269812114455920848473818650140459709530589856429546086637781010470744274703090970066288809950988971209225732747551850895009230196177694173158239881152848267095384143882623264183888979310960620328152489067036876002073773290975531672679918219975463861006183112163119874918181520235506671870736129201635548040850509025146566300740847348001923860888594166352270344967061772537936198723418181905959269777425638674088440704103640221805224249700056822139737792477219351978402086543939433280276945044597262820170476019448738539521068026585112346169067378293006110236643520347618911258084198269705678458605829174194372663355766198580802388660420320482111995632877998841292541268952373452007975976149335904136072733323190527395001199040653228487942803530995429469798337957466413812380986494417587542084408968089806602935819298731115292935252669399004426639425399672628134768621260169663402286014034224725895392970257132239679751576949819776150313843608024171141136993694137968088375748009271903963666329055505627311304427313998330010158980323632594200620868008896087562071270333313732808511834671009850997339346239345123263548985126564551849354112751684768770139009447817465528466787479391086561192157478194134414633678242877448220677316770978945542558154435001086244093514932180849834209726802452983681553400313020685625896745740385706032913566192606888552947094594123412708076946312441101913338713696377045668005770615963747855467994004324111935991020718201203576050363060021847798137736830970850768308234991462309217362555351379376437316583440712854761673378743733432823151095250442585017219766499869249745058685689618764607745125282673596546417824597563954612101823144459690413320771903670741285589373289303417779992005326729396990029444892492403408181740488327713922011375629169544519431746743527953806934730671653703248531108534379639782857257725587246635360359838170659300857326912461316262698555693293108346975509843671494411793906902969969619240881958848249228032992377275887735918932651419867094938174156003531638048787373884200789365100172337424258368328863160394087248626875038644483935544540870768517753288173689814788831432760367203997055455263643405926877367999343831874197564195544337813265724254454088006251373058863497862318990684173977928419742122894010880107257542653168995395961725)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421300393023189131250543156372873730270881596198260192883250208971,28272990844369573083736974031571812258408245010170320809403155192713486593,170161873984522018690160671102992359686,2347385801311392010981060583687,3050356800613450082207563686153,295012731564574978445975818,2379064293631612110350659612999652152298649382989180473931063687736902320747487499,9991561500733936640761636538510826897536590094,1532004245303588789570737413122905554728118843455784465616587814358884572187129160900220461328,231612340188191568817296981167773361070818018260686686737866605609799960535314,33832178442429691468968392284315924,25962752021863400093065534578925845,309522350427393520863944982,170161873984532899022519188367055036700,24339961177118580614623372737945885,2525675764665116270663522033953,20690335864136632489275572701896994,20690524057623547447743020997452072,2525689065358411643165718585641,309522645737445873887748394,37783489987423336538411,276876482852898336198140204,308303683645916501410685229,309522350535453520957972782,170161873984532893856944450166089097519,1897368290821665331751296869726398277765907786825916308141427445571887323845271858,85080734004695224972493117330371518771,10973240797101630611707111811769702385456685364,156867727846904408840717657774124081467,1157163764788574760587479163679980889590495028737452763377559537641176631989921265492064084287,309522645737439278428791131,2535592586705640326683054874990,46773628239752292383868226116718351374027879915889,3451292815628522169847741442471248842845426047669215778001191865065914,421300392532778585186491875301666118511404537979967720894308983248,20690266502014485256766134229213650,696981371100481597020858298937996603204051,2535607095586705483856695697876,35450820529931160640880713211344575032886019352192932768236546967282164194,6253300250621571305804664510186180885489243125257730433509,212686865157380271538707378892490711526,36602375933722696131048,421300393464613700822418675413898162871709018524166542362604904939,37192960009647294947821,305892030851352330064142830,421300393930591119372306260097659536961137307615863662051404456432,11419370043258039058120244626676975320112570866,18336922642807678251546283369832950,20771713024061091267226200766685689,3451292824065682550953985756663326436549945448335378328593300284416507,3451292827882724463211752904601164735227695958168636591645065674138110,9817646992406181995432670258962943]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1346844005265652603359882487777099504637447585183860924148088553587873471630665831118044428248292141827698378887012730926510241769512747749903291089966937263300680050517373287930467705138568482088574859844532658920088986814764162658194973105688816715940014628521422847825303797936906820869343873559310257324936376245768578910670650137297767953702077783706261463736237897456308798591008960503362834318742235262701226265329917235186467199526199630746632868889701758346663533970735953558976126787351415972161401257749723608270498926006972485397954703078628806394058029076668208301560010920130125417483415530823171843062603138643118764069997890361880776495606178487336710270345809018296232134003703423315484316927790220637149987361450428236041399799050525055975396996874778618118562065434623974374958565599540254301875360871529518073169239845737372547448603941031143960459176733767760923620116488584100143172727259609516505741648394559075414005409434341753724054203145015526011064915146695287197227740588040653956248332711264280154492339281164000571889016241533285719005375622360711850526952545263021214239727332434874535960338831868827277080672345387822927624098258975894718310538996933264971960276327309338898299881773377576805208350087297866867501323634149275585236242592902320811264942174624799698478670970324131549118278740002117659726182812821110829914737103724541035656411017030337066040355996349178113100239880175684828736710782272971657401397195346092448049098603497986494607496304013831925481576738571916180530648699189232804866252074517131686841337114567354053010566637546624893089016370304825619263000399461161706783376361710092413917318155468031573746753078428960458409076608029530711437692039985191986210707524977498739609109849498934028800504291445276773518508641122834233929909259221722214390938228635111729191312116250095101565797779394777803911310725859935092938179447100386329400725496519652789827822311044300565275799198079687426070254950665084277052150735044102868909900629853769779437712966559970049030029163248753444741825198073049044539516186007932916923191447813857881027829602097218616704467072797842164910282612845838810728402733964210859228038445688933800574777480932580170481111628400042811897382250176108817380636195736373886922429413427837008270697978495752578108134238480512437498209980028238034532162563636263358734089492341005906394362507408886572936413210313343048740698173110437263109932903513770183159130580932902143245066291052618810140948903937413255355396811825222369893181653118585841282585623145987333767483093494905368532793292135048502987301840047165453679196010822398666891764027663340153749616589960232920487181643842759786438935506604070173917474962019095377515909390210749068489746882824548857164677822642138183077737706635960655369574713941486706345776786899506539513102450098835263746687210085535795821737651927137450499156765493737648618827751042941174515077770735900228232107859922546230247683614559000885483126796603261521904153867625306766727282640624476948613973541125662427587516664541049723556596776)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309521760077504773130822144,421300393562705389520750214436441215399163250782545887237680046593,3451292827882798034972893508146451721916441771078494283428727761052165,20771713123198322489190257431290380,3451292823262090950136232002245571528636963583179180285165250274042381,28272990808165459617743884818941924352609703983033601144625896840988893710,2525675762598846738424893514285,3451292827882626359551894661684716389168786039157303998298447139480121,2436553755900015493228981953175,309522645683363088961086104,231612340956642207934333612811514273699098039686848952222540399281229374857882,421300392532778585186491875299672276577067286255364526082079072923,20284846164660239679069400882586384,421300394028506206058566247455949380358760018090474003396515603385,1531978384434120200460873170347306471763496440873381513802219352021240060872455964872742675386,28272990814748281340567768135193990784830675057394018833800599672160428987,3451292824065805201485280716408112578061557992771853305889350480733117,28272990846013872388571939163164306485419332037755865793334982518508528574,28272990839431050739292870551077496817630669270105151493677157093162787775,231612340956642206126479273171977068915649461894659069770632531112917898011584,127330230831220098084495000703102373120633260674387567482697045992088545279496358378349544,573444380291490518879422486697453239507269936025912487301651093914479421748520636068136439793765589984250,1222348916031278315348069425709080990793217796161356399612890464950882463622602823544324400124,153191100055252696866255439053177617336776589713755635301214076882625661084566192436945919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 649507383864607889064723144608752757618659680267059117108637705790467080116788842315952295977800526973691934487400607215626430864064274317476891112446458027402552706711815156500412957633134949719038695065243837248530345131354457517843304058433631220321273041163217440254433845217528222195269871541542761524060159338733105586298206322833408090847217000318151273492079825297372075301855309271205764545880944480401515979100114984388551108700848723171933205013022265633681569497708191841117625788453389286174151896574530365011815199210411176039150151801267148436486230540286053644200675417411709676692166296714458983806863172514154454741413319408469271177764488253493734035441602671456419789487655429390570736034971049426156598604742013383108086434799043038223190536640249262034726462464312319921240719171122391565788373362985829634473386524447669734235809211568486551806265726559393338705738968887654941440983548136327576313959203874765928611369502981517083880281902189629509457312668466347271821432434697059116036529440359972109840433326208502953996827645301191367646083627883252262786839528574251732861384411817676454815478673059084624698589245993495883723111708357959744260284388654041785874788426317653863579068315506989082756566752824651334765867120941032258620817765516020243105663628351571754282703343138563234860038131674273781085231068845112047919358604820650782694571838377994384658743992788654101981624945815173322431422795495745441697861735749610242530573192258563592030596122490001713106546432336362596178349396205223920093243602412613550091694164250865644996120829616949719868570365389817874884110135173992231643829636587117013648053939242104920543327585354278765642878355129209283141922375804065056694378843760838948296961059356105142759779972392705643439005284063156729831980587612563586554122136694768136459304069612591694739951075612375897839880916265217184459186441239347505398874690212348462132119898352314858877001225681599297103433428126793193394622886089208951537648471291626959169601153688455683409944811920959942916238506887131798768595833828115014353964019756343451245562049821136791956373713679213315060676083413173265583695489701300374111626007319717195435969228348521739294125682929423556554334283766662975420345236519739445277591072357861020904364582199491687150486589080045082085880005694643824456572606731895244886817299485923245803426088548569394117049130771814932524834076453338357179285932014527194528569057741024179090745433008458786825157356346764279661146883051425928421669073836368206688554211628195349495792926520429115148922084566516409702680950414636558227831820419017480476447817635407749466991456916924260527991385257587209295858731289278981670592579776708643593080015429035511547310185291626705000837663314281882846869851153900838668565915849801438634364786590011653515627041872009659866883803381588646174187279613760979186038191701508961993886215743254000003965901358470)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [842228242225240849256918598160863812405096284579168879049994409006315615788804370072259271735619596755971,127330230831220098084495000703102373120633260674387567485942261239233755396454516163093536,3451292825471924943261853442009807918731841970176192064184064102278183,231612340956647142037304234979444835588628317437646580906142972274502880109616,51227329925166314038470426540260065331189528040377420581086257,231612340956645499546050036798554270153532870454421805599714775914804828611634,304684727138066730312475700,32174923050122514113593,3451292825472121168541963593625441035446572931629194563790947815957562,3451292825472219293163409248371773250657042135373999507624257886528572,11240887867728256740350239982470165299008545855,231612340956635623504716353704130945779169850850847980453549855380864118989897,297423793991242603572077642,3451292827078985685948835755937509776477026832447667634849052783191115,70000534760588096492878327830832448150981879852717405468276260057869810265675861464478586183663658064,9345986371404951150811687121906707037392540260085106402666512360473467811379479211927714856051797,28272990841075550347263360724935131306947142652643189249196653871872517207,231612340781382806132416218366169204541793561225018434743047470227854925407322,3451292823262385207243760252749836824637217642666448748422690394514523,15416493386689754228425211498800220,28272990822977411187841648405969382170869486945682635888950738753093018717,1548300533114264678260884978630180580016530592066925819718912897086432201599317107990235522148,2525681805752205270285135586406,3050424504739119251528302044264,20771713121989396669575628524921961,19489294693430166407992603549693150431630535680113151993623088744972779200058089055472,421300393709747133558461364917413198315398418426992261927158064410,1328616569487374381064449718236716048229707,421300393709747133558461364917413442140081854259506966979586991473,421300393930570164361651798202853517189635364545044171538368996724,14318407036684603828876869458523040495712249273,3451292827882699871437870633236831132344082333681294986399198588347890,3451292827882699892389958106012655367712108095501928356186647524451830,3451292827882699808580146668648757058988074207615579233785798070281725,37635519740046482908670,1306833172329578602683305714361411589547519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 37129191869699579866254315308215719378842505880873837785556311663015631791902196156184420457463632227613078917328151864323393173575084184940638611024359592615419410912343225875487523704600552726595020542634904636583305021567195701002098413072801125073890517858428357968572367404996257682768023217357623518754687576924241571884792980989077772140082114150371512537476020881068477822049058368551635762941444796417473839381690702302772349516954993827552934089605066132847951713270885241375213319072783368259157462151839602954170568547051977259974165843405269488738992720979741833815593629150847511787083049947352785705716917732694987958865558700576812431780274331997048777906193840759157587456727438176998555353084804751009013660094153579652681729660081264764432269946297767425988134608371962823747123703208681281553948338339834381701216396897019922891077559163411432299964049009725231569252482670363740570271484758159581089815564611276708276819730557426189880327843289116851116634503937256955809075731954513403798372686695970455259860136113552328500153703969649629740645713963338049255518420292650629420010439822943118704198983647267567641201114101313592905660713070357264076535084685056783838838641414601133790899425419293463714091043777834906800496643958669150706762428272051534775568252072618439363042849367645381276797415848473205578832013852377090082898837473003982955582248573911293628599291768000835087645034135016397996467597723721520230486940638464983035920448374068461140782723426144900968536754096835648357770205849840086399740593111986396085673760424824623348335083845512563452545654562913320043955341011485857108726718147872320107064323415243567659683639363278796067426325480934193590912579939205444747346116258416376990762443955747580328873470386978596857943862529114450829418219368490383148106846989497570646980470231479853790733835274276623286943489360282232471111367076940037103808426381647311961060376321874486267230699184493124997407700847212743443100133885689373765981161708259541776750436460348181955659003083312938494923941588047495863519440388071773730044206968862868044789711242418130036202094739407322006567977529176312095632843380161347632827723641448804427830746479370491901326915427915692270652647621981964116917707331948989184857947124938508453817654048733413907791474813812698679163444174378561309846102175116706833099129552876654793465471797567711476560157748688199530611840953610817407557571581989284646593837835365443458037418605498422377509563976908173996214062458999231306680167774930133026403747651755769616680259353648915792647166306276404695760593331528929772090301804531072754260664890033074107757089058633961559593783057972913623072857062927459511931737930406171623953696227622157014498279563432477912510408425280058837862629473487686360668096544293844898365108569220043468621587333204086678599296072442529373366463557624540299214240758493925811519055744362199093428289610967336383290067118529302788404506710931148425)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51428270716521866889460615834645165809979845620905099855308547,12716840912465633782362584082279630875639899176356434776839807623934591519077128425130991324931848,231612340188191568817296981167773361092564187866079718345982292586594963466017,28272990745628853615392697896456709117748546111282562060488596250126231332,377257188709189796756967742296512531512348869166569217963148991864405536581426,421300393930573169574571971280743888854943094406887002801894762394,127330230949825576111408708970746185800771555865414831310838580222260500665757867122272159,1897368296233281577118033957269675242802133260656521142436173529079019096146618273,421300392532778585186491875297678109203215478386140270755559778210,231612341010571974898801250635830447797685118257303847423969815792163520161699,3451292825270248518110915501403450253397681403400030301141836193769399,28272990798285802943225323113017557554918389071392195904722052790973540297,28272990745628853615392697896546064562988600683044929644702751685472069617,573444380658478833870506341708525071678749957766052909321285466113634032204127359282639516656238825351167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3206928920141370838926793240603461781671636017286313407178888384028443101414958830192650539543662852409295501072614183620974391061325613531984618109954698165554216021478333440293117128032203847440368620050192078157021672829135431597531713324455160711079071309041138524844029030715825049346495900537044638081645474359631068355562532664570045861804694991005478101037429445396171004955979987572425081962365521488841164103581104727924333759347553452613051095596698164050136338923793068833594968872053984928341534504119208449190268049916856550154645326275169787020150570947888115059079058648922695148103679416134237547084170964125266537266300918813031343509674409384610072981949341198171117596313381885291637178143346518662367632723560669419147573409849399217168474903234843707595773741542406541372742838016508315100610077694789913796392780717903211987424146600220562253982925199761392123121005775027406713111462757408003693205090090760320582464474993995272371490465175094155883705121014893846991884628594938893302901543632495109008248595392660155895003428172156416592048070593975986238303110379668093791691719190110897485174824262078664840108876821794367879639994937062320444468228533275408064197163920020848811323229407416864454377103617115298628449669829432595389331398602013381933912529279281085020609557183425538027288920522775620517325180044580938360184521374370109168683627270147284600469501698931382453198301475024852349373238138984356225249178275893991888392428087301188126068697155869850058236062022246010273853593637672095321029890072549870645215422267823686607618103770353625091601499726894272386063650261913640278489417865435982679692125454920835461818752525273663680668442021418120430911539635658388177569166408441481333379484362215418191593821779484972146753633278719227998414371951773833725741827117233425919559859147301207631499062261816127234414844576281432558394921115978290990654827898379586518484719252395773073766081540535163740120746372728819449349341763017464014703213099477960103344097446890897567852591440994516981804154228369530337306951025836481029428518958437103838369752743722395993451384590987733939989464738768498508052279301941664405855381204274877048368451946354325742247925801000533749578150717018840752990011202898831062147392051664080075754763892021129913214823033182450921156222112936081250615304890593517475766475002228917968869029181011827025757856093633016670060646746218116329521440420243530234353184743525524035216496400767220969611366703440526783675395644062004092597203960666372260296667337313589702023899646183874139899616306171138895010927246887479633040477802343519893951631653914191915590599003075505029163930723956976452178805781205331033687300320334070297192079600567429680814572525640940708958859646856412137377223836211656622995002028240813412920016420937249278279326172678227204288228316376591701851599943976516612156034813)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421300393685355912046343312419635587112898880427924635239752575024,2535609504287732717482801670194,51428270572848948387022933997840100115625708089266759594321978,51428270572848948387022933997272192646723461317396236558313532,6277865060162225144900260497624759014180995682213049575695,421300394003986277404712025722215990223245981623069737816628832531,1897368290379940078995924291661476415389120623158186996801269456278258127119100184,6277865080988801888274391897335874583714000205781056530743,6277865067104536333630814174400868672909311519049697372475,421300392532778585186491875307647644551833602777340813277234374988,742385840693990145313567302682274959266196385650846049,6277865067469911742963539903951789881088382273963680508357,4697656368816718139683527645476360676549553019521761877976241539036710467070282530126350245709763930915514879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 82182388027062717598252972501406252517987570691202778236948023290195509494167108145714952516415016986336197966473387012184208381365602833192399498848832585214629421977985249605133714889326390495051849494131217246908095699002535082867161789499761490496392678193764317668556465190055007664869961895121475006655165057955870271721107575062243753965061696858395488677601150817769626643363525582669781144171687979721802478715652943715468339441166864076918690880736567228231462075691562301524834873938366448002931913668167937321322865129636742123056506697318561995168104222187935887682065577220967421793302221234329790034521536913531045573361378516949558212780578909340375788015578530299198594717545553714969358401281067894217604360505641856660918863291454176883209393516040637852199966671244420194767254919973736864741500802646857565929003875540978467193198649515090079282785228853075744678643469285181984720872880446312425797964882389983322753859061164250810440905727580820198822025444269756759424432052437752250762645237686718987614179612602070314630922971250556410449522064754549691283414840189797826939221995511883803367684508594385495986399151564366015604406099566980038700820738223095227816971093971499752226617734145428345522309218198699165989434093098152680605594779675926438424270276137728354936888359497888553208234826007798519623606581461376740343530677925901465463894737344061660063509657611646140467458095406103757541974505385720843842424467357263855412257281548560021355052829271946473113847534325300493336419731607465940323371950717388506591535445919007767770221660720420573709166733798322731954744890634086505709423565360799747696198552724274810682808517866604144473341097508943701064158231486136247711666265406447287047337143658358090103819701964447290658448173555197651909387374256749562382862387223564509965087078206328725747411216600605914028027850683818836880856657086685824334073744943287443291907741773653131058624663675227212390865951062003019783353264174812243037787077327320349661031655390934938946509635145147384357701751154606813012921977120000645305956267299862664350009506800351339460577085869655756554572886764752616807010539115657809490130886156686190607433541383820927566689329467937776983008019508588503880744066434135865154545312100127121879742298102247073406529236029670407080744547457198751552436822788227241232723942599490524926987498939632328406882918061354221622060417706535504515058667871576167874813110252943003548321406398361473910511477114332416644276139210063046784926042555633793218503686387169911784525547464535648300780064142823650312819986257710661594885142587308812098593692130647791846791314110386416245679334782141030510485635366821345763907187794732627141200615640730647546398101144828550889503991353422359220418218533423973061743793303378349026694158048564307083439633629651401840333842255428597197085947551090583694338298578136803133960174218109064452222666330393318569221566153203746989976932839662913309608671294622108520184549341)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766340949726834124133332580272819633693546150768847426]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 67 s13 10752 (Replay.Compact.unpack 67 10752 3045937574816608036169435421826706655691358751044804218081726343273912854277381471923210143076073816723464661544362526492491504563331976928886795751391516385240356358010925692907826225521427317434596307773059822836298863904043891673229770597539550263169465388597918900779400337601898392672085595685176012333743358463997322199066085293041133828448565500114832412892088784)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 173688133855974293142235849996070180717408778235726314286532566151711474843648 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 10818
  rw [show get s14 10818 = 173688133855974293142235849996070180717408778235726314286532566151711474843648 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have bit13 : assign z 127 = true := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (173688133855974293142235849996070180717408778235726314286532566151711474843648 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=53 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=255 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (173688133855974293142235849996070180717408778235726314286532566151711474843648 : Nat) < 2^k := lt_of_lt_of_le (show (173688133855974293142235849996070180717408778235726314286532566151711474843648 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (173688133855974293142235849996070180717408778235726314286532566151711474843648 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=255 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
