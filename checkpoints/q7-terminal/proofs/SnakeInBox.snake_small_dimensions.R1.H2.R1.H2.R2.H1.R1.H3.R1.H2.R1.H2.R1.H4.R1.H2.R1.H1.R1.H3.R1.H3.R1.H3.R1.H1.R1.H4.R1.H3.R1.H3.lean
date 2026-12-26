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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 40133315338245)) (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 112709673787525) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 88520417976457) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 28038955950083)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171)))) (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 117108257235091) (leaf 117108257235077)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892))))) (.fork (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 17044108140563) (.fork (leaf 47830433718291) (leaf 47830836387863)))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 31338296188951) (leaf 48932092846103))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 88520954929289) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 52229017165839)) (.fork (leaf 17044242358287) (.fork (leaf 52228882882575) (leaf 86441664369572614550798358))))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022470673) (leaf 35736342749213)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425)))))) (.fork (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671490523280) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (.fork (leaf 55528357404707) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 95119098552483) (leaf 125905424130211)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412526040113556504708)) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 97318121824421)))))) (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 97318121824393) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 101716705222821)) (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128105521225897))))) (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 58827026571307)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 58826892337187) (leaf 90068884532267569981440010)) (.fork (leaf 102816082665643) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 33538393350181)) (.fork (leaf 59926672416805) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 97318390243469) (leaf 130304007577765)) (.fork (leaf 130304007577741) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 1433647) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 61026184060943) (leaf 61026049810471)) (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 131403519221931)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131404458762415) (leaf 131403384971431)) (.fork (leaf 131403384971407) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (.fork (leaf 8855301943827497320592) (leaf 1466419))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133603213631667)))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 31339638464533)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669463)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 1531963) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 105015911211163) (leaf 102816351084699)))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 105015911243935) (leaf 105015642808479)) (.fork (leaf 35738356162593) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 5839069255)))) (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))))) (.fork (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))))) (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 51132727140427) (.fork (leaf 59928820162635) (leaf 44535388921869))))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)))))) (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 121510599237829))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 135804250415303) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))))) (.fork (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (.fork (leaf 51133398294557) (leaf 68725718605853)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195679)) (.fork (leaf 123710025162911) (.fork (leaf 122610245099679) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 53332555800657) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 59930430971941)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 132506789404901) (leaf 136904835916005)))))) (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 59930565189677)))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 139104127639781) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 132507192090799)) (.fork (leaf 132507192058031) (leaf 131407411994799))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507191877809)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419)))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391)))))) (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 138005018665147))))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))))) (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3391749)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3178761) (leaf 3211529))))) (.fork (.fork (.fork (leaf 3326217) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3408145) (leaf 3457297)))) (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3211543) (.fork (leaf 3277079) (leaf 3326231)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3473689) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3277083)) (.fork (leaf 3326235) (.fork (leaf 3375389) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3359011) (leaf 3391779)))))) (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3309867) (leaf 3326251))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3506477) (leaf 3359023))))) (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3359035)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))))) (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (leaf 3391821))) (.fork (.fork (leaf 3490125) (leaf 3178833)) (.fork (leaf 3211601) (.fork (leaf 3244369) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3359063) (leaf 3178841)))) (.fork (.fork (leaf 3211609) (leaf 3227993)) (.fork (leaf 3359067) (.fork (leaf 3539291) (leaf 3277149)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3293535))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3228009) (.fork (leaf 3309929) (leaf 3457387)))))) (.fork (.fork (.fork (.fork (leaf 3539307) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))) (.fork (.fork (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 647179) (leaf 1695755))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 83572547584016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 92369580261406))) (.fork (.fork (leaf 95668115193886) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 95668786282536)))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 6, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 31 0 [30, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 1 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 16 0 (by decide)),(m.bitC 16 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 4 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 1 (by decide))⟩⟩,⟨⟨(m.bitC 37 4 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 0 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 44 5 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 51 2 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,9395605509,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,151736094461968,81369497767953,151738241945618,310099059052563,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,112155823804447,59379802542112,332092513292321,340888606314530,464033908625443,464034445496356,393666775060517,464035519238182,94567933251623,94568470122536,376077273894953,376077810765866,499224186818603,23356280876,19596021805,27651706926,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,57720410166,62015377463,62015639608,57718050873,62013018170,178140481753148,195732667797565,230917039886398,160547220000831,178140479787072,230921334984769,195732665831490,230917037920323,459649822396484,477242008440901,442056560644167,477244156055624,459649820430409,512430675628106,477242006474827,512426378563660,24430153805,28725121102,398961164933269543421546576,55572861009,58794086482,63089053779,55033827412,63089119317,63089512534,63086891095,34536232497912903700569,204530908565594,239715280654427,178141553659996,204529834561629,169343313154142,239718501879903,204529832726624,459650896138337,521224621297762,459650894303331,486039175204964,521223547293797,450852653797478,521227842523239,486039173369960,521223545458793,21745864811,25503961197,29798928495,21206896753,56109797491,59867893877,64162861175,55570829433,32174977212080062009466,208931102888059,195736424386684,208930563919997,477245766996094,543217001664639,472846644777088,490439904563329,543216462696578,208932176760963,208931637792900,490441517404293,486042933760134,486042931925127,490440978436232,34536448719079703908489,244119770468490,230925091967115,512434434576524,525629111111821,543221297156238,525628572143759,244120844341392,239722258862225,244120305373330,525630184984723,521231601340564,552018464051349,521231599505558,525629646016663,516831405510808,31947657369,33021399194,31410196635,31409672348,31408623773,33021464734,31947067551,31946543264,31945494689,33020809378,33020285091,33019236516,26577834149,26576785574,22281818279,66311590056,67385331881,65774129322,65773605035,65772556460,67385397421,66311000238,66310475951,66309427376,67384742065,67384217778,67383169203,60941766836,60940718261,56645750966,302267762492004626020765879,274910391472312,266113224183993,266113223659706,266113222611131,274909317206204,274909316681917,274909315633342,257312835670207,257312834621632,257308539654337,556419732115650,547622564827331,547622564303044,556418657849541,556418657325254,538822176313543,279308438048968,266113761120457,266113760596170,279307900653771,279307900129484,547623101763789,547623101239502,547623100190927,543220758712528,543216463745233,279309511921874,274910928015571,274910927491284,279308974526677,279308974002390,279308972953815,556420268658904,556420268134617,556420267086042,552017925607643,552013630640348,30507002302834934255472677865918687,25962752060549764190503218990452961,3723878398533908715133967536355,290175846595386507745562853,290175846307156131593326823,33946116849130403926250,35421892403824187412717,295012731564574974149791983,3367337155829698736959615799536,1851340786573205404646491160354512563736817,33588581533914097254983533853282548,311907879299243541086212342,23909610725211147210999,2416152825,4026765563,6174249212,10469216509,36780085503,38390698241,40538181891,44833149189,3490025735,4026896649,7248122123,11543089421,37853958415,38390829329,41612054803,45907022101,120960507810070,129756600832279,116561923903768,116561923379481,411266478346522,402469311058203,402469310533916,411265404080413,411265403556126,391704363136410020340699423,391706724319651455163306272,391706724463766643239162145,31289353326164871090466,33650536567599693697315,394124871286943072905269540,33945864629959086248229,191337842970918,200133935993127,186939257491752,472847183614249,481643276636458,468448598135083,481642737668396,226526510551341,235322603573550,222127925072175,508035851194672,516831944216881,503637265715506,508035312226612,25962752060549764190503219527389494,25962752079892577304348280902127928,101210296634,110874169659,2079965361398734984301899256126,111947714879,25962752096817538851017276966015296,86177911106,110876397891,3050432971794649084212494340420,139587144321126226558567657786004550357399794487621,114094936393,4209126706414113260082641113418,29856974723800339790458176694391115,461828554846805744978694477,461828554846755158853521743,473913975381508598435877200,2476177510334555939557612818769,494455678061052546466845011,115708039508,2297839181240535331792960917845,24339961177119318538449310005236055,23041778044314926414897535674814809,295012731600610359648588130,2060145022143449308805405741411,117296390357397353511685126152612004619517305622884,2476152119350389026202514690405,2476152119350389026210031047014,2139382855178826834701491671399,2436553755900015486631912182120,113021456745,116241895786,102822875499,696982703006230876627884922821027457634671,116243075440,301056917940763964056211826,24989077512599129068293972283920755,2416744296976998214624686018933,2060145021258005580073207730550,291385511383846930658562426,36750364204313750999420,20771653705709708026163038458679677,461828554846805749273661823,295010370147117758516138369,85080409585223917500413821525277938050,278084965896596592349352324,291386101679666085457367430,3060342529211794655077981491591,85080896343200216257398988732896514443,102823137677,2416750342639168027681126224271,102286266768,113023685009,110874038674,2436495720376259463441191375251,297423793991242605182685588,309521760167592166357209493,28042366043830084112791,229723062631056051436032408,301057360662582140735721884,309521760131563357258617245,2535602258997767020459779199390,102284431775,3773395991840173693419877044640,696981374102783336584288512231770890441121,15416443854579744614076152982016418,2466273990020326973536880857508,110337495461,696979375635865440794415236090395668844967,478750269027835068952154536,484784271504135513069195690,102285480364,3819501137640591790,3773396000105323967912179667375,37783490022612003590578,301050571450086497807700404,2198811231504886504404969623989,113022505398,37783417958417406103992,3783299521305122794240196153785,170161387127468202615645079795671437759,470287788290532664729211329,105505984962,20771653705709708188292620749050309,470277161668759962972721606,67797605706495997883648211980384342474,301058836672367999631790539,301055294375075096216506830,102283776463,3773371812585659403319760785872,2416744297419774144189433156050,1881890119114936044387171766739,83086648552810605844948581005076337109,27009186215327559356886,302266581756288517379789271,3723877189608053071708579172825,309521760077484981921518043,170161387157184808187556202357419348449,461828407236833154376339940,3763492480381354750471275680231,10304702164991478401066422056653288,111948763625,302259497323744320362975722,301056475002715806500065772,10304702166201142054406405964435952,3050424501049752422387882791409,102286004723,37192671763905632932341,111950074358,4129922732009881355041239863799,3793203041324257920268678074872,102284038649,284130628156466261864092154,3525797111177821447951515521531,114095002108,295012731672674566863458813,3723878399419406515654096589310,2357267556681259363553881133567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 94006203243352055125911808366285649909604427429743686603427082039942168742592325497249836147868893193934823814056206190183105767834827049537645013466913052617084402215255825407466079912557212170658976999613556839984122015078575960638637268685638163598503305490954621551289925521339205326434076483958342883263215372302759232863457582299606412011812542889211053509923226438991657029567193409097286500657272116301935494600408276943827991807599868361819046159169724014287804261027124562353755673257089753653054017827580492188365601383967879240540743246637233481568147018509934866877808778620076267707825287350555291502495389492134999228817088957970410130408335403105487390662296479386721832969620310435294081805595345539663909692934733342095460355246728055869728932193259877261505525483717469554327004307994225321349722681173859353253553169175408676940367019993236363722475229437536886051834976522955985492018955623777247444386544269505636052895233221626708523691454375934930470863674178838090140238811608477764575480148730435853532926240200849727341037506078741024018015433406642088455589353004159365066640208073068182223743737865914380410501185593176408063557303556476833412826923643231589960023192422974379774627156045566418089517368217237361004955827653225127830230649262803993900987587544304672975736778455742274436893779383873086475774594338470586530687065345869207603053387067023089681584508452172920640133717732745693136914333016922085400764634366344261550076008453973664301594118351679269379228016722139549501176740695039173430488305540560627892665227903233687409039536179408713577636827474585306578736167886242224558471351254829803976155760119324650917124751543014566259344993553323779419545793432681712115808593643397986953216913924799520657882853653493974788810110710759372209808506274769300705642971970584840303566252236264156896264681784076035949412554094763359364421376762295382863415512184934238568395970696323948374512746429019148354462752398664664004023303957853358383538517994892230803892900067130248106196780198704280511677998287020648532020225622436199484485286847237829689168619992480617453444945329058464231090378806678619413022126294897555352141802317885332953650336996261189569970934658099083112347933660304827446705636113242309323353790192847007801419586466466103315968448849468749429087171174564524914958640915153349536721499546733704175219114743711215028828731197257457845106635471907237749565622945583282152154816988136759605717165828719556903915550504081525062001330545564388078006023577762538274539024526661164734493203675295153614285744441780853871318120523310232085457398763959333454730463691329724479308838935208854906883670575280746540504981451809424348043931100687450974885424556901233611654991097377536568350872143292620171005144585317344274265874621691312905199399318664479992233880770446154180058685242591123411579045893290889295598655666193545437974575873429321730233118108643032091835479274560858603720558861597817383860237026980938150682875614221874633730027300023633391213716230480713937481341683613344473452504032542900488537542836548083950452557237417886850976876148726145365325675305906588698719663341923656764681981737455094639588117098173282434508182750586530966898745264354119311353489278026874979370796677152586074368700889478448223047615254439137460512785906514182999976197642175624449583587012627755344128397930306746931457330112571221724504454117875425700091002018503638533480877422327042088175766315936569882954055865908217420546928160223161101215357467013873963122320273576968158156503147601778149338196411193622047008563607306474927714844701525785495890637441693829190593253792135040842902149681962521377245233487843578077549382811867922137433938820787238220242137955882939275434980727962793341255051267785561620906523441262249636429517449779219027934406413638208627599681859809983125409596043520831123364340727588025400836002008257809347954919254150528045517193010487308338563954093053744068829109362054684494708094059336511025510795954404171870398339010285390923048247043693760771483558241531088449289160917110021371933858698702138847349441993795626185682444580267420809030727113461410604878824932239670296569312527030538696817873521893322756051978358024759304022521167985438133819039818158812298738316781486925996022692994599487509108464033520235697779022089126467491864676602312598224898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1881880445346907620353327534592,101211345409,2218609807291405805607284118021,2218609806404935159401411449350,2377066125382031045289468236298,2466266734841771506305476989452,302259054529800367040696845,1733320387077744279796490441231,34536232493505190302225,297430878405763610013012498,3050428136091370625695795515923,3773381483992360453135567819284,2357267557714277038278685790743,24339961177118580650671964993720856,2436495720376259463441191571993,36749283289814641971741,302259202175839138057359903,1733320387077744297390018794016,309521760131528172617110050,696981374102783336584288512231770889916964,2495908376090808459675139052071,37192671561568915329577,3763492480381408740881655829034,302266581756288516842918443,37192671561572673425965,33060294644287072670254,37193104116044647141939,33650104160455031427637,25962752060549764298607202233389624,101212262969,29856974740725743986936139547644474,696982703330798953933988280747377105998399,30830530399284500837764638853993025,5397395638355251557166957296275062692178432578,2505862680440595587326104212036,4159629665732441675994727584325,3179170265135377921183987667526,1742383304118481565179821715909416628163153,4120019211105230444888229417554,2050233034920795848607724900948,301058836456188620449813078,2357267557714295065874019062359,291381673758449879160754778,24989077542822864908519858592584283,3773395991840173693417729036892,70456386216624323759461067773664432736,23041728506159402222755218484400737,139587144321126225908995719267816375785411184464483,309521760131547963826410084,111946928741,86177124966,372358007887384040822149736,43204940494870398008804077117526119018,2535602259293131199580342620779,115170382451,20771653682736427095553918586753655,2436495720376259463445487063672,297423351269384840449135226,461828554846790351815905916,3367340786149004507199608328829,3050356800613450082208637424255,3316414097672258510015434769650625908742040448208172671051379931484840,3783298311641415349487571767977,23041411585044945912668983036089002,1546380662719439335259263543120619130131117,30992789678531565876414272769594030,30992789678531565930457468298039983,30830520495764186554687255288386225,1938453072505124126963317885601132298506931,30506011840789780536677421177148092,479948568225676996370371262,30507200398640320596599042828145344,301058541254246842370396867,30506011848043778176238361639555786,297423793991242607867564760,101210690265,696982703249649478249851455884525466817243,479958604479581744309408477,70457359891139638563532955323616924384,250275687007998150288773869,110873776878,86177714927,696975387951878086046353748768250269405936,3060266366442401038075685769969,631607277945756658586032111525664624612082,16795033614405725789922482620338934,115168023287,30830520495764186410572067213316857,116242682619,3773381483992360453135567295228,20771693327045848601883083359392522,1938453072505124126963317885607733932200715,696982703574227489305465605738508566008588,30830530399284500837764636974945038,302259497341767518455141135,301058836672297609680687888,24502240263406274219370601326875409,3783299521304960605267365434131,114097165076,115168154389,2047375332365407694500056957029573159162646,253228318989209752806616308309103350556,696981374102783355927101626065835537732381,4129908222390964493305439720223,691534197451419366315262964140858274222882,1257898213499594034883698889509,195868859424670205243167526,3723877189608053071699988222759,27585315141253940271372237661836073,101209379626,30830530399284500837703066202313515,3723878398533908688737902826285,459410555597551108461859632,3763492480676610742045980365617,82955506483,102283121461,102283252534,3773352469772257303688145933111,309521759464795296782259001,2436495720376259463445486867258,115169989435,3773381488715303467134850044733,5709671416650001142840271284790201343992959808,3367345621852282965716307153729,25962752021863695313052498836362050,309522350517419321306485572,9367738247823555503598480029703544266689314613725429207879,250275687008068527623017288,250273620720460315686310734,301050571432061101766021992,93547345491899337273901802586609716190239867704227,25962752060549764298616000473764773,253892933046530587658666959617190630354,766339854269623034735167462756512141744789944496198648,5076196992353659668459300989785891908617143279554634093567]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 798229405099523927015641533935472838027403750216848280701862571963766338631359142732722806799770788376532337474829146903718493042469294328096184828108237959617961225467161403062266396119534284968212413201365712269167982268624468448097323246730020871592277184975735459105897200190726259514306256606364173694469168999851865992219542357863148393437611294111865529519933985150475658126287014385255710649244870592050056948156881343014218080147144011266040321637070690455615499606889493274520403093521390896958400849816156456771053190424969534920635901816476453924428893368447883853107231881010186122541767271630694036120242281794380229472891754934138967335111272567890384867337287796076110774026153863422632175456122655613807035170561315067828236207759845610329769675460533442622059698423579226794471419474040244354824737680201370628367693389946780879573716748870585559901595842841058113711249977462620717604805842440263178643139893528364343092444000704022255338299728766024542251936133289388681261023857305824942988416768704906118805067598588087220691139297544850041994362515684377915852151297672356890678438889976321029838781946022501953276680915019458608904318871617344127832288056018951170829401291370646294599366016836957396313566378208126703098298029081736695812485300811163691658411536975882935817201713597101016937769052529640660588797580226932818123725103974726141834836480863009888342894417687921443471271811568953994998547295378317006659784984918751612612658208076622340590132692012784118575006407404023618710756250013061297704798657136926003599873148100288400270165308419071336329056899310877123654687492422412850700646396118412825002609934286185770316311250406626115580774201479705785614453169008328645350339903307627831589260995155765123643064811297555998836433664574001532470991425292526969947129932589076469447723033161165886179226371780208796788138916502759324343947562805138692132479820844696250280276230085536814428049887327529116101876387553816125420308287541014504869204690855468640671605696982932122159036570283073065609933594625875670881824999541489365299794637884346308987666492994187482481925017056422801286750045715124065229483556516164592497931627976168337298868431529584606290764612038680294449647291376020120198823716196142893313918512254631315883857910373428654697694215764223658912076197046905205076389076463405353823481497231089188341377805100208021687409801822291581495046639358658562048860602660770705631545997281257499017311999969363407263114102801483213523806291113223464641418574142816511911680436919477088203232530982451103243010527356331576770541050993429593106256794743285283142438653834266356824715927299420582415824008807914903804772842108394225984057401120503076719085368823216149020065537947385925276596904364193763721658158914094379555839777205409684867542555938769535132207279487114612459297835720050279934087999895884022237073028132196862406014947131260659038536110936821381979365281406160931545977480817216481676492294418168978817516633024747479139801266841093040811964954689108580825567699143518674499267468552625660352465996198854961613462576523489030901755990371667058219030687914750443512957592170330336895866604176370829088223838025844970895475611204959680895647163800492943715705907122542700305016415424756250051986)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [102821303324,696982703330828645146361929322973008729120,696979375635865440794415236090395400508458,11419353697741374890971057063183830037727974468,3783299521305122770042350048325,250273177998602546657006662,3763492480381408725488492254279,25962752089563983969367094224262218,25962752021863695313034906650448971,250275687008242279992562766,25962752096817538850997489246409808,111947453521,86177649746,3179160593728676871368181158995,3723985993964926174641589589076,3763492480381408776077034001493,374776154674522877107835991,257527470516024240295744600,3050424501787622185336264856666,3179141250915274771736566305887,2476177510334501825987165656217,114094019913,3179126742034551938718852584779,14318434239996743694355895418622979493600925017,309522350517430315079472474,113020540255,86176994656,421290750806430322012165394054216728019907847810736686545901622700,110873253293,3179143669062061910572315121071,421297580759000061761322970214212473473615836017510705604833744312,36749643582189316871609,421299187697044320751598512176304814636218358220504488397669045750,2505867511273321378157464786424,3179183572322431722944424744447]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 568495113376777422510265389982707916119139615085879406091284945738120246966391625996164486254058070064513890458651267273751908625789472993641561506118617854907186301327533641204394860122017071713355330996471270989835079542191317367261694966470446627716137878179173257916702192563897221290180780792125437715961047311296470871555399826070138945288976871596320051466828253925249517485285346664257347198577073910799313819610578948132286856815783554795260833304910738767583023548008949405539141115202325669134930078391001126143107761014418557262111470430052650141302961094928729557302461016304857735600291034397548534436268854144055289652933332399882310737590458788980150121763884182487894644151673994155666242573121001520867969644727686347677475625116460701866578483408524946151294599269073141741931921246508260889703193847859915996908417102429685180771799868551569591319990227440380585105222831833087463670648888266560495449296386518884360809471780697780793786996100874402856582298537673971774051772771701797747840023587805013372237327597872583724562401994542950872420852656786978895624997286723952290378120193245592792804654930648469186947844171753779013609309232801382382227924700279488866078046890353947474442696211417432686500474481266775506440770018417532177868081161057477043168582171952405507472436542128566612079163313872112714042958625931068100524402850602182678139908795758192978957464786872847720122104282748436192122633331887850993649764475515814557954598909446247590462992576094598029820311140894837181096060274251565395315854766196799976103423079211720344088431634231656421689867065937376192420504457491327878651045481900075068986391702101303169614555404909590749053524796434251643657353967225436053610488898811043907380469821571923612058028442563837159918917103659070617426958739442564342896702427196033479165270236056137260361233537534943179114262244838510865199421927088134893896965303548890548799241902169304167803106670064354326870641133338410817866163219656532315294997749963908505269080507685316439696603334405746696101948752135841043953313621695387834649937291073576504898504864504676336152459037778385664044344550686817870143491986772139111069079856359252690942915903066358822542132895420596181854516582728523317328638347336524771557497885569835686766439104564433453639031133152721395371550277035489281447674814791521244472444614138913304844184442461121892101007887959474726465775608910686155705661762502848980581189025090942246113765059925305675516557544485684025034246550465869094326962046452217803106557056816367887369778083949094140159907046466203825980030478246419394702785705588385003128818322142378283655845541304752049718512635243596655113496144384751019917444460671716462488425317024949223100384501257668506881669873009114605734986807298642905261689344577005499017688264606681919187269025524722882296018679369387518182115636613144924756701519790758767080159132822317757907784)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [305885979634683029876971029,2535602258997712979467032630808,461828554846790343225611804,249922448552422044946299815446302037589,309522350535497504375314018,93547033281464563678130799957346532340675921221316,20771653660964250979713447868929760,2436488466673677744486849550049,372366714822651027402135266,372367305118461386107786979,93545338321383635806786868355567400309357359830802,24340010715273661904777133165549332,2466199027616526871086307972886,116241766167,5397335743342004957008384139956039195459458840,766323411528774744531551399103509664731215526001284942,36749283289818937464657,766323411528774744533093149510430887299387019938928612,239270126800780247130634770854611949541,25962752021863695313052503131985894,7847143492644879729539268330418665004688366291031480506347,493702795123790359373992490034124615004586536322325285163200583669,41524357306889981153308835432820993409839595411728315689458201890070108156,96915920894,388084079850297972158830591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 445892050062488477667473322191255001217436016253659731828048324740613991871409043357822506207102773230560233293717753776497853942004910743711482380739144452434763906876041645402823768081422510853629994178406074299971824299126766780996627404498454907611294066665543316854972776208732195354346545945833871358400220115118590452716824361430839801634484983127988108862470529007431472899537252498758821463870055561941602671538527922526548943119775327953934594837473293911985403505185104830402806202836356928438141728108065274825384036834844004215162065498695416536967213174221921017426573009790468014505506844009958707820914058147668483683036551416651950556476288313615676558083879669122786090279745927199364018864252774919489128498278241793767100859364936109205549935171424925480912977024075317319128870747164466901129053922765735142637050264388784195860443044125790324540765255433297485869640792213788929587705043122323367263997163060055456859767266295922360368415721749168423339593639683551346385455481923785318408483083414879422927179209129342550178489040767581265413067924858138605552363000484964534796425468739224377206406455639247934390652487858253998237422245710567791214894599840390804253947924652395962295896928661860555374058502770986623624971233512192230700733144824659192047330152955852763495967090507772304485340626794762953410985196769753479764592794426546378578444014906783339450209179849513266886546428592685373853197758390469975640360706588187103169098018584630393580456491021519064734947606622054037286024617124769373260002467197215895079187979903502006920530910687750779853649285962695904134060239984062051567682290726332675549269722615847562530794467081683775780915374002046288613907628544128771084075786572293526306392375991452911499643888906587980164276653120709556688898226559195434146333040599773291392366229501325694841044197042855585320227405169134304406023043739290721722240805242133843702105434409818429627814498799728544364966524579523801614671229598772718529180647758638476744458977284675175685880588459350006572244893295199802931349995593843925619984916301075596741321146722206427433539466050167088975099090388258502105000177296338516431943227142061657933236039821582837787406160720095375695141718246183812199193696078075655137823687360905146796441715900289082671129602085988643904687252713152812318668423508731745574720564540827071423072618926097236289461238367279988501452511282184973469474686672329344330530694501318378892626301126560241628157844294094932891368892516355331576410671395301958612469111341065790884157172896834925509071514947336974234392099275182345470592962614242918189808189790142412793509532443167398095956747841816738123951965405556096693461635437218993767551327880246919768436893558772395516680239608442454571961848143029304150530215270277494034282572219406348287169849754185369677337743817074673453348)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [67797605706496000835523644320311875702,309522350535497500080347301,93545338321383635807074145398377572545322141259943,28272869506508619188043894989731356994679312237284274726782970580079384746,305893801864919384413313196,3819512132756871341,34831632655246777522351,3050424501049698372594478258353,3451282950034173937664128176653201500983405644758737969904171885697204,111949289653,3733767407458171298338078070970,285340734711801393967175881,696981374102783355927101626065837685217483,83086648750900355681845256572353124557,189424401348636873194902144500269455574,680645824944624516937202231289189549873375,3733733552221550857218802981089,84416120135595684984141948115236296934,489630011036498777707059432,84415795448678549124482310457865509098,3723878399124258614864468777197,32470161148251430590703,2228553225847625515833628432625,696973397761173752458366480077895551162612,84415795448678549124518348053125011702,454574999821002989960435960,29856974723800339718409370964760825,37192743583977506773245,3783299521304906568672933288190,26043881735241000870702729293338885,85080896283817780883480220993607145734,696971400267890731298734947268478200387849,696981374102783361978372380764608531011851,116241963277,114096773399,2436495720376259463439580764440,23909826915584906828058,295011108088938300936132891,29856974733472189105270564448540956,33649779844097590303006,85080409535713575534610490663407589664,35420667275173707651362,36601258895891119216932,23909718829193849739558,166172485690399667443894345174160054569,34684040540910610684203,33059484033738884520237,272041074722333990310549806,3773371812585659403318149388591,23909772878986988362032,32321614270791040506162,256314707179050564649097523,24339961183164980600127593654917428,696970071039894946381681397786508253993269,696982703574187872805471228394173193689398,297431911243254763545631031,25962752079892577412450068075026744,2436488466673677744489534003513,37191554706249824999739,3773395996563116707419159271740,3763492480676610709047746140477,4129922732305083270417886910783,301050571432061103376734528,436437274973455094019987777,470287197922664710911760707,459410703171527897864083781,295012731564574974148909383,3723878398533872701722326571336,25962752021863695313052498836494665,33060384698677232179531,2416724951802412891149093476684,5709671416650001142840272022768066078206073165,421299188261089481661043833321969467642406775777001185679764265294,421300192425730645608145014538601291294198156516394376351366158672,421300192450265541500267142049120167664974950908698498711476410705,421300192842632296295466566183147305086226492603962068332260006226,421300192842632296293593298139293675849006513649123010835859282259,421300192818097400401471170628774799478229719256818888475749030228,51428123617904954240180699472587663330520696864368250281957717,51427657640486404352596015711213573902231605167248561482406230,421297581396640935996375266768477891383775683611804227750457153879,421299188334685194986650808730570232546378205814798010543292455256,421300192450265541501426786246622115035880420585719941263768066393,3451282953047354493963411872698887899270287070463807763704217716300122,421294166064743763950451345601854165710229812366080085847144569179,421295371464463321437621523866758051147811863561696192733199112540,28272909946428217762590869364939739163435119930375773857919831853520296285,3451289533659169627246710047771254007497514006097624297386939800885602,3451282952243909985771875333106983109460129179636718221800187668371811,3451282953047354520897425502452273828172543523274509006489950664694116,421297581396596029166271195502188565704924082538753947961035495783,421299188261089490795473689926526071933793321450536713566320236905,3763492480381408751883483224427,30108185147923100735852,32173968282603196324205,33945143970446965807470,34535439789602838223215,29517817271173190392176,31583672463447323908465,29517529023204852636018,29517817253581004347763,36750039967126250625396,406215605132538870822869365,340930363831959589640280438,360275538129070279925766519,442483380261475680100227448,336094070185619924984600953,336094070185633119124134266,319167042423477278177630587,319167042423459685991586172,423138205676134613663029629,285340291935918021595535742,272040779628476411782601087,253902021312832249476520320,406215605402765844656953729,297422908529495076428683650,151133585431458815287269763,279289906697023172663089540,1257898213499540007081870236037,1257898213499503969488221247878,3763491271455336935668464654727,3723878398533908715125376588168,3763492480381408787059264887177,3763491271455481050856539724170,3783298311641415378067088447883,35049271596843900279592537636477324,696981374102595161235098419262847787506061,493256788495342665231178126,493257378863210619048630671,4278468278593876283036271450512,4278468280955347790035913349521,4090253029095270880087980480915,4090272371908672979719595071893,4090296556919147956344774662551,4090301392622498481251604568473,4209143638755366494641562392987,115167762844,115168221597,4248740792394188442878695840159,4129850183324784999436325656993,4129886453165805148516367047075,4129898548622791936488379914661,113023031718,105504938407,475112864947218479671548329,475123491568991181428038059,106579532204,106580187565,106580711854,484794898125908214825687472,108727867825,489619974782594029768022451,109799381428,109799250357,109798791606,109799905719,51427755732175102684135038254266309330390463490479619610417592,51427755732175102684135038254266230102227949226142026066467257,51427755732175102684135038254266091452943549263551237364554170,51427755732175102684135038254834226702813024545392341839419835,51427755732175102684135038254266031956866491717633771112339900,51427755732175102684135038254266170681106063527888830908504509,51427755732175102684135038254266190488146692093973229294492094,51427755732175102684135038255483263810129877998958653880572351,51427755732175102684135038254266031956866491717633771112208832,51427755732175102684135038254266111259984177829635635750541761,51427755732175102684135038254266031973793224223795841820694978,421296174957978441188434233380278915159982007393594546698041858499,421296174958002392277311435502386331280699714705142663946550811077,421296174957978441188434233378948713608536116240510390169430923718,421297380553872403913805161848751312982389024972479958036159306183,421298987491916662904080703810843654145001218582030657862392256968,421299790960938792399218474791889824726307315386806007775508732361,421296174957978441188434233378949362645643433093963956481472338378,30255578934535570725323,34682797512225863113164,4863988760683452879,6277664516926457022814472690048406435381216183157686966738,6277664516926456935700856556736713897604232524096682760661,6277664516926457022813142488496960544228132026629344893400,37783417951811477477850,3451284597949457225024803398360980473742256247880080356984844318579166,2505892906980683546669371759071,4169536812676645655879899421152,295011403236843491831716321,276876482852898319552911842,35420883269812655397348,272040779628483008852367845,2080038451905889861829583647234448985889255,421286934304043302346079750951755154129757325355157415392938203627,51428074527164005526424516005303303384776711452375392990435823,24795342688717003561457,305893801810869576514279922,291385954105665107338074611,51427657640486404352596015712106217802239192892830622784854519,2416750342639167902335458449913,35569448322215824235003,421291755142707983880552297323003220596433295665758615171624770045,2060145022143449308805405612542,249913037752058904137122844385570724351]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5490522571703468547386040444682580256313351511752457870339444482151994270192359892097246288558645733170681766153334301975395329433812674632364850785683412976382294637386457542240975348416804625013763057539510282419074902367637832884660643050212839264764365885348935470604996159534975100274415335149675346877068936882683847761618465233166600858934389248154995492612362482539254186348836583594229089475714025621360387807641513971281638586748406705708203864312216351213342505435630165514867709522938628809520247680552939947918697437923375863927219112106353984286190797640611938804863248124258028142249935269426104051960435754733794429210184607399444520231661859556756937175248272627780867568717051724127714595379155678195692836103846524627697481255859972538700303731504473356959678787315036427123051553796265004760827733431335270203171991903687067392307473831693424031983630918226023582933925995688476048082987753852502538545845328417716815802975750537207380537390923118922563213174348562392106814087602031842514435685414079557113955872841340966244004711203391254780516491090426713930887417512160810638839054248407437410204736027707231230007357260103683663413176488720648976304384942228993457157680680079770863760972107350006362021284158294542214292813236484389926260412412672744853237813243319601795595790910559622794065816289581331282172809974201794109074926111434304573289870777008087271386389596840051937700266713406362800773418452595989432832541559097906046203688948914874380198672829228786878088802440369019731626372193961645282559347200959602586855634021299108962744266974978614701924733085134560232738698907267500824019374650440813461175694582455803712819035800265094384199132446258586785904791086076781329824540511847525806945516612716153926424377709747655030312132635342840724884640357187547110542954405625179386822479116044369012716810298706272504514885656589821894175886830884155350668393046961866088834622441474787018976704320852319454201721164646132286864031194458590051311579747236017425753755584617903648973631188255931366587963266396929952700837099468510260996956179137412873648363239358798187566641609434659909833882177187301051045704553918604618307401917914624384461512006620399457720504101720282394755365184653782036159719925152430172877510977925704712009149558714243925272515409091087757345353291690162285717756043227807698310046242945895864075328437413862968374263331546651055974503232294562880871724660539262712085830986574684866432030345786695728356461202179535016216712987469758823747717934105037726367241636156045767943710990425939364253423201893982349661730934539966652322785319275364757456181693764397123563507642025789904625371222444695466014858870071100902809848137711624442359278721279494477443116657993421819659388939223717590094255158006981115267343423319584075311873276240624369416017390719251506743748290723547849560682120612815889399329864861209875200899129338557383774834198083536313897843137642505352685841779393884390446266256682392917405319594071857430769463324490981549366607322394635964691007588941265514489135055923931677717923448787480881247911571751751441748981693630425676105319255246602785814962915249033847341570083856372244055597637537871710702784421601335614898511379699618277501936554699465375897232081789839647963377174472346166895095389752858113312381857085585868836476444517674233881338623816168110852303681005315699877518214349715373555793959912671473153713245445120425040976588993068718007624444672498997127249237633978580423723090809420846678636784762425032147319817020831863694105648155516920702098023928763805041475404009531953994845226022392184092098953774)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30506962616218127946426125511301632,2476148492572930182314990344705,3819512132756707843,2416739461273719756116578146824,2476144861072528324441068771851,34240472021809630517773,51427755690265081687410781752577307303694764252969018466408974,20447046011897116604632826269276688,17201147286443001141712603029740049,231610021363178727190768187981010170898043622528940360456467716844080333330962,25680461966938727684628,256314706512447436019898901,183777976401605026627983894,249913038346299138246847887147439757849,167502525477800362327216208234809530908,295011698492852656843921950,302267467019816075650636322,2416739461273719753907621894693,268409573888093161519684135,162184639830051325739460439622682810920,2476109802223759500195002423849,2099730083277322035382734199339,2436525944407211570107343936044,264782796933714012697238062,34978161647371867462191,2416739461273719729718365952560,2436488466673677744489534298675,421299188261113437499801356770840839309777377747813776021036898869,411048357058066173695498808,166173297343346817027320409715485776441,160190797717480926928280161294508759613,696981374102783355927101626065837685742142,277154422952952319775224271699651992130,85080409565402373451361176314947869265,279811905220486822755186768686405524051,3763492480676610673863373527636,277153449228916991009379161167478528598,2387020430027524740010880539223,1248192556024252897748193200871352530198125431272708710,84416120135595684984069883924128602727,2416730997464582686614689028712,304682365432396758633716329,3842681951956134581177951197802,460609592719251970575702635,203121971115918910366685806,24989077562165678022353925388540527,279289906678997778231401073,299846662153940440689711730,17769470778161000238398614088030836,3921925832277013384419533462134,30992789678531565876379088396982903,5174273840196140618334971227265175119138003576,82955901561,277153449228916991009307096971806907005,34535493832798366833278,36306615475246240864896,82955770497,275659880251032605258062466,51427829339857761280817922616024322804217483380876619704867460,37783490024808610929286,309522350535433726526888583,95841589896,28272963854800810794438688247822796094383934994428176397351820754624092809,3109858921414632362678089489034,26043881727984345999176293940337296,3050424501049698372588841573010,22717170333585195676965467746671251,2832520458062155433599218326167,26043881727981984815934859117730472,4549874753373461475668332866597104210155805356,1125473186273193690495435806302118689965776031868656307,380168002392596665094567311982422365111180523290696379,291384773153545293903960765,2069121502376488532258625379062502541662912,421295974360472055560578766605162014804701772584160861348449655490,2436553755900015493231129434819,3451251684643919689108831008951947391195441134001552514263754700921540,295011108088942715088804549,1747774652626075496879013650460163879901927,85080896432399607344587011642351164137,28272802101705035488008209097795556343119383269693209767872761977021307628,154205295978110067628972771087208684270,28272761582791173720312029316266128540188854663204106723563593236147510001,17039685887048791119097532441885587752400952052,37045314008291889781494,2436495720228595432264582241015,19960198792695831695346796050291448,5397357526731373475494443725714463767805500154,421296777706879580394228695742139912348220129752563648958806530811,295012731672674566862412540,2436538037945628872629344213760,249915310095089526554562803173517171458,2228535091959916952035344521987,1851340786573205401017204944316600540601093,696981374102783328122250460749541778823947,75529227005228871135702049142757231277619619600500240580483853,231610242556102295643090811585591629450819745003485497540873259443208491801367,85080409585200949090504828480282991392,3050356800613450062417428781857,1350403942564537833399225782042702287706928,3451279660431228163693275730072271841805739753843497148199293500169025,28272492006361566016410962485780008472147266154508064369051085247339207490,421286934304043297961441034493836904069755120281347839475856612165,36455018197933184129863,6277841117842402390048652537500884438766362100564115757897,302259054529776176439073614,2436495720228595419067758451535,277154422952952319775224271699652516692,51427363371406620019863052650779277583610155594689255977163608,28272869493342773918734651245566018042009242971468174916180136122913823578,20041100651352135686653646905908062,3451251682433668761408910335333006559483373718192440366584802384452449,297428959638095568348846946,696982703574217583366856150855794340371299,696982703574217583366856150860193460919140,2357267556533577324573147831162,25962752021863400093072131648691067,302259202175839141010316158,20447154954256206821151155791469441,2535592586705766480249178594178,914746799889189085788320324952080806714243,295010370201167567220513668,691536856150918650112532729344156182190982,23041728512206245164304390127393672,25962752060549764262578405214034826,276876482834883922386099085,28272734687019184305202266371383704597069304212531525431482522048171776912,28042438110221288938386,3060342529211758617482721500052,25962752021863400093072132722432917,290166990302589734903618454,1990819170132204683243821603735,31879811277092125318041,696981373615926269470915442552304879704989,10142403264407387126731452154551198,696982703574168047623575859793126546119584,33208084954392925543330,421294166064731790232912102846971052471316576038370799705803103139,85080734113695610434880810926968806310,85080734133492979066594167933251492780,231609579934491972599792092787016863832572066675507950349958768531723766373295,2416720116099134423836301368240,85080734113695610434880810926969330611,2268172147088005049414071229367,259947093583189105867267001,2436561009897618968197820128187,276876482852898333780483004,461828554846816746537982910,28272977319962795376940411882309094875729681547881699996089163294893317057,30992789678531565876414268742540226,29856974740725743986936139279145923,421298786796345522591523445937979382836326205699058744342275333061,24989077512599129068293972283923398,304684728399065841694841800,2991065034675804242282220559305,35421784130496021437387,301058541308287839143500749,309522350427382521721101262,691536856231969060364920366684918390987729,256315592730823900019006418,191032713027876604546390995,229723062631075845329591252,301050571432054504695733205,28272909954657348149219368747479826248381069779542658722101904696616590296,305895130084535885419650010,2297877871589705892966401481691,3892234614885201898028365323229,3451282953047575089508196610842111520736674486441881060628928616373216,4143813095423581153,461828407020607583086943202,273244834714925284021345251,3763492480676610735434146159588,3050356800613450082206221507557,3050424501049698372593137064935,4050661917871631396599383661545,3050424501049698372587767831530,18243686561002328203015378067816971579464817646,18243686561005654557808087485114705637470837743,1065681701128784267321395332142932783121537472054205430,388084079850297963568536567,85080734004727866412416634278225386489,309521760167550372834745339,3423140386208717821,304682365954746121257393151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 58240904618154021296395424147365521200227700921247218224922083317425411511549802589579059982099661593622631245481609957167345408386291563297232268773749619525542504741204155360638273795268866675996821931747583950149837480088817203725126661610953603300897902733998540980281616866423408097787828897398579897826845264060146491360449198477693469869782986012739749254594183718504824812709141160849687127831353113861063514909393094298018601834961590079270492325322915864328292848062477945047635851437809509068800619883384021701720152732040837947614249430838562525044700204189724357107786860170645299372524698237421280442886706349459929988052320534248656875396471525278399913283376349611943622672495077949174843983934347071194702953659311680959941488689747409392859615592169111064832332584641995897153504917481511999407024008539533952942358241732674460108001971763132499254396206436792512028301198326713467535504133511895020619802447850264062826622813659428435081589055443620444308579110825573329476450130433022419126331474445117236364848275472607938853843030888021353022779196932174610301756107584849713537020994850686748634463257803867736931380314906527444479025776783800270492490380551959153719287605033897822905397499562081710266336903835124974685966759512557442181623227062072705595039721268430039440934043219080374374515674155372913558859503321562763051372584857471957707539837614169278943551674147544712682798636575774559274608698238884881565233290309855072475235422996421016751298448756186744099602556881324285044300018705762902515912418218374959111294256387422062885580899945723809436523070986414101850026979637031771746583278831993304006064859569979248636887724108046086214847353436801282562472053210115455443784787103891327859952727255585459802617100585560912976354146696503607314419178198277621818740309745181233484565973657508830123188212622437895282630387519478937847780924293119392760979543789368577381157691272099912942260679358544350434756443364211496411370683749565907960613835112888921790468342872720501550600270460522389760934022164054831250114012803133934424611298323351886865208711243615177745502982019478904852328902205189999761884946452193732038942362388699367461405610969139820272505004214264897130150301108359760412257837638812307496837881256174984777653542530496439242567183099934831767617228321120434075560979059335274030497680072576671502907485058977172847369626865101774296197869636207792218780282881354576562265826398317347690020899772460936789382079938870504464101485106073431679826712911117790947223881855922327170063404828773397894628863220331224880609461277672013420428993424522159505154652336351135557260315536822708169648737025849115748293006313614829519116780362787595528522509085272391545755312900099331373996553804777469852367298255009498651402351333986706796918000604571010829209107825403177148681450766185626320038725081647973833590497198924090046093303774336491155156617448559996207500882483180617139852139963597258695455076651888380454672161101324454193228390106769345188214210835789561123844674278662457817358860582129531424315393281876563648420641594433938257715517444695343008474940666802771664105627018131228845712401208628015642258675413614207475785587323641408803139022875049463925937475653710849538645826773363591849526440327020909631969594596506529887467173314656452033766374808221192548859705573867101832985977023747422404856496961304289152884548631776772005541678990498678062775162965683330924551387002349476267877044408976144395572312715528056304452094807987037561971059834176606389545846440116323833172060322830364210825489380982855545668492)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [23041728536384761700718761183353856,3763488853161210035830299433986,20040902584573217726409714872491015,85080571794990405781694210867874372620,421295371660634723289868312493332395209201050855391821772092251149,421299188530856596838897597357144576607767393108493639582185593871,309521759573011450078993424,455773889440793453876878353,31288920883831541242900,23204334450932379557535878146890774,493260478438632557954407448,4129890079943263992403891166233,162184639830034395465161396604795722780,32617663014660034665501,2535592586410672580881959853086,3763492480676610709049088318496,3763492480381408725489834433569,3723877189608053051911195860004,3451289534463104617815654567328151572120022014725004427216355526089766,696975391846130435672271264922239427550248,2227012519653604516969650643044061765901353,3451289533056739598924657885329197468135731490363664882511002087627818,309520579431796873013664812,80808418349,309521760167585557207358510,3451282953649784537246856296622616208751021500433694705915455765126193,30506011840789780536712617361972275,85080409446566169586263853060223278134,299849025120701881922100279,295009779797257610433043513,33059303711606328695867,2386991415807583766335438625853,231611457425177872970347393403794110319135002196967041130300242359314363096128,24989127097901136677734560738090049,301058836456188616423283778,231611126141432219679491676583821290044483181787369123947157212239291258674243,549939509884731427354822205739844720663622,577178715886279451109385750502753301634120,3773352469772257303688146197577,85080896432393560500852723380489985098,3763491271455481086042254515290,2386996251510862224852137548925,3050435381382074904257051630718,696941492232277942986023552320022304398464,36749337333015270104236,696981374102783336583550101968689448754355,2466267935355065087440246283445,309522350535497504375315638,421300192450265540038765504718217087192109768664769045278340586679,421299992220590999427803888595421131433592894689117017123001900218,421300191567440343580301801125551181198311315941902904569172499649,25962752060549764298615998326021315,305895129976429699126926532,2456268905473147156973986946245,421286934304043297961307224572146323614858369129651098627267796167,2060145022143431281212756729032,290163448527727582668922057,309522350373323924439932108,44214974365898902536844484252674918008472383724750,74445287386268799915788224592718535887,2387032521352242679496432884945,1897366486981738952825471012052175434670048245531142628026114078120945864093375701,2416735833167915194939288624342,20528215254729396253992505972137175,2297829508800906652854201261272,297423351251352848142474457,309521760131583148199025885,17039446328262478808116511819330506884757200094,85075865751010491825319086883372408031,2476167837747515529981718928608,3050406367162404153156858977505,231611678348552994231629608985704033507315260325331248461947119715295039495395,3050387024349290319090063023332,3050387024349290319090063154406,203121970107112593835695335,270830670784978366701149416,34536394557122156010729,43204940494870398008804077116720979179,3367345621852282959114673986796,36306507388855183973614,421299188653489174682190548590348329454743067028147762667413478641,2476167837747515523384649161970,19554233678300153756698561294376179,297428369414349415783275765,23041778062448813709110373809429750,2416724952687964710671736806647,23041728506159402168703226862935289,2436557382677474330519436205306,2436557382677474330521583983867,1938474340153056681988588876679491552419069,2535592584787124941598610726144,2535592584787088910602568506625,28272707708975984785990613915636753912624771154781318502767313942974733571,24339961183164980600127596876307716,297423794045288006176939269,579285906007988436431581652728403278976458865303760303301979675919,2476169039441184532649277725970,3451282953046275530295290812930822641536315224339455075971786032979226,421299188604281680944204689090557083648222037705331337381188377883,10225109599637741990550980380364518357369782053277582630186,238184952586128548187151659,2228552017806835285576793922861,3451282950034173937664128131975479213506507628674511592709473956699438,25962742176372263129407868882033968,2099763938661282206735015779634,28272909951362521845643910599448427629713590009007500846400739739362565436,3451282953047182770649734898616658136646118151120445095161828454866241,388084079850313365321620803,5665004573425161177170812983153790784528588103,421299188604392428057828967116291276257892453482512625106512944460,231611678065429117166045646221149887584884243187335382052176518740968616140109,3451282953047182776636411159015568676579552578674481694508101741223249,2476164203737996141722784832850,20203657036208627144682502389767508,25560134976213558323337914747494642134514380475007756779214885728047058427655861443933,2535607094700991528149591104862,2228552017807249618943145876831,2476144861367676229619079421280,272040631477986096472169828,31288416254140858670437,212694653870081251430629978591428779366,35421784130496556473704,2466202654393805274084086127978,25680714304861597834604,421299188334640288156546737464280906867526604741747730753870798190,421299187844163892674723815344816958181668682630436732778121698675,2436525943521749829172438277492,28272909938199288267615109447365724534131284016612183148494602606373412216,302267762492004611255803257,35049241881443712377145271124761978,421300192818097401497597398626951988130993343794031153217698438523,4413800345921789312,2228552016921805903403476589954,85080490189924980418096507144166088067,231609579934491972599767501021172896064162449861409067439009986510822633807237,295010370201167567222087046,3451231931156407731185737349485143709323375399463020649657256809241992,74445774203715786664649797383481400714,291385954159734693022899595,3723878398533872664338930376077,309522350427347328759078286,3367337155682124784364033809808,22717170344465970757331703403486610,21418937649326357709934685665238419,213351479115658648808232851994165288341,421299991999890700416950020425799590107648862802450120623436766615,2436545286334863663240038784408,13471011354342784740519850506596333034716732826,696978715159736605054662801764389818604959,33507600460388297656470821191916960,149555675508627120747522684244203806115,33832128924828120125821589575048612,3169263123504034417097611058598,33832327020619486815331351280917929,33060384707474399075755,231611678321579882925320631053367746939105921839988943112574811584143872138668,287758586387072645086879150,13630789516704225927292148277976496,470294576908542163070754226,2060175245436675758910058470835,36601078573765005843893,2268149173217337386396398394806,4090301392622498481252409875895,34481304688683962324103680413310392,10142324010852117916111627854060989,3783299521305122776650427080127,3763488852275532122114085494208,24339961177119318538453712347700673,1372183347169914163839232727962813494894023,249922448552426884191353136115234938315,1125472090146976587334541048940471128627731409701838287,1260164081043365354423320582969061690717506918068461018,1725635716052277872317190557748895400794567013075860139967214126308829,2858004489124754702992873672663404909446202413766653596626785113873903,42075903734524401602905264610113410563716020494656901030319277983534554623]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 187324485808204320613017313998705852545507196221495600136820742601273286114857236225532520209308988506834634363530872713744474915206450417648717709707979246386507409214794774990626634872188046719951102142041487537292235614816332328180230458756958967081242828339547381503578025080314622635981310483655467058840592935767994831068621881601539484142406368962435734919567986201021182744876492814595814772145209947705415680706650870204822112101752684089567309358596087589932047038880720126027191584408061293634671627744549152220490787527595010229018391282179152584891808533154839666127336555295398999946168001094832499005306505623762359636266072614088985338512167187728956647184980263868228099179299076764225446518384477561839563895859680978622752752674675118281039072047155643115520992116212161699157116709784681571982506871184747521167345767870831798195166775392125899056119572087523862822616285787479842627316498956145528842189708773722583269696374577452201809373775074334355332534736624833737142215041564220313758900808505664818409466250003646404956122263363537321152949217684505765325460564271267384580983047230053153610919036240436425626956764192769957242042934634127742299521646218685964907054629823525567257934363881889394545449326617441719851243746382205467696015452778966321205948760190047713973274523651993003200182756574743563234249050959350719330766258007161300344436058659078024932930336560481704283759545274778479349182580826657577124229292433661842606357873402941149754629994754628003814013050930087860444776433104894299852275689036500523295671693425843971337816710482999031582150656072483365960341988202094608568259275318147598650359442577710851395619584130609963566748510848623967464740964918684507732401245690072545184200697951682578859080331173881522342296941307416723179116603412904826458588680615780112059855114392254177009243408555288381661942966068661257584526903308172895608314601505186921050734030625105407346032943725151521836405479216930720752768900614994725543714684225872628002289002569540135248845000268131247922476193491227918160189708415906609005026847312162843636802690783672240159169808029848591728163818646355612596962632351367964985701644705857863257138443743208816563525858808016809773393398886657168634657454667456009992136211990031140707993908478076729611385494639254389518382651912728454756041289029156105004407365093923253903216884572170326442736911218598523357780742361220578763888529790995834160733124478793874121150559543373642157164574506520015431105751654992625218191320471493886068063294567953116533717524627456032346532932477128843243923020424664293918898655954591640085958841829315480997434651953425717834497286448065724770992879630384751263200335803114871308952207531161264247503175018305467143084632131104924740551563092365690911229840636394499664669037397755332268185970858621631145519899009418484425082110071174968961950598629644113929737628371339057737148882605939082351862651527975493167123370299866998345731374487017464094657666773107846438975955878647850973416378054898565351322965007230167888155698663984745271980651145675282668559627849570450048501405535033949528978279809869764486777257057986779956421389256517080477772464983405388485614794559965858433541311009830813884574760824354068923134525144752266155883945253765350277196402159236316856149250867343809103338347516005299702742421885059161406163181258298277422587733299883979802809702572215162336610979600050597159975448924442861330)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3723878398533818590357076352720,25962752021863400093072132722695889,421299791304283645893952434887847980686760737432238127020505997021,20284826335851861729320266833141470,1633553424954927371564205739463043518439137,362693684952237913229598435,30506001937269170547213320898518756,421300192842632294832091660808390514256406437112794903812911308517,27585225980556892053241351174397670,3050430544645670673623737474792,32616690140372225662698,37192960029470452227820,30698553024673011179256,3050406367162404153155515981561,2297888753102746234897924628224,39881383658228796870685496806610444034,309522350157142350796529411,11062509097488693951017125307846814380531064581,304682365846738904432779015,37193103907136900996873,421298987491916662904080703810843654164816721691334044665001189131,35421856179289668886284,37783417916627104866061,37340443892473248227086,51427927422568455054233208534093087364471456405737291459239697,3451278015931227928228013365469493538091131613666400598860835511508755,302264220284781502705278740,264782501767774642820325141,421298786673733906700839322509282626088689569536803075517494238998,297430878387744801109090071,459410555597586292834475800,372357417537512892522471193,291385954105702490733387548,272040041236183747312164637,459410555597559907776634654,259946208121428378947198753,279289021235282238562311970,291384329711228145885454117,264782796915679820830973734,454574999820965605759786791,411053227052551430178742058,2971186666095715317053902724907,2486073775323033812326495166252,28272734687024206011119483836131790704445769505185720855067808604602933037,2169124850849731419436969729838,1238086335987229865071686885167,51428123608940468572202273698055999654733167270355458713362224,2971186667866548685143282327345,3050430545678742395942117089074,3723869935610413561351290265395,3451202312476134992450675261115848497022941166691807025286101269913398,4129922732009214690340228734775,3783298311641415384663353433912,28272909938199289199453215316043976965703717005559173305252973789704003385,2812711000024906160493820419898,9817805478959668766838805465538363,10304553583165017636569135665094460,10385792154261403704605976006795069,10304702164989707639656968252464958,33832327020622881016240913838645055,10385792185693475230774514389131072,33832128924828120053757393903427393,10385831800987052239343518724792130,5274040587752291319977939710025539,19797929666752245540180834546458436,3451269777761226121925535998179570370479704834544803391566314795343687,3451287878311356652188977161637653786067629213483090452572000582639438,25070296340730316931745904729923407,10142205168611741242949953351458640,84415876746671973370733302711711670097,85080896432395979681468193672747458386,85080734143368688774363780433075674963,84416120135610193864954839932163858260,84416120006802767036113277992681086805,236630168396478300087043061359214993238,70456386216586847059251190246918004567,67131287827721168169719828957738573656,61151628056164430698994070552520236891,85080409288071160260177547784528469852,2080039781052617337283866620197561972006749,152367255374054305724008349510814931680996633026398,1248182324174529051580930222212465619796093981994131295,305890702577699229794443104,23041728506159402204740819974922081,299849172784620909687480163,309522350517454505678577508,15416443847322498311695915800862566,1897367385975112282121221959319446249954375027822842438789612995288841006061723544,51428246040947307565894910039567179949277927011816070232055735,3179183572322485750752964517816,691534197289090749127813928426111381807034,37045548195469024042940,696982703574217560389443564147258583031743,211586961295173613380837312,6866412216730419910959883594036433905282833476157209452484,56249648879454869873399445644853802684448385757524841507987398,276871612173769171545464775,276871612173775768615231432,2060175245436675725923904266185,696982703573979861394791368157268372234192,9317956058758073430759218042018397655946250032988809207767,421299991901787040558707103977453531276958013984121111598446059481,85077488393296385530404268844738584539,1677068371670753600593998911891938563760098,2387032521352242677289356566499,231612119992888052148800563036439468080599244753241394766911623785464682422258,309522350283243140362936307,372373503224470152516607988,3451289536271081473299245715761711411679002952591215425770337317330933,421299992220591000158599330537318287558438181038481891226133897206,51428221703602226609481685504249254735600814228869370256203768,2505892904176598281485359751162,2535607094701207700931704889340,2535607095586705494857716998141,18256159444319796542711175376445439]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6139811296612148610889281070577119131078776046362429702476058424104608679983705223728915854790796603803441677509568309833239083353287320532561351847339815432659926468816350830621764385146342204763650778964952463352252328706552872297265163711376663864881302809571496838159291799997742375537752589315750589038695240809205766187553163366584543940901522163141188712701527492712706500237233086536115341330882892588346206762266562897925404414116430284835865910737391602714719370618260063446188911987675470143506913099604062474180871494672455897708239331646856422783777412146772119397452920989096645090937737555864326225888792210749724820213878081058732058474134717668887795674420415503964884149573208229635790832478029604904995843771831407573297996832951556906394984096581111612277355167591363284487196615156997816333655395435352378032974483134938593674345466534110883762127636854422381088848782618669257088268767799578693130796731628722318714144857609411545925596492104963695964347923923353387924338541614672598093582089389286420696166578688464360561385608569006065371361476899423790136002690069084066502021438026213644354424476740989026386659110502489193571167485406257560260380464883305726877401543453651672877024229394419732604932449851496372382591412238033148414267660168666393266217343756897794722336541338685881977169590507614792415093136555995519999380314799367785313129192314760795030498502156218572119725990820445770083613924589834572843990450951238019826931690889633371199660508542770313563955338805646782984263914228094728342354880276105382885500049628655544644192995599064850713075305109243464991373159410051039545306496078464343910390247168538941743664439388425700692536948870082768602858352155840783934812929433911920360331923818895032401925303121722270388560014692047688596183510654190566385193469915247609197189854945044426752982708659579597397317220532898857110995145043035279696267189162469556957611611144553188921231930433900355569144704092639941604070188696666334465478039929684489488212866905240176381662147224120576255344069376816443593197598432874373582351361482710936389772763878749999830685343055485103075952072959223108906551850661144423829238337892958508147824394153520274170385660466189953136607849413923647977136387573673707935318891750609450986656012373452858676156162877696292289084233449738997214120241557864356891076531447380446848879174463845571837210680266740019346764751605366265861090392580049495904892434884128639930212907143776728073023712319792540354422704830380339519175125440801063691989937630269733309466070393287652995756219739046576107416690848238293264414837385740000998116662895973635843268155223048761456352485741303903326883583281615752405435070964676885679371828952263669756930546489039994571455680280387913759859891547731773836337022364633535083776270834380007928735642418578479560366056915455629575809120314841506331277463784636309177169157217284951000827447969149497080195639846979264793525691938325516659687123500904776934812529438952598967537579352601181064917343028750892040589173291521690934311769556577119129940926258064785307590577774156562786808917083775876690749719833574517494666846062859980285635640887261581442847908746231645387215864929571293243139349)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28272977259073300845443748112860342622966317218441310016280961810982412298,1881890118967272017599482241078,691534862065506381993547226121776928301113,37192959791948825141308,309521759915375181981065277,36602663981590119489598,461828554846755163417288767,696982703574088819461061451322748981092416,272040189134397693611647041,28272977319957170431672599954910745750529563119121472746024837778133229635,2228535090779487476296339365956,251482546378121309394870341,280504588657422124186738758,10304702164991035156725125017772103,421300192842632297391592794181324493738990117141174333074209415240,28272977319957170431672599954910745750529563119121472746024837778133229641,139587679539010991618061380283449617961382667722826,3451289536070140651994234152932568057851921043961720466062627532873803,309521759915322405422932044,1267796893830737750308275658829,379621450422038109479051344,309522350085058363916132436,1897358345350612743613190660132213637099403885320899809624445743944803759051153495,51428246193598596135724585576726534847312914302963601831272538,231611125993116308695633605978455292656029930270395646273706503396807559520349,2535607095586795531661597352030,3783299521305050719057461846123,37783489987422799667310,290164630272441348902363247,36602663981590121455729,696981374102545613409348063619647491842163,309522350535486500937539701,3763488851832612105955277447287,302263925118853128749949048,2535592586705766480247299547258,28272909938199691007524066025175527657427459599424644669700897352725733499,25962752096817538851017276697387132,32322569069099636367485,299838396859524362634797182,23319278795876943831168,33059411971728812843139,36602375751213967777925,2476171464524974367268951892102,22433835080338885353608,35421784130494945861770,20284846164660830155138099798450315,3451182565818722732819085409054213500463047448859710595121956342636685,2047303563141056075351601885639641086566544,23319422911065019687058,24502408684908899884795727566807187,291385954105731089848115350,309521760077484977357627551,3451282953047354520907290683122081373543869725213022443326076095471878,5709682301697571530745411503067556399972753672,696982702843971547809843369277776825295115,85080734143406172115689785660422922599,85080896432393562271902303833058976106,3451282950836735719438813184175981301110608330679781954030748809732459,28272909954654937472508594319010635729965115277416978798266375421360513417,225993748123297664182642430146966757771,1053714924651991962367140609291533174364189976364360078,231610794817161070708721476843288320807218613202519851474803844552255278588303,51428123561030617978825334637551041868939143196745475164119466,213351478877943934578174558548930470321,74445774203719413442108641271005520306,421300191567440343580301822903620391815161483148612596242372207034,273244834859060263306502587,85075865751010491087161078162454323645,10385851600767780207778784365355458,696982703574088823093889658419789171925447,221259253295557662724170187,151133585647605209121989069,309521760077504764539871695,309521760167611957567562195,309522350535468914121023957,2812866950717532497529962635734,10385851581424967093944713275089374,9817646992406181923368472708719072,10385851615280202705440965206057446,10385831804610435497271240178377192,573444105483253599025207447296623681332874463935916127980478324660244205261913786039086685797960512643583]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3990870783679623644734162743675281217056424937795411148491896986142847904711951557564730430185556169523407305877310000541000310311683317795284147770936860892211862273415854836119076184836569166262536535371048755755106124900526326614896770497581790041487879885366707771680402620671041451191039344209692183527449367962452283773664848121684896175386891788553883291555890950419865281382581483121355430897740664527723630109399098225582387726167217474785223333036944832666868036802546332165347119170033536990910535073668667643589114031986970620742690575669597504602381791840574628049258363529698074536716774030596395149412114436437875128179816842560483313394164289363226171856867451167258339525820174357071607285425282220620461405308308689595958541889697833076236662916301484104467970662493836303291578166791006914597925453780253644682452649788410951247700923155249247184153110068004853799951437401587424955247245222347060146768640366423580747277233164295032902417861088162102261149199677997258373106042436079248859760307883298704980956129624483114829944982667915711289197402358527186906700713009916823781717505367481955862170017394272863118939400224995367465646667540520590984320432203747384477288716201056713497168660280342021039930786323581431724559833209937499002086349247630324422673043799506008180420601542035884858944961391689733592052892114686069018791486145404319356895069372274183103685434521820728980756016469572040811419380260431679004246026302064659360515768934342047768510195379206852799877219365418795946579096163291826293106951342274800651063024545456718710782374605747713394528102784624321145602474978905208247880923275357021473409019251205710900945856348274808708499596301659098084066161827742770651826731978698153786785398106179966150490009256919168150863418790695713670234145462452283074843328077385425530132002499569470166783258767549408421795088821356672972674037281088332678242865111278295977221015273382437251012742565566681652151547747516065636235873075244166050221841264496917090439282586245128394255854119543574717129111288881147298516224969269001647559051269230866765827013089762208062292179306508997953427141201207504431370229078729849618290203921678800512381907828950325535476095696105430909112167405860084979848576945738660718406576193239451369280082087023517525005349419938539297163080228024090989578375470541281659128236561976955489510861656311666410046474310442781258039332056501382186201838548186716283434346650045866437960517978106033264039033263632605184289446641934451201152877522286222325853231381479154690673164235477616203960933276313999172528429072139014379803696671756289587652548331065832290308197025156714057691032759735557156589836427615937449244145777478672993097514277644064743842556346329739068520598274463178276644399983540908704381846032494861865460388567273921149608830563816016551502148086779985964159184020409307039975508473140011745114704558499236012041432232221684817456571374811645099369329986147261072218248657490035723424600117169371835903141995059545905419786475291040005434146079157408301791341813450133552198165494559896787875617942666157452090578097600003867605955817983647434820997904669619832644953)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522350535444721643168307,309522350535468915193946814,2535602259293131190792571593469,6277862065545325630609716764666170056977177986433211015963,461828554846766162560099101,1747775317402283200554601264791981019767589,309521759915375181712630567,494463352555136346871112488,3723878398533872686337485447986,3644650234838854561046080103221,3050387024349236269293706847031,45749042318667342390073,2773169452988929417928004313918,34683914569881133916991,1812555803146926324958976582464,3783299521305122741461758976834,295010370147117773816505156,102809329047853028186028815217554183924158609391932914148979169184805683243081326504124050107676107589,231611678281139963125437329142682416080260153170372489402414842592662926566220,191031531319292801675961165,270822702007711306288636750,305892768649057673128715087,461844935573579579212276560,15543233645809885152800772383188586522407113581205144255215117408353791532808708170579,3451289535869101855744909985379837958837582442178632917059809850598228,3451289534262163811476785279981271307782609258004938911898978141250389,3451289535869101867720454401669256470598575961455855980120521107743575,28272977346294886129588929109561891387184313262704678801845006295637074776,15543233624098757938937602422749899127061045519743231557900402494404224568373385765721,3090490889795200951944788323039517772432998765327089477280435508400984046893736794,43401632319788385566684354693683576253492866520824364423995307355757749083,42959920553593789484288530318497846624535995546605459684464905805434594140,44285055852177577731476003444055035511406608469262173903056110456404058973,44726767618372173813871827819240765140363479443481078642586512006727213918,45058051443018120875668696100630062389333308711217069315056556549017084767,43732916144434332628481222975072873502462695788560355096465351898047619936,44285055852177577731476003444055035538658784506333986020878353835951563617,42959920553593789484288530318497846651788171583677271802287149184982098786,43401632319788385566684354693683576280745042557896176541817550735305253731,45168479384566769896267652194426494769320350417699983382116913557050368868,43843344085982981649080179068869305882449737495043269163525708906080904037,43732916144434332628481222975072873504457430327104951202355451816190059366,127330169848617025035776839047167173675826502206522415493675476204076201406813530629546856,24832019504035375370862042453719719936084644646577328407382778415153422618757796406121,43401632319788385566684354693683576293374006740622733607195712678295151466,15543233624098757938937602422749911101143960193608911883630298600566979485061875901291,24832019504035375370862042453719719936084644842583295148381069551253530664436404265838,1699015334432810012972919480972468553441566594360781544372643458139589128613327888245927846767,15543233624098757938937602422749911105529000377940205928768614873657188925899939193714,842214023560012006899948054262203874706713911161623301142431784055124324605061734070720710185864751424374,15543233624098757938937602422749926066921083284874318816441314056693439228824195900280,56375556011562765329273,28272707659606629338991917703103009757376092574602691728553253335005143930,3367337155829698736953710191484,26043881727983313431868128942269313,28558900526089675608296524681814921,15543233624098757938937602422749956002859254576342937321371163803941085426228337517450,25962752096824622490822376517247884,297423351251339651318588308,3723877189608089100496201884565,229719372543494804548068248,33059159596418252841882,297429254335577019732665243,1257883702847407272653900194716,3451282953046324573146850000904986763373148158082506953249005832676258,2466273990020326920764349260707,15543233624098757938937602422749961989170005690656206108259750723766801266847355446180,301049538324314384410583973,643803781651498107510304056231,117291216078104662915382775863175424173197870375849,31732093114755835896746,411052931922660649335399339,2416724952245188803124070228908,4040782583748739252703300101041,159656302121165610889816639257552239628248918641889430420987961187937347732854311831675833,10385792160306032874743317551555515,213351479115639299944514897552012354497,20771693319791555742423152992592834,4120126806536247862609309344707,5351970713620969439584982796492835190728727721562899067813197693264837,23041778053986333115929757148324806,162184315222353895374032518914072781767,1822468996195931855299094815688,305894244460641159907746761,1682441102953482770619957652218176937108435,84415876746691316183847136778507494356,231611457425177872970322852520495021640887725514274800128877718871425942463445,2129479336930903436314551296983,231612230515189410718080525321142088326417126977598890726549458389923030541274,365111831775401148487541724,31879288760580645823454,231612230205089140176261938830628829188342833369828351940990634403178331251679,3451282953047182770649734898649333884339565910783854360214668370158564,22433835009961551111141,309522350427382523064329191,37192960000856573125609,1851221156783989188807646457891859437593580,25962752079892577376412467714368493,31436620943808122168303,231612230407288740179891737290631442340973446855215047442533404995164262114291,3451291169320471294609832533242811084226958224234306797306222281139188,85080734133488140559410610212701119486,16771837385879624552599684522944728727498302463]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21111895940496614351499245956244950098248722160301915975506469882353141774222403442302342718005151401765895446801424708455411823170852824414464563122168370315010092213820439905128205323287077560417457492523220571884220784853157207983449748766241955570017964167086338567892134217643106011997788691761668764148358269600299518584821270051395961960557255457379446071898551341874780086076436153552537944957749272808620731967190223852648953023144058416399116868209993328700165092564790747093739348040463624524877890837369498717656780302656830322089030900668414169483581483122182587814408150046618392746883457318841430103541226321718146407905211922783908641476441611376700638371536150696737318570077330295887211244842776260306831362545780517013315851396533501467064703518574888370569874571486256693894292025439543244633998645166529364121413841052860207985277374937489389505618159102171973718314895548499224397793733415618969964800747367851736308366037856139860155133244513615060617640166676751070884246369767535518665680193066220341828847586194265184623994967138190276943233672618170601170789362733041566472559844656396447672587094307358489081726742541749382788074556577252667983246249390039633222004986816236393448575675617397488914240512956227641460107281395403716718104879495674813426381495863990038478331306609295181417479226655566689071461124637706836379079706600676237702727025561608532877859968844833245107523604723646091579664092365982257435507855316524099296557072224676547549332732361605863566283751038612914983663592934427592072299425626229975706629850422569287704141631339615398682848046594920777165460817696407511278445426166342651696491837974056254809244267841958262877234821260926302211818897925057212778994017401864862339590531184497876899645057649731155627885139110956151037255007108425273558762891959760864842619911384074663066968626211802723731476637664275340430777140292154513715794777171439795069061071224135090802690773791329973955786126547995474213412041847506146816740631886459370076404590673747809439607166926060977737662521735478593852324546787476677620168294122581278095294072438501095977126071513679209367746306542757235759569845995862543739735732233016060074158276529325485572644980212236613481477273730591773925244063884617479164149543083928649611608016927736301304698323875572032775024837681189035488501509431260064965130804583074331657931477116453136066926121701776063435561532785715043585920153803673403693234576010236592118002372654938025727428328089656823569376419070297570142934188029894584094653683436810634872011442537441290557450678053578039976205734549055300226843673295119297830714495047798242877981289500764019539141235266724027744190738776785511396745691443867721352915690798032601748473259858474589076830479822459781518585295661190490304733280944655989362019726328184819359278514998777326114981381031775210356404515833056132929296427852783317088132645099780618650850233284252267255942697908852216474970954681716560098734383259491489625584440338884009924393747646285625018489509729211384536824927033638209266984953767845218463239009525306638532367205321726169421838885545751958149991452514407162878777423482942025008001091100006154423782222903359187657191653724635491159720716084563602485760707707115189618793692464758549846912381991577529081864798148049573644431414282158236)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28272977357803775250060338924475036949347164330908292535345355039781594120,28272977319957170431672599954910745750529563119121472746024837779207136265,28558900509164714169720502517015563,212792345033652725940265999,579274657343784501690655370805927760746330578144090486994442527762,256321349069896370627355680,12332715314162286802272137536873505,25962752060549764262578406019605539,121638560965027222937717548217163850788,33059303885337755952167,3763492480381408787072150283304,23861218627869716388430823315406880517008695447580637898785491646274171005445140816989,696981374021653717518250292483452143019104,299838398426777032959730785,304685907117057158766306407,304671740017608549830665320,299839431570735084245361769,473913090099949039000691818,30830530399284500387288126004831341,10304702135968403554446448228344944,3451282951440342806105360039961636295670322747462473849690630241821811,253323468183888250789906973454617123537430078697861664905555138142227633775732,23041619587989897652028568477508725,28558900523671824005078462306886774,10304672454430092307594128318243959,28272977344639738791490690587235283488888360211818243096012378539448771704,30992789678531565876379096182629500,1604554069186609381551642420349,309521760167611957566514309,252573441568105699873661650736127026317,3783299521305122723869572932751,3050483742104280368357862974608,696982703574217560394166525173456816284830,257528799204034895367742629,8544983051467740521210543025966269293495473053323260876564552187627098017418833735194735083201706,3763492480381156550302202995886,20122586818915908034979266218960047,302259054529800367040472245,291385954105665107333915831,231610794790196186724601529718807701473695151673170495724998344450010734568635,1350403942564537838235371818403174439134399,8544983051467740521210543025979752560449756144514330860955454248079412434334196631725037916693696,127330169848617025035776839047368654019381942518100194776282710133160866686237916942738636,162183666145628870042725544627421127886,2456294297195490198988742468816,295009337021345646195942610,12668358687956731286584220757447906304490611938,1254941491591892046166398320899224114945380624599323713938263395998455573105623686762146768099,35126762546024131372260,31731696813386354173157,37340155633507915408614,309522350517430324744299751,33208012896797813875944,3451261558474634522841733866715301165320720090224689275217591980172521,264782354121709476276446442,287751354254497071139169515,309522350517419321306490092,305891440447448977056441581,421299188604413393665440757217050948918920938185504225386524746990,221258367852090647583958255,454574852247034997724980464,259946060457416992473523441,1257880076069948437562737534194,2535607094258377719380438394099,28272842528456580651322461667291905841800528587549623020268832493109421300,3169280050826692272139925955829,28272653780851109936143585695502092022988033484554469173112689540448822518,10385802025136883935279261779666167,10304672454427731124352693495112952,10385831804610435641393031767041273,10385851615280202633383372511421690,10304702149267915897954249730958587,3031252380863693282575932916713833000010250930691085508873111858350234015908439292,10304702158946406058651975116924157,10142413171556249846133802480870654,26043881727983312981501561618965759,10385831803404314033122381105374465,10142165521884764038231549381879042,85080896432375420562882314982115386627,85080734143377149040987331453011141892,84415389889574636852173257515528234245,691528878591938620259518656872487829775623,28272977319957170431672599954910745750530212334567110428420827946742097160,680645826567266807663659115866879775745289,15543233624098757938937602422774493898850334780065455084699555107334313919076376978698,1532004245303581375258412954353884020703949069919884271442668610943463987142413360245892130059,128627310138182612593645093906624390137673543361804,153551436710386915750323503,421299188408250972739551121301010444661470738977487817511835444529,421294366735791971857646528655731391051761256367436072682467009843,421299791304283637124897987616014995912085803935237771916775040309,3451282946819439651643262683179883655794561699113733246554648190297399,28272707708975180973689483266539791546358320783189297281736664110592861497,10304702135972683325216325318255931,27585344862694772468870785960682813,10385792168765562006875540051240255,15543233624098757938937602422774493898850290086018254220958009973859875400912411501889,153191100047838384541796670031643568706944450361610767368778688557108600430892602647323971,28272909946428218032250221084717251033737066241687667936555940375543326022,3451282953047575200255310190447877430144453167796950104923545103410506,3763488853160777663870545044811,221259253493999756571616588,28272707685935304980572293517798850343702704209582369349674732765032916303,2268149173217337386396398953808,270825063713431874027038034,28272909859206632968832288823820434560972862865064405115834229525809374548,28883300218163141336404689796867413,210375525024800368884131158,231612230420844415763282852082556547225291193996561484358920995439913659704664,290164629966060217620407641,110348280337824833009084591246181799307020939502940,36602375751213432481119,3179097725453571856390997419360,127330169848617025035776839047167443427971154484246787747011534813092167099663653624030561,19554233678300153738653375117043042,421296174614657535859529577472830968660830555831396454448283690340,309522350535431527503635813,309522350427358332196889959,842214023560012006899948054262203874706707328138665335978985681242369982503363678922829259576220095489384,9024387426292149115675112204876121785485072290073067562346,6277847114383620358743325927150395790478480858473271567723,421299992196014200822237846766005209011218449273508646277618771308,696982702600533162113296851814684260574574,22717259503954093552173531802117489,231612230569048420182795576058633532863091231870593574953057020231253985338740,17039446328262478748656704012184616179105310069,85080896313489654871773947971519686010,3451289534262163811482631331153881334930481364285927589869593776006525,1285060426521840917223159052494453521687939,127329077438297772014430432361548371714137121491532869691194695409594827377381749434525063,3723878398533872721526152504713,276868955662447781113243019,51427829291961064246800239456140567024970691698436518693479820,421300192842632297389719526137470864501770138186335275577808692625,8632032662754470944419705973442572006786995300586167903636,259947093583189105867466133,166173459780896683451999504693614683542,309521760131525973862294936,30911660040108546434440618560202137,212686865177167964631703054570679608730,35130401237668093882621646827693467,2387027685648766060394690586012,33797804220431612356000,51427829202160192044070991390469039124663141839283507084305865,24340010752750362258767647353644498,231610794493569301069690162439226628049926552066237517337433082999989093705171,81756933848534357692519516704634185180,124297665944185560152696701513551324637,299847251927201284311655904,231611567893644908058015470081857760952830907122288146111499536751942995715583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10138521732663841524140231255698997781705815099819428002183226380973996303339021631136168582670905521818681013910328952652417960503460359382476413270343752050037063680575325486846063717822137725675113811382979992960106527396539803992339193909913734615649180012055026719385322263005771595476545131865660022463067654266503435431468593473411686671357811035846326511125024463672856598964793466686622921527280794513442751987448438796493369637200977628122282231545272952063373118160777297879986485970229843270503198477339717097551324278135191746348930317430684509756396259131085645810519216654799238618046235076173865384429322384410430509516767621300057753713779340405187331120615481699047076521145215398306152849938082920003224821215106697855123676652871484597677364742964925790975720782297368142122800758736949773112852612333976752867042378959980103162348402240366100354060276968842757036728791721493354515422609188535249213582997698400544095547005099451176195216590860855018327019321501939538759349272202852042914090424247933173383420610087120451861365293352845093612330517282123501108287050217310835144445451932505323112318341443759780117986853660945105632371997300195811998355467315237711892411532657354638430441920203740271561674535945394606534073109045714635380073191838185588443760003788547949482246080206627393350440275668700109449106916309303350908931811279474656578440945323911734382170948454696349465232738235044611090016763155575223252384947693688220424743770711647036767274266478090565293124990621814528545612097869402541120159469047325736819164243105503561253908291073311490881668297872405799344474740681768255278325134039807234867522140966946505654885899837862059789986092655223490282132594174576984728566549946253607027010218165643553301581124775070614615906445955935370683782307162432844768867173338070480244155009268913887341867501523298343755550153052454985270304208007942765986577235581261128453834366265466118926828093942447837707199932312593419802745301954704366715725328223778801853688549481909325148580915371894986280852464045965767652159639673114314605423056904902241757240288196516761784136767494771819276515241180026425935622226674403747897642328061212355882079052628368460332368788657094712947363785387342103237266647830620886492110798464180036260696169338902967927715939771790319454284900728132248666819655987049820729411095674491517526861555035137230252342553986184657482936489801150166785822170802307524539707368119414200260998987022778526009578347093096983444140617553801102723790095416304704067039534455870550316380901841119362621201853583676104190168290221498829875581213140759797444570062093783542814682053149469408078421078467929513592820918711783387634028368932500332450442080872369786659369010606383772128441513739758211967037239282510409387850768771984540269472718519562631530187162806692129660719534806555679302821429646678794059919872579437857723761601518298923327796016769199960313497583956941202825435451380504921782045890688636596020547893933943803173725505845555054071963338035961889356154753149973103832938581897806067064841139881371575894186558173736454855603775938971724654727288067360053625476326511770009608850963784758573585775973902093434171020713747442528822362520262421393062405955308238823077810633904125159000295944082105881493341468272524367559370832185128314430273887037764854465549638577997706617985154619758438197160384980473739572114150818693301106718153676251472411645045840117764696374011287836411991509351608402965547679167717774409009543474869882492275934788)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2297888753102674166295080216100,421299188408122251713370915220688664103582864830303770078390167082,299849023030805142542394923,1633514880913130091047262714618770631697969,270821816563995774673397298,2386991415660262021921964729985,3451282951440391968696287095875802236599909097125327542000582336095878,183777976041308259002787463,36602664190497867605642,28272909954657347487181295093415839446215379412126288392726437172138124951,13381753904440361705908744330676737616475072152,1881894954818214494106166961818,1881894954818214500703236728475,2416730996874286876269943760542,127330169848617025035776839047167271740571321906044206150861714941157436608424382717634238,2416739461273719729719708133055,29856974723800339592255804840257264,14185331999163693386573534101397656405725712298099984751445596142159016936934531764559731805595381,8544983051467740521210543025979752558038834087781808693693863361082723331837681249324516954547971,221259253295808386007869192,3783299521305122776650426033930,5709682303027043301730011855023843929941485325,2268149173217211279009762256654,1306838495002627783661404677102453683693329,231612230205089140176261938830629230618092618989241515661907330844530873739068,231612230191651950162142314516846656552153845581567757191899733822531756271426,309522350517465499452090181,1742410561080979159533220449983269341931335,51428246040947307565954801732340632330922811695394685098829689,328834907061401578908133243,421286934304043297961307175570156096695065328574177554547295659900,204721233600895253465997573148742952829,299836037099420410060482431,19797741476890780271250157168895872,20447154954256502023191889649477506,2367221851732320216593109100420,3525793483219644803378754758533,2297888753102746234881818404742,14052044662158828527800918559217484228186777398064983215030028684556364206662419446507534771496846,252573441607618231214372233678394140559,5709671416650001182430174320750046927195121554,127330169848617025035776843989506633663822595634530510723454133812436942041360357651294100,3783299521304528244314002270101,35340392586737007062960555827414513350771858489776996043586161466567206807,3451289534262163823461464126127294378257413349262246429420694874793881,309522350535479910310225818,3451289535869273543137799494037664546050742296798364861088464506890140,2535607093520453959427827050397,4558181610442860447,309522350427382513131169696,37192959791947214530466,276876482852898320895092643,304674101291058318789584804,2386991415808124235677608486821,305893801810869588326655910,302259497341767516307957671,84416119897888222538150001747999336362,1132576038193868484915195230697409452713901,1350403942564537838235371818387785034737582,10280578477845933074705375375798999987842820157287435991553889082996404339107907437728070407858107,276877220794718876200478652,297423793991242609478182845,23319422840687685445567,85080734143383199721626390246577940417,96248511473791900628056373529851655696507070916305201447465773707651986192443280018778473716333193157,29856974723799454148540266781779911,1350399957476322504020524118605972898752459,2357267558304716979222925649869,1307904426976588684409377908797868148049050110745522388818389892273759382418479666773230823379,256315592190391944733566932,20447125209835894902472200525096919,1372183345871839920191896355824054595135450,299844891680778949317240795,3179143669062061910571241383902,33832327020621847998572786104051680,2270515502262327715239166976312189195298785,270825063190952745406736354,13918333619673579626274156388126464040721973412386935780607819025736342647141902339346621538707438,309521759861241826231232497,19797890041791246993900453969012722,421298585929084018887468901733894471323542088514362932418266966003,1219710258334838891068355997659837873006582,1350399957476480992978432993286742789236735]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10898957327566943822908951566270753126275064235238591200627423553845097106504664262009960742131815856116458829629404705506732789422715308861642519797645757087025001033142973084160157484828417025378038035992397900147082448013317275722303127287009091982689020737920896323380763083464984783643488051989225056585002431389547079109719112481029609928141848484695320707356039199018002251475182180372758180540028718133119122136097451330082836339619076508060871101480332974806897999452184512416758703078713727916180021243449328033571101033099920535589919933011030849946652308932490140194977866981920046663959347814916217486626547185742268501000969518050178615401676020857905544065116542992168347330581528473146872653041672929581611738649680452031286448503765163936448258562941882786204125715285407602542827658893864033718291529391029707008074177830642851526301885912272914015038775643511064123205191083589484295205857424010496272320249019940819852194487174893323901737201392662690216084475620136049286730248548810621692335800177319773293731517208342821386752810162441686666855201889275667037047364692856884156481106903013359069353091537923987079219679679184304771132610201470236095615232976989657994616500305377476502348763822923001296143459721410278028557201306828659471946289050043017295470551546818503605770574450154944221125748731799698224168383570012772727459983303911917270971985006758592075329662651373582588922709718672897780156093880848074582488438635647033308648566641568707981956579698748680780359058080612177306862034227648771340496293385845197453827554224391804573468523802346423917357821514528638423537473905792576215712764221413038313568136176463364879275730035088038828568211889322167401929745678877413985080685929749179864362617544159233342182843265514881590056136674051109090887584364671022048873351147290131838422795771527092215316406460025002008305424460634561101084965056489486588209416292464214472974432430477971704284751205656670556258829062299547766068115237799873713226693953855004695008163086544300859939672696438658367229632471932203192181295768090162816453965100751495180125923388195677630548987495905215820009482549713429000251937660515958846158958964896104604285024741893344419048605615249796268935319475184147045797872979264476044285216702482180064600255387283800908612030861112350355893510370055562846772236642795212861107045367592263683496026052827852722338743017867839214475776951185328243187648825655631245199590390862328934701282111830428730264111816316943667721224129733410985494624896725137940222208433039526584663013165846818495946214036630668340487509126295162503719683655047974161706015322487067972020254387211615121577495247477284969035865816010764336728253733541428030481579960871226917535371044723685811667435871207313418284712061470595084097022017347401418058380838195237338463915124870505330384075551805610818621565256584215982405387265173140320369094471485138825393543126071066474375744246782612975824541625721657808010944805123671611094286212531902491119362470583014900773254136895298145940592327512871076490486514428630164229798658458495792251945998563869075826707770772548948085018342331399067379713878)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [24340010751541436493220407257999409,15543233624098757938937602422749863206273713959710912875344373587614510381389150562354,28558900509164714061609924083755060,28272977357814221254612323875590170284629710308701461990195532710246525267,2971186667128732985183248460117,2466271569954772120498770585942,3451289536270713764175059806949634267544540923483137066857969335839064,279289906697023172663290202,3723878399419406447471489755483,291385954213817473924835677,166173459780907564964967657078699665762,2495990595001978371718526413156,83086648750900355681845256570205645158,51428221706616208450275768018169671125333035186560237044672872,2505867516734332337680407636329,691536856232048340511687632346929394362730,631607277945756658586032111525663819475308,3060294170850177880286506002797,1897367391497196908951787684995559078671680850116231874366534717719780324753189230,10304662507381364878620179015969137,46408252830416905764208795625849718115499338049923,84415795537810231953065727845861960068,1043088751399870669093083865476044013726773864241780929719230668674673375870392058237421824405,137757279540889691803220888449577798779914090850717,287759176754980183470483870,1897367385754242912467969045748839587261998299520192069335606187655837043967338911,1881894955851250196423620635040,25962752096817538851017276697520545,494463352555142944209480098,226096285172231957805476259,1897367385754242912467969045748839587083543334612654477494749969723570255856609723,1699015334432810012972919480972468754970944014585954972249273788540425852823010126127759043004,305892915628477941418535357,15543233624098757938937602422774493897387896380752497805997212280518059381391064508876,1897367385754242912467969119392433898715766807633072907122939770020296747324975575,10304702164988673973479291074095576,33832327020622881016240913838123481,14318407026049481629844376046253218470037203419,204720583573412936331536860914469611999,2228535090779595582482363754977,231612229706328480525875136644584216130043614003235177375217077790724538149351,15543233671143380092845997451831247319453696779621010756754607610460111230342284618220,33502710378242754947565,1043082288444104593854244252503135325690616810243542334164118633826669957074914239298520656369,22717497199323296941325680724158966,85080895838114635156693484116245719546,51426627722661535395667379829367715143814818423740298393004539,30830530401702795198710924717500925,2693815560565733371444860267006,25962682755250377431154673724074495]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 73351601756760773273054134129341169679122523554273844883214151279682271948877490436626286553667778132789311542081273265129378152840826707239254489478062578174039575431838939021647899145602934231351891614524262400693459996208839563548438594482719366526553506617802730510558377686562218870065300403140450939367005428281402245794750580171388086612562818973087165642792214250479712826084212155866935034305701114886411349978611434709524086979686208223933119322691250092959802751678261006507150535771099953463923448018111593594313684306168078949167430067485556247630973722262292991758829408123378969947350846119840706908652203152818955425788911368460018907574439311912536699314759748449912980013902112040173613194087270788553770054279677327641753064843332299076080678680689614329195795597187030205780293016198324149425427243480692712249189684869153756384097132677042481144120703242181168632067304618972767109629282596226083213219713466716771876148994862232597042891272046113473100751157377044338300775358694088388907774202757023025870085445002554372023724400181305272895531036647923582984382132107046734831268314556775162895506248632337656128475356783175525979930978451024643701180925277288838961939391139815866799017604624602714426628727661938103947908776406182823337231709399735204266198080816912132040925557876701328671104320459744063192424083503180952209922681936415135583749065083969281781416953601377540685579034733102913368063731401316015283841391902547681461020990156147841330493629784135724449234155956600353889023034423646871573824797063138626405212043133479652531172812765472718668795666854750785804840504980464809687597424760619705773936312625135927792832683441028476658066797966790791362934822553936875487316560113326281030915175519337597878536525777188508426061639733183122848338800623937014806202733928760389101845194516994144667916147476337957136767120340993764921729846678439195966217596758211427432830497420913288580877922639716977354541587009306952165973389413240189276829230166468468320060687321297233520389388577804159535849508154706536238436440187998279450843821911429145188448947346343651358569284679090568309281793167116695157439015491685767644297847057087209396480400543776962567038211178174205430005089475301629961547620667525925113121315086761335198455565436016501008696608769145815688707869867026235417625998024694781523394987031844458210655494321258787140383583101677066223068981829685564429710219781002810177074808935277016164161507522360270280226881765638579019814029957629772429502014200049214781814853187901304677125288000024131466691492783994438173682311878193812803641232539289849691640676800276530816046349303102491542657512778698675949175196395056984006845335240585662448789217489938888301036275059554670322002858056220921565343554373787374704807498012786252646122608219661915215626837667840809143368112764267566793495222586706705675433976892552187268186035487248887783383381772422966061012015109859473022722773509618)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15543233624098757938937602422774493898850289873656135855951979767443678228417163995679,28272802080303833952513930599424935790649664101413199161747454609798900337,10304662521887146422262257219283701,212686865038518680231740483573186865910,2080058390325826637983610346104371633105696,6277862065545325630609716764666170056977177986433210887081,2832502324618123503888059149228,3486193911581033170746695658414,56375537992777484184499,24989077562166415892116873770609588,421300191567440343579231131222476704780595269107159037727812266959,47373544903592504142800,10385851559664302340881388130839506,127330170241384696796202786073247171235477334036755793402877693051786443907193992808770559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 54800164401723369099387212747009296749874946167615022081905503924455067745987567235537683791742774616600003319742025442989465500806159230813541770103304821249674138477015057120488657559025457365459812841549490760369355840909734381657900818427855916780663926994445950704498917173485960527837225332176966565660225049266356553012938862445641340525500665044808208403134892941310070392459056686181781797585990569598153333203748628837809622703715811004779670875468489566736013032386318231670457746716703208659901890735067475239986174274269262873476995381725668796199870971469144939617492477285418939670254125431265259782620095309216179179238385860370403710666262206978984506999036535843996401354643452114941281643145470268958291725657952559267294096675790510373675560808220048977845132018891402667987530912320718300668539636983075750875590401825466209958668930579550147676998949636628917002325801196368014697993607468254503148385434904963049298037338242797211284587409506755355616354187727719901824523725754288287682698177250749507807558773992561585617024406451521583575099470417652872081461525803003840782083235560673036770771184389443778340847381893276153117888741972767386483685640364295114719755937811561478825020169602074954511413868191469925055082548948926669817430561076765463710740371519969948006674330682672391900633701416504264405447378171667396934126009505711207249028676585860504950473684265201246787579585533340850826068395705491026977837721890024401087061779569167815511230929814940868251820973226312662089774157337499225862020035676471870170494696223827436896397366130433600025385442905401442439840056951931254197379576865603286420253214187792382236066117602528698014560272107157652715235686746403739990775771160509838966609129500065629458759020992773308062831239964812539653235345549254204967110181712265787525686287772914416365727793754521067920849404423645834349534111280450958182168364533998872286436200187402357176386806333276242780868368701798654127247859873459693649751756551062400784201083638892619760977163762987202454008351328968905599464977449200044298548822904907896406714649660945917080514343460622668419301642314185910920158866411971176696250403984192478093423392641186737665250130854796838275218433347476404621750608022651124953618158576207366594634962280421538544184684773444273467482942495916890591104966614659885665905493620337129816220459100839460206284250917202296880738548690737727184406239996048883715882657806579105052055292706297301853608228026732737773350012908039154313375091790487355771980280720344054300264590403351742390569358199103060232886101976487156881519670949517542111179325263585015761805188066566674141778278312715167865319885915957851927971339469339438067529626952206982055939238024868136297352789839417272780025883749590145569880834091791442737685187514714955561858835326938)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2297888752660024377121647537198,47818749981734346390642594426411375368803463511461054935320005263196335231,309522350517454505678580864,304684285785520988619189377,30107896884559181425794,37192960029470448069763,304684728561435147316407428,33650104151658129173637,217631442927400348351376518,275661653156333624854228103,290170534095339424681733256,167502525477800362327216208232658152586,5298050820286668159995648766318795929381453432717817922850989667396752,5244130926952366880406314736144756668034179143872736777888782446898321,5405890606955270719174316826666874452076002010407980212775404108393618,5459810500289571998763650856840913713423276299253061357737611328892051,5513730393623873278352984887014952974770550588098142502699818549390484,5351970713620969439584982796492835190728727721562899067813196887895189,15543233624098757938937602422749899130349914820132130797567807153817895679542667324566,1043088751399870669093083865474393486776890639845789111892760309607863506673152137710023093399,3031252380863693282575932916713833000010332598459146534104343068256033034516343960,370025925398400058908194936122294067384063834312876649032362287396268800781466,2099763938070932333387689929883,207399332816505128536733335079647040215034984663181340865801203386180313551431626983091356,1361294976367178526699416910607175887793317,653316737502559746043088720275004295743252895698596077613915745446,15543100273229708497855277387884322719010879088319224807756263140598585919878586084521,2495990595001978371716375030955,19797741476888418943878138688875692,1306838495002627783660961901197088123169965,51428246052920294532801200262745915338817576981714274196827402,36602159508052907961612,1532004245303581378877026224886398446185078289622157336130096333071054226384115280764656725269,1897358343031383310178591408676085789320568955776640570666558215001492467854781720,23071475820455808454262819743062160484097749542767750153229121567295207179548590255395,3451251682232801505876902550720470217406408566363268638899326319242532,2466273990020272877568820817189,1897367386195968165218520123078078627740994824071831442807523655895129117409848616,1897367386195968165218520123078078627294876454320415213716852038983933045413915947,377257188695709823423392422399179023968840385329376306276738696913008035015981,45058051443018924369222727968231891533501733782703193921723732412301487406,43291204378240540039639430467488973017674249885827574963602126211008867631,43843344085983785142634210936471135053870338603601205888015128148912811312,42959920553594592977842562186099675795956596655163396408954325048266501425,45058051443018924369222727968231891533502058340875769308861142881792863538,43732916144435136122035254842674702646631445418219055090269938230823398707,42959920553594592977842562186099675795956921213335971796091735517757877557,43401632319789189060238386561285405424913792187554876535622137068081032502,43732916144435136122035254842674702646631688916089947328903094597407649079,43401632319789189060238386561285405424915333809161630830036480942236675384,1897367386195968165218520123078078627473304196638599130480631186947609691187981625,1897367386195968165218520123078078628142391895450571329133848926491632869011270971,231612229760250020168276382211679519955237327798690370943409494250500357795132,5500250420290396041164883785184557071960829205065734080026991011999038,1897367386195968165218520123078078627473369540159347871380345920845186654779911487,102809329047855017539712502737549331403078772260552188125704013489044824705780136719245605375426080065,2816295222481290122721414631793501598511584714888019158350650273610681781718232390,12549966924786989445765686369329752368539889179987488112532167725982854532717677477376487783017800,1897367386195968165218520123078078993785535415738885015337811344809436592493866313,23861218627869716442352362957808135073800615189222023215183895735606053002304247737674,153191100047842003155067202546069074371063698733903729271856976025048669477187043189370188,1897367386195968165218520123078078993785535416404878217083317594850168535721487694,1897367386195968165218520123078078627696311655270937955034194814157482691562220880,1043088751642711694933845583633695048083788811515833687283487141609861110514551576541180898642,18700085455058838275765039373299447555061308234113822524687230912410950081153025748308,369115557421211028432672587515755655442458832355614878663407805996888979582293,187012236975534836288699490342577935325326939651142254273822840157027823976628334403300695,15543233627717371209470116848255620118454497229518226257892778795241066218249482317144,1731607910054191434033126814345192346933746537947335254812787118586966700830108335898429926747,15543233627717371209470116848255620118819649609617572452939982982309992836141740371292,1897367386195968165218520123078078626759604119723701307836538382291200072241786206,127330169878260704947979197220910040049293914918012073996096201947746771332471602494877024,127330169878260704947979197220910064575210341381791930559080349662393396548724642164944226,10080231914503437162996442521571207735829227924812204639546686738148416416314785893741509153860963,159656302121169229503087171771977745295363515333564930186058957054462018981877090498817381,231612229760250020168276382211679564671085866179033358139810537116423047392615,231612229760250020168276382211679564671083206992835428495347462071405205433705,207399332816508747150003867594072545945007305988510836106085723662570900305390638109338987,1897367386195968165218520123078078993785513624374553853425312769737027517204573549,3451289534262237395218950975579254107650649950090313413655217130351983,3451289536270983510326823505625244295086651812042985501587003071704434,15543233678382153069930173254016728007826790551280795696176438326703745339498257362324,127330170330367304725093851129800950817977273464135982441519501443463613217902911562886587,2416734624242149630103517408701,212688812456887237235283544189514460606,210377886208024209373015487,127330169878260704947979197221513352902803656936111944026957003557125868554880972456111558,231612230029849486839782780164927855713365892749984054041960808222260680633802,92085665541178270365921982667565519034531421007307,30830530399284500837718460707810764,252573766324363188656331305122440588749,8544983081308652482573276736418477868115795025385916631204164603094382013823155162750091602603471,8544983081307438284871955743546824652575876804082719135686633279637700888757991556133296687033809,28272977259073300845443742266184596698220664010156407521385855810530094548,287758586387105632583101909,28272909951360311766394624103071297119631721500891590119792874464379579863,4543172313606450245744972343882246270519613388886681893380088580419032,15543233627717371209470116848255620123204288260733299019946140032577483146793477877209,2535607094258431808755455012315,15543233627717371209470116848255620114800074021267575254968502423667674123366686272988,1154322204715958874630574519759706560376288,13382069657230765027853973417681252508894637537,19428586289645695236190810568770255256991468850063234527670139181985815742114954128867,231610794466609354402514930872869014028284886450403739332047026232631904611831,15543233627717371209470116848255620116261575691268244015872740491084222630967978667513,57421866717767887227678722853177966162562069531858106114401763650415698442348243198076975750893597657241356250623]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 13854746216598154788525793852909940523755252413745293706840726542173758738803578090015499041346652415315191296047765969644548644149232593012885696617074977657640279627656815356953845392619421839671436596597660588352617934806542900849149104534060597553026435634333075271653713420897465561482763595098120976904518963585848974518314300161885442497520474771205485860434927152563749017041753699542073047959049849548436018893404860269844272309655386122587561042192206306013440889237232883557830695352168317291579039290630673219438330178137913490607957531759528992594849209860807115946579227892872472304921023097448727321317461157382585057344505201902160943098441173563687658026996562727682358639837690147710925161073188300940673756351199986612791804260187136445223854323676101540443674515952581893570742125827697630597671271686828065019080081007558795236667604200837677275654790224443856458127525906764516210868437306226386287481828353297782008454892481286034959157632568341657740743572145674097735040500873829878490777923204370773971505707199353788060864738189253451480262375568699412872446107339694077748460604330430372980289933745692563559548974950800179498269292933778560716986081014139373568621033061123347871633171703692335472487818030346253522909127884742454596294525856407091789435154304872069953325825804180430947310422510941248064674458133362352116281541677465705750866899935809506866421446231384801428653203111529140077526051524419062593427022838628864862947849967317949397745457866446500775008174292329413854628960189266480348892196485118745105771700879104904093367419251343631292412322970836819117141997826233224747036017528352474721046302836458098284564920287673658961068438229338591697965315221705049231948697616886485859716893569036175998313845997788287849802121270845139454115411675736414733269336581677223017506552151179327698615027587996300220257830683704163129258881188120836511267202746640212273925543701499610609624087849475228547568715244396523548593458355558873217269915317593910165287618060955376302477627949832196068373449348662832489748513270960041960485959369141560943705670718854009689216738223576740124909788226588768877878091737950890058701225457627319621935572981966980277174422708948806265523584089522266629395425125510486967966665219722911835875286413535085591913107769819062426286744042073796205984122446933609160309674482269607920274354232100743943860397858343667128227731065733626579853072974185415814115211549518861044218957221257173451532165629129805052884018958405606970407903846429438874129994782862841850232178627874646630055367657704410169160329267891991643301193928046105014613934831706211010541455796430225239224618569508966864674173000716407131231041753091105734596165959587673290716765674267706354767991625757923531223855136995537640746659894818790246779404845046217937779781053817808012554448054955699539728263240895491486073910265115572320892048412585619971041846950738108581104204673013678112726801429854086597948882873504924651635640941599612052229354563995372377810456521938066375190449095790482196292690932851641816153718530087449318198719313411263839663674313935781030544551574130854158112332244261857508753005669877761922212567051750718972723222188806603147987401809300742338282766515967822501546877391402442768393440008)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15543233657572669553970961654785580608815204501899406670254267199193420405815599083038,2535607095586705468466754137633,15543233657572669500049422012384335040622525389176402357731954681019191901045381836368,421294366417029904740062279784384159685398052658481117315313086035,127330169878260704947979197220910064575208879523511472485131166499361928876805806122512114,43732916144435136122035254842674702646632013513871768269894215346972176148,30586943388243852857990029369290517,81853548034146537164925943344196746477142664982295,15543233627717371209470116848255620118088006597787372996746555863111214271524432391960,159656302121169229503087171771977745295363515333641172045441188259100035547240648623828892,25962752060549764190501019967270813,25962603507745049944881226211930019,1257883702847407281449993220017,3451291174141408041998407382037399041272342132348034837530273611952076,1257898209957242648199701639125,170160738040838450701179124436231827415,209388625762147893718625396586659902949003807510189941626803961750965405509029415577497560,12549966924786989445765686369329752368539889179987488513945581299534071080360606385046994890665950,15543233678382153002530306586140128521159252833715103499966178705766573596161222815739,5493011821801093791302918207419811617396271514584605470719]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 280018351572412346441455328722741593537480719066398787643529272722581579163138705105106817082419420276133865658135351899665911546993945785646914965243424415335772048736826701773754209640834366911933313502917306685242567294093943586986027067869106058771756331441215671327611723934056310443038015472811910741936476601391359792093811860390801286446077700822213019756833145854712485593399197360527988550979767405178381384840780154956970762925795744648371818892031344625947780334300468118315427275375036407111923228711647859147143595277118401415045235121244834910401717299030272986202965525739320770706249870275641514839101592805317069632009328176348914261334941144557818061933398262306013276781956132947818623669881725620638422265682731120905994095944653103215426603535593144747592940302874937238366065383147161344635954682058523759406244441741510175662121172096360904363801267467466006773743266258747406758198120834262713130458468055657402271544171914959376432899042581745230848928507977244499297100416006111100777505973912445436602443935063201323554908817771824795648981147387042016222184487511987103725292395722606606891311969331266677621512490571320294692140215096035670848206139706641524481017963001257878777891563510478061014425814254992928612228218849626765769889422226718827421011215706775575732172899848379352861896260052306396275993126836302971565861131021239763226564280580340353408978694031354379627142806969748199879487228339824939547950036219247858419942534960421167209968389706565878308190490701181540151930755304627972232737228399119664923810593606713093786758556671826956549348412455966928641930058393502698010122429037612662011864580045700893794957962257767111486914120847649378242614871433092852475491362128539426528697260459455297038626724789896907767730285610040948219395793970179518821843941494021168356141959851155694690390991823372577608826347697121643435934158441381249264068463512315162453823037683947772407889280086313730928645210499361261907509192987898097599577601745036632460754411127188009355753039071374804756333291225974638603688034319333115178036080643660697679412137752856780133715100245414025852784467794018808111030043755332331175951083007045580884910874438369842964175417810144005849822614654728550816659265570268862280985143679228036493690615727849135094285361061469855963613109885417408145939987889828267242656816051095670015541043260217866813692630518656263646681313819369930678036906962890632946454052521578308441506858780070093949485997173732492447954467750359416032219319899201679538011137722568896778526582439772605815158085185561786730325424629422947203371849533475293561535888315282737969182732944049569459562184431429567949679890541708842440544091415701559819240660450707166732650913085938106513432964447842809287661583046411010870217893025975714214865088810357)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51427534963016345793464633762742206984374811436358905963130889,231612229760250020168276382212776939882373955274404915576130518874687716372511,231612230569133994052952692310542489588473103905571788299617612402592326791205,45058051443018924369222727968231891533503599992193084546124613353527488552,421299188310153294076758981572856728683537545999743933852207198253,10884026937243816481697589070641883358520160308,20122567071118990886444800901525557,36600664378956983611446,2347385801311392010981060587575,3050356800613450082207563690041,421299992196059113132973058023180477904370571461205038780822499391,309522350373323924439937088,295012731564574978445979713,163509891968405473115201929828001361987,19489294692525540710826070772946502111250429117874121898187426338512035546082268983364,9991561500733936640761636538510826897536593990,12550178777526938655760598834269376071148161348584712897577770428571696590974887522145563237593160,2535607094258269659375781163082,10385792165142769621223325504942155,33832178442429691468968392284319821,25962752021863400093065534578929742,309522350427393520863948886,1043088753585410230839486856911330697822679133586496684346927225730281894349368987149975466106,2535592586705766480248910164091,421299188530832651596071567843732727623635055498877398568068362369,2436557382677474330521583988866,33059411797997385592971,51428123599941637571123297919490191734094249512178370764255382,270824178864266266725855384,291380788044465580995555481,3783299521305050683868794794138,24339891873029890508270741239017628,51427657640486404352596015711213702647995690846797150991331485,51427657640486404352596015711213563998711290884206362289418398,51427657640486404352596015711781699248580766166047466764284063,51427657640486404352596015711213742262076947978965947763306657,421299790862847103700886935769346772198853083128426662900433596578,421298987393824974205749164788300601617546986323651312987317121187,421299188408250972739551121301009795396582454895524280618355437737,51427927410595833641218451828168501214859665908715892067184810,37783489987423336542379,309522350283216747520438444,276876482852898336198144173,301058836402119036642308270,280504588657459513487667375,28272977364385793479345163093094913679576566390453317255011843289948008624,1257893372483076767402978750641,1257893374253747957525649830066,3486192698523052831414101717171,51428221700628801528331963515378738503269703785932639173521588,231612229706328480525875136644584216151827001343116546534534500242626427400375,1897367385754242912467969045745845700979215064381839334531232681618491037904187576,85080896313541645765783302704748048569,212696601694455463810207545873008603322,77100497796108037216498384104569221307,187012236975534836288699490342577935325326939651142252945568400033087231253170742184685756,1043088751642711694933845583633695048083818747453469521288614637764490644513455687386956476606,127330169878260704947979197220910064575205955985024357804358841455707873579037086442238145,3451282953046913057421218762576497607502774124258164796422597427245250,11749085873265612869635787784405719689515023305213037286067599329547361595757236330417293349400771,1715311622243485901663067046479743579122330130527516437457834575548634562016155890654890471624,156867727846904408840717657774124085450,1306835835978718814803791717345712055005392,15543233627717371209470116848255623117091106125730949282937176263415733156506900410589,1897367386195968165218520123078078993785535415739614825545931158378647860020031712,9479485560650681202322842666711021203597119162263262325736887625630736238612791937396902407057636,301058836456188620181385445,19473371479665468778606130571260137,93547211562161028175344414271512174780365220524274,1328619227943772031500840377853984053309686,2268149173217211279009762816247,231610794722728847740446059812789553860924647470478672397059884718910423871742,3451203957578933270683020848867965909825405851708144958877721856749831,421292357744474581001905641898988736580887456973583856841763238157,25317301369202727923584456493417058830812184995483797432258019812623388002314187747602,421286934304043297961441034487855215799735608697068189529005797667,231612230205095722395456567883079721023291821409487666731562074254993286672825,127330170330316639943732156668956818390716510356966648069935988858173950689278739830714860,15543233682905281056997241576268504355938258648601808557890497277548617316907508216304,396603361313666497438998016115430170685879920503815094898118275583]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 102014354877499208662336136996735289125670967543855262853561543462352438646747499179487430426058054398959933232449921763572090849278488567605548447686312445740447728955353382899876629484169741944273680581220333441013314741843857378899126253013900259161392690053854332744833330051245910319006515931949142743024236999243299364396082832058353105925750315527020386472587791682925343361423711252421704665698553249620874952456736798553140677629673518729017733380381036142329898752780987709130327303346768105470061540750500471986935669554317289663228665215792462156185533886317630716126780641465001485685084899324125475990364704409123213787556035553814883990220268937008508110283212714161353426760015252666813757472921337702148279457564836878448353739334108167639139424973840480985116261491699945843189575173145794070446582651953870162467211068084164804716430717506511234221676604325440114650637070968117671700840575483897263957403898454308316255073591164155733291114868957945861931131963247885920425140250512833744790874791963532097910282029733897456635151068263131610978935738037504916241973387884074181918806300777083141015907483918334188542093365483502741961194782074570958921049048724446288537846887284560197008048354710848664796557444680832827121058949547970165178753694033854544978491830332278371764812634467875856657776641617293239272813441521124856355358218771627178475604711687982677807109539095353609365122902628034102558247729130629602075387627108526119059321710185811514381179132562291594265683922721166723569520477354584489654427905905876329377779654605523910513913291699941992984221284996766592625378685242372729847324146918762942257524636575782305388796955295248555096786519107911119243997274087579088702687890618817691295904886801984504187639279731214659804672281495057529999768144626866813286646943136078940065438025996812964297442345001464155190921435589627366508033176352508239746680896123087897798293230498708095788233892070614490202819073165561371405173845406380067347629864511666959523056016411764074990498724402439858103700953734159718037468668184948734343547352726493178519533473374396240882468014773035152473109749327920603765602334172515265404335254461974002486407795676305372497021691620860508133761250784227173309331220312288457919696090309963475356280219929184982224128987057965793038165226322803016052792894338777691370336925774859989096509358753335448856417538299727742836523947366026574206078720249475391631667117209862689692587584701430415634669700560160489369457492244082845093109676923532842838014100630424010041105466423278033417395679027362319776784612612158592249539608720074192209341770828100953322208033632485761405362122262955023605595970460534132256299683729961118236700058747555091777146262730830773300403962522244882757621198055594443959876962816347375482843410123986048758359335711329687105902238379245295942094568646883908143933817798278545159041429100842797505193620544056193237186106136784408925017802800969856374986573311428521570220679182434301556580019538685651826002424392537207796266678743262273939263907324263146065666620011835884691330199703659328156042198631513590928)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3090490889795254873484430724294075661727810165915750487278082069372583760217551378,28272977318316888447527138002544752433389636281360754988126154256387322395,109625290238385477457649492281969434623558860059203,3451289536069748333135772440739790421454812468303693765648367286661700,421297581396596029166271195502188565873283927881565665347316396655,213351479175094277214083173126054523511,676472912638870792104074093663939246259511584031445187960125017221614841081928927360674158511810721788536,10142274488417794773575698454852373,1897367386195968165218520123078078627741027493172897846577389949213153157578666774,2823705916192478359228523174834057624614194009857356193013148965055579901181997937,15543233627717371209470116848255620118088854102332820622316479338922528901351939912565,3451291170123964848641699287502066285494921067351201783650586865873847,187012236975534836288699490342577935325326574007927941294673357261558554683574196162704317,111562537391495752666973598715117912404593533140451389906318379498587873496231881420145290019276239807,12550390629268477442313570752620970646476886163402394004006846753499747534836598074413720150127559,309522350427382513131172808,1852155376112568410452137882571,2379064293521130247262368191146138900359539652202215360358446938504433049004717017,3783299521305122719464814523355,18600585601120942587113599606697196462533653476,15543233627717371209470116848255620116261843311102985519328494162892237009595571024869,212686865157380271538707378892490716134,1043088754071351678514458213444871358669165986374413207402302379145595832482851670335727514604,280503998127444381971788783,36602375933722696135665,3451291177757558115931211634021471192894535371969278529118867056145396,36454819997761696740343,28272977265655520040072800563618389431656057058882367267842399901393531896,421289545602897127768923443465327869713078774578479999055347758073,1531978384373856493481793080935112896941710881560470273934867412103847834647002656284634559483,2371653599809942010755259648141512432650178985728232821576485202085289223770780670,304684728399037254392525823]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 982512133004884255460008035006923397879967663257206443891759116480886173919816525434752330567458556646034477232652378778147449096919206694518532589990098672411071442287657014787063379612986005333137534367275491149495656873135386146099863436969539608924213206646393565989515810166611347139407413576693329855727543013895407545326714397529641421780717588997127614314937950134576183542493726015823589146536752403902404967776529498005963147584595921912828332551512925466948543726639099468262966384811723356363696194591510265057241092423995302842889742802380548233088652931772152046125420322174440478912528256316698504162237680420709632084753637801925648100028576247786716912784434847488305121502828005809599447597816416196399566673555031027309763954632396663023789460882050907510564294775488767439436822807335581267995225589712358945886106988127670053642260217540062454386541904289139796819772917753342268430607420629859350734935115165074999394363478727339340216218276819866016918034639975693265275643026468113787003873864751277247201058277412885706992752065827279878772657322352829560481702820812629211309915705060622504325361412522611406639971842019718235845755983280490766027747119348504199049291585003366815703492528692448059508031452586806161660230929692856720304995440989669142127807643644197422136023045996497136312523891798118903325946755614648998028315919656912441297578873487449438409632360801226161372575319473795493636201463126324556995001947909674021545960372511761045549152187471953571585771513837019364131975605779219663983436325446599591842525867922082133127999050525042827931212364490717491755430269935992814447230446729787749461393483577549334588713809547122282788541390112686556006920247578947343683471329628499453499597182953059170521288298769330026481451147698647180020147948847918712523331913021915495417119471297350796917624705871296790300696410361036893986845852258840912782874207037257568441893904165508065967830274396295194088316340241634518115101962475082303964571363051755317767008653297957939020990637089058048516141250962650765655435825359728839995681077048872281963390106113883802914226909782091396402644446650013464018118125299909431405489235876135204113385365050875412950510283878168707145415885956598709605027777492715056013884312323791522653772088570126277482789690391472009759080220507278286288757403818021325836057086261978176919943649347207360256341797061092656425794125872141190393080568900191595830321001893789679582977809389655011744526136517020336659896595718256176544400543695688351858837486385936628346285872423540032870451482377142650995000608211178195494499982763734121349450054076670760984510942953133196679856354012838775938638378833539078969337238958353943847349963480450616926018867466892906671298543612798984816499154268602132045631863380937893058061572340801743808082403990478324571938452377752201375064206774536100135492109244414321764607711143877)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [37192960009647294952448,309520579377813059704206338,1043088755285482657354371088066601764636847509842961718094682042881727284780798516730738422791,231612229760250020168276382212776939740815161082700890008342414195799647630345,231612229760250020168276382212776939740812501977196837840028468916659908555789,305892030851352330064147470,23041728526713354999686539709658132,28272977265655520040072800563216943350975687080434304888380894889563305030,3451291181574845128691890727750844369435131916208461333609512981935207,1307904426976618328089290111156041689459617914689337582418913571344297873860810762184215671965,421300193014155048466028764423065623814022171376194302223089317024,3451291181171761985631489837533485191459711455399867678169307481552076,22828256851042046245598452693958600816740167566073317036756086283279597729592508331216,28272977319957170431672599954197105567963054034452021667560992903646688467,1257893374844260006644684338388,2990990087325772395229620810966,18336922642807678251546283369837786,37190960189314615522523,28272977334772737882095153985078426658401816294266163169397739649158264029,28272977366041945227310782460985198001169948470820214860317801721757611232,442483380261466877296325862,2535592586705766442863904208103,1897367392270219458098113467466794189733024295243721049390806209811070162532480336,1897367392270044192112485760719943097776544436806124889723218521858251361434383719,28272977357815626540751360581779327623456425394432927943987210648684508636,9817646992406181995432670258968029,573443833946072789987699598937662440213220342886374996090469183617620312417880390943580291040423669839343,315254232121969164229776572714803563211827578591515701589173252409879386106022207970494506503293754899162202163295743]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7948461607811807494162927325848421046693278187120776426577524626199025659748748275637413795266211021586327658215018053200982413158820135240038042799221153286092344434560349106153558021078357484646865650667100685995328530123271581777997247889398463529699787843508617524723230376863349556835797089645158883283237105023948060091949854493970882210148740730915501795164505949303772676210195921275047980541157055310170627314803433814027245931793622975420821478773922407809829281724287939171430846973696418156646355745866174341334756027349646882802310099915898534919717091078473618246639737855545286462144353623227855769691830427449234233538186460403802058014358693965326862397695740352156618488693431389243849797544998078269548605871601650040440632195251217957541274105770732107422252055956038146681897878687519692615127119928183913064974666428900369684627604038449240447645250908644862235413691667812982204437190356716969213518004813759786197078928513514592085282756347014863059255840867439518416185310435573611144672137492922504982619734320850430214859587689681637869345861391443870517792720532914006722221922078564114364249525704019348378842863122650893982339084747517560613929071066805277594161966092607599539533132181274943013307247451966856469471933389417325364899267416436597518564223580093977142356013596359792834679682069630664232819144734163358272297860951784542835157663068460633483318815753770219417283980283500463611112434244580474096782116914765542434606361100937322290614653990652627708436712729655128962270374680012441431720049974082877589586412347883745567290527963806280266340363126421736069919578635489739472678332915557249360311264359844052915452532678281187533612692017281615672177251534877792720554203278448241772019954899650297851147564436625250643811205612608054961076142786782280293323128945923647634300128882902142396013243187080015077311484851667609900759128761136065049138034568650037057904428315463253357512979329807174624474878588643626672061438092958186849572005547572788490326199146532696054304028678190111812512002393061345445244329611263416493593832325921836128283288760039801021394590066690364041351956604999513550395708566647409523057200624065938727789907761059581329629520500790443680874095747347522343765959103538724170058462644236039017005922486502560625129542307317198211720744258912113009832526444649922636632808466174931433024044770793077413905532181395707781499496685533438773273726307709500891268548157968899758887663779879548027916401783509828084795663894941570015279547954499151285487912459783117696880625908387919470701476772705453171729665202153618917163364897450394470552789841214200551246950788535888971659705660331793394261378426792650460579185137932229013830603120869935897524581131597318754253434717732610593532213740041080303980703314794437716052970289547306205563883925746605742668010744500950373242184806670912272373295269663924346032987954964358132)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [231612230501689692133310904983169475450085446479636797163527651812516670912056,28272977336413019498438692243214745831965740654399589270062321474936420221,28272977366043351543220972115287658035380753416060768170230467947177883518,15543233627717371209470116848329266711768024528333977542353149848281948357530345191295,1897367392380728272900527400251421034075846606942821455131222264146938054646347768,7651872980372916903364704219649389112601451960911277707575368041608711771245709318272256033809075433128998911]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 22862448226078957432171906164530098728962929253952249617493292803767479324565131612229742395960556767569421130144667722297402377278623391357120859332236312339682615189832469837581778875327207117362809700961630685462079297345391812463375852436387330838400159828938911675614488370601928581152764061577728478904258076177893991183521486387456177917300228595141245837523523724760312302775492406149040223733032148850343911682961510577295069466141098482099177001472488238485082479355818483387163763398602444830480804212290662003535986747012480812601015280785022647922347782370383801657462683263175384811318599258628269495919973813188664581451132110842701230592831793586298895574813270680384241708456731698985428020937333933261008550693196841936908214088732682260863783770135553556857312284991171009919118343821676521073051582060926291795203759129401223941313502753449953452403978208800400564341138610184317370615435892592530781762105261095888117217658341793427751264233326255953225547461575254059449068300957676301231964687226999527625018000905321625992523610500221922346620288722675748813183160354096815505615852351636953325522716469221784514066274436983431558545991757691647473018388173443392392319416330546564047345224596407154449296125405623139262109800185894779437436453123811619375282565086487619538775507198616235365135325988912536200148537925461576803054718126819682725879121183977051232963273148992582407836355736304645888433486744963938491259604829761123312790876040961621272872851428676680642306960769917195912144348224605228962695404538974959347047731047096999855157369519155366207905466416346112528845416032785777237575492481078534798050886602349615613811109081721472127907091764955951508717851526092143016523050727351566423987087377696968035577540480285881486111036528025230225180319625928631913185368472310529928107624498163218996078007775510743810214518003302652095793863558774179752164124736824958424434020398371430332406632619607800910267671140470240972567425091125122722502126728845572073059636155524036484193293265940946936725502362158522715842812651246576878590574587872493941173785442116684042104035947766457986467103803063814373682838175775639534007719712644221514611278941708936406409316123934852426246856725292944586795674975155799319282092418773688448774902682076418612632536196639288931530399125125829377127103093751172194552622285431141431589106179055408057896878952545919276590110548145357561064332110334927411755601888190314955226802137464603691292358513351458627728398032404097015805771227184707098841680568995067220283720488524199812204210412648424805260966720368494406972415187903709162942204717825797193308355006837073816581990056621632043437549831402742700184117532849640669444061548976250909149168112245868191511152886037432556104823795095451650257673666388005042953133864)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [127330169878260704947979197221513352902803656936111958650087599485557394116910969124599816,309521760077504773130828025,23041778044314926414897535674628346,421300193014131101761656474308286766535609301436725745252666620156,272037974930653506043427069,1897367392380728279489174862008937347619077304769992312448383543880583005156063627,3451291178561125229747943601694143879199440442629922122335482616396172,231612230528677617400254926702501901448696660607743541586204440364582458800525,28272977366042547927178046285228188996124154170177769071409561537757493649,212686865177129276496447943445840837011,309522350283216752083876245,110354525014776092593427474556013909635699277805975,213351479175094277213506707967919962520,1393956765138023519500501265801823294077339,231612230420837832338590462667926668215897597685373441719476125292044502350236,231612230272549896539537305480678447864171455811267780805762311985264459692445,231612230582609031676962636756557631911763381155317421439893970156176532224414,3451289536068841092780961909105395530566964745522650798886122857183654,28272977359459926899934271055535419579300412127119871855687157049220577703,127330170330369114087509316978104070269277734785077591349079007039141033952993614593178028,15543233682899980461881366780878508889398147019697973550886847654608391048437493938677,2118511915265727720180267631457454218793817139878302352378513720779707437917953691849363484580089590263575474671809851592191395838463]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 54945381762011498905621270922827896039221206165952584649488590672806615971223414967643356879682522581482974699843995322475457910424170343131252233742483151333548354039027314429861961293679510309351074539386807062788830428231102442256226096420828618306402311191916601978102453395748265028778529876291394872076511279521717531341199295688267186198164042412661432560486281969276630612964705940523113447755022115955731241879049779944099562618970419696748292214277401268467514781559779426856257982448402008796029669176230926969767177474630853912877648910346978818228584417666141154245657218304897652392445812807777315394700418053020358519515590253235384931843047707711738546864313268578918684921448923364462697577661695074306380842799903715118566443959132069370479144189712457468848942945596341085970675147561082226312440624377661522790791618697497004518143196481080155561138530017078581385462527641199881233581433727388205516558946995293255538235764044893197540214766965273546022722075968377903225295378038639546700290035976528316250912705791490175203427257612327803955720195271893174223655354883016245706815872022035733391837027309508125190354599225800858708060655121310596846054363459784216429567530232667292002864942749216257152329830608884254212223067994250276545030597245444124318546013224839547969022288575966098058722436520315757587972217230558064866693465763792912727438431284206208198033158363121471591671906837252092341488001603717057091226477699477974361517221010387931245537152660964991927061417786629233802766537866313145506181936274967625284728782427728230834933434012590780073577364678904939311257318506335785256813772386585756344247328042566761813762964991180813031773863521141000031373323979115394040499428023671861306065960392671953332352654966539645391827233702782492605763358482057020509881521607238513180734447904592067596333153599364174115041467640621656940936381886041498466631687001734458960511814245685504747032527745033686422873981045019643854803400177816603515688770844907102484337994130849384201130451991261943012186939658993934068895603322244493059988743786355351170890426896893951924942367774826530575551949494547277032994397917044645336183731811968445451776116690202135911574519414799825997777483118407892804047195676929472711197352513092945131646030042483734654521340246352008188356648952089271492511816544652029904323418004956866670281245331599765164589937663891706836510237479933490201170589311278822467501685470033508078243912696079896147450770142029590168161478903701434991829528911679645516846248903102800852837274705712795450793353913761025732450812047355010285075443550588749288616347484114073300184141894319227048652583028989678740845542845494723483191260685251072911225345096244130768164600659377430093881323585989288509543434102854892529259757842914864129200088538770565816919284401803264511036923901727995394230067995364996565122654062740561231105)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277859094677916969487272415982040747960846639197638802003,196958216036507512699539405440037646247609036065380432021303700047680886902652207435758170,28272977366041141562129223735013653150255358414279378255622302685838883420,127330170241424504965269557480489113036461477261628075913411702250153165830897034679204595,84416120086082913803342902408424962889,1897367386195968165218520123087068690401370181681393435947855582340964785075436371,15879894682247908578615962564625280323972905839,2436553755900015493228981959536,127330170204372845992208778336604842930477107299628286679969146983604836337660256391707506,1897367392491115800865284209503604549768731037442911416365099564497120248036506485,3451291170123964848641699287485732732369444259035856629793328963795830,5709682305021128614982271691762444252172270464,85080896392775852466333774888106900439,28272977366043350194612923166338616279510554052374397620336477201219992539,20284846164660239679069400882592732,231612230582534975735565525008417664594493366893904312860799891605686061906930,5505032835883451298182284188857622365161009300903058717422269710104867254713076707197784857567519270263471091,231612229760250020168276382218257571016920322373140314790369240057777830509561,377257188695703241204197793339784839581689056400466757999496155511035656059900,2367094903008582612568322849789,421299188604401405695450329870586270445505851755508735176990276607]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5674109075688429558372176377799447612776676287244072203980117630010776274403376594525956163138154459971720217309160875697653790021817221531589820260047387569998810137396275449402079778545470409692961853378204761092614728170590694505240655114872488000118606610545611406494917725624128577701302955900132968052993311442766422579304884010683535580050487316708125955782710838383799336129622120008331970100528296454104087801873099328672754772977230938486196331543979463454952927310730022057082138371010094128989868655199656008364694418525736307128024355511140965409452926441709270074484893383482645834692304972119844584273567023159924580271340952440497457232040033110902559172262040934191209214148456794548498959933910497368021441490525537693875859690479924684472202308213452196036461712018773472223846332550374541618520822278141264339576625070368620954657596165041714431466629334165933440819617473409066896524342692354912155194284627271852345700865919398800453006381106411726754337276254978693688219128415968581023126344281782706546348984587875741770665647604277697264451265560470558192492429419718277148389726776675392023023278472012693938793025234227915319857749683265805021722872178678071752809073804974285303040239566075237583517646135159881816125807365418436993411074771256734899187469563445159545264415430335805467842426044857639927886517098436148921358193663861183749966980199055804742480032821400242044960652933441645798880355678601490461551502671604195186227459553711064591091727652806409354932089183591323926191389231422403051429441346775577524328287925010289415967641017128210261023213853434998545977078689257896536997490688616101549917101117112079302591388399154128515413647356488506608466328818520186012755478375748561839151136502540130213040492553647032121657574166892647822128298236144402197731115587033715912127592657887446406743486887558334817964500309109232633040049584487509088802820434474759288287249429275036405966063131794622690498731305712049158041516995612219875608979611029243864849919750777211870065312287972672891351206121090292116114239765320937243193646130485299268267668988786064907557112674921988094769920831405929951028459369303649927194372260841069180809927116034161626678484904597098017587419946167949009998665085117475164868910593421566305330346567204601799535683118541859280284235042872060662457521160476575692670461120088166240226807059355705614627190002354168019076420532682700286145337738737082904690732536567995048666190338406053978455790870161866529801565299152973523879321252681677801483570825266016678851580792423226457461671802577508409751095999623306546500188938193283763657032952210217936357499056982611501305760477865613065440313461698399801260575813165973714414040953395679069323748992448270306113183111982999934875596429247523573923107629118291512891044708708370179010467833874143367980075639182492552774846292)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451291182376965518825732544189954766549071118229073467953193018997841,231612230326476372092910557607415376076925650852428322515481477578221673167954,1897367392490414755031156698473133133172365486463056089907652383042910628736679021,28272977359457716967801563326885747952510122931524849872549235080221867119,231612230528677619810637473162333460539906066621768050373400742384671419972720,231612230528690783847096042810670700293366525425807912260325811023578208844913,10714353065792457343707464590590293520053189993061688285297613881255998368835777971405046030449791,231612230515215739594491218649683322059923480741166996280768302375181212204174,35892532294481055659509372183128001732646985625833495963605310712587402383,8544983079321059668681479671336502568348174220986537285100166929111765240415423551273556755004566,25560134980730944057449389231770007684204566346461391970380479891957610320242028756121,231612230528675973904443783463883118160241992696597051756927726581558008528026,1897367392491156221036819546303291712767763072777445590541171842458016803055385757,6277784243506141034675175166077982238245069258621675551902,28272977359458319863810297449842990682273861226897561901094070436634737824,28272977359457716967738705602921159878436767329499936851071144597180562593,231612230582615612891600263888636057603972411842719463905835542876089006079140,2535607094258197599580035005605,1897367392491142765748465154805436200723461171090868231230912057879370365183900838,28272977366043552263413803979204851073961131345280704181541100885407349928,1238070616261937829774353153193,304672625551532422025133226,28272977346294082562487084999007233471203932943783629948748811079468891310,138255939232536870584416698647663918256,270825064307845452188925106,304684727138066730312481972,28272977359458319495945516762711822913021792677270992693205507134326750390,168167464004140311066667397846691658955,6532457502445206918666643117267639325229370177352866466071161399076043076320655982362718317227323839165840591,2535592586705766480247299554515,28272977346294283037375868425472069452562988637409105768136868227537878228,15543233672049331518499057912324531794708785288067455252658472723746818286716153937123,28272977346295086874274751229154022959567152354486547868019344325655575781,421300192131413670222904491893878635240720919366644784129685503207,11240887867728256740350239982470165299008552169,127330170300717291660056215804013603409588887899199754410188248301195266152184005448875249,231612230528705593990198769787453587459276297714575298958137824727504912301298,1897367392491061861217859622895920327448679314498391604168199855816741622236757241,1393962078722730698813126376347743590202619,33507709397909322960942432741178620,297423793991242603572083965,1897367392491115787693212153460333830098730092629366517414847452069173158327794942,28272977359457717163972965179132536579084466992914037166244864119115005183,1043088751642711694933845583633695249000123116601735961197273218889648565178501473429630008598,1897367391055390781303976914207337743232092749883595817173093489691876758133849369,231612230515225620054830915769286802721378601173634058997292791831884188269850,28272977328192126042420986657019119757612750110226292048640103431076232475,28272977300211919237372159315805374815043761005469409089763682215961476381,12683677967271995535910287690904973078310830381233465509563557765019718036415191637775438915910948,2693845784153945568554172955942,3050424504739119251528302050600,421297379425862890347319521006174673337741298305649172711430077777,28272977344640542285044722453989510057707867500410577165303257603901406613,159656302121169229503087171771977745295363515333559472375502576380105627268894442151263642,3451291170123964848641699287540179905243564210705575856237608430386587,28272977357814220469962633965288228404629431975388549308424451291169603015,28272977344640542285044722453989510074324434501280489758593778713248054747,28272977344640542285044722453989510057707867500410576132285589476166516213,3451282952243713733542037777349247697090394095480930340401009354784255]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 37991091780993035808757577801002498734623708934224354407525772408073966786724615160974434662435994209178136592597797215872554147239606856851569647393267793705756234536250578796249712971404872394974692966052965567690956345547739678114619037712014663709001630782387582549164309226580263157680507417539876975574773710814686553434376569177568013015866603715214530855007220626275644928703233288422429298607222898314386294709185826362840416455219283664864996637486713899511901384098880761994864247675118337807035213177108686311028194338480911018722237968155008230681092832139325123581007214638653109251029496485297586592686847485185672117051966984470263890628568182906263385572235899978797206896054737195628857667057034334187139786708427873221062091440488653856123376394497431276791466559948697520585233821653791554070415628993333505682232001060607884455794761068328907589104446007279856954211195993660477162091895482548650876523022717717294421132138237510306307427338653612200256199901430203068039527357257977560334325126864332746254546203865342306683540768800546280486314094989559914737860741530408682832353941740812857459632353746669183153268507702702951233926203357992864330667751720427466168532535077357025655831715419398722373158494170799628750219413411569676459011834728657984826200603863525135900485311694305593455912902491678912749097628345511490792062259070327397238123976257426080543330566663848931492855376264528580652915275511388204958166792293490950568998034631822012863628411424034647671990847268938401864924762425452247894982339303514613684935414273011119745020468066899117487759648155826228785035894340244366588292783369623388554465304431060372794321225669985165819189456945991355141539582141376155470102657260048687067276273101677117946741609237503880910750933569259576885214513566917530793976218176403115256221747950637230287404779413127842839706716261499292311431790636695046752678632547551872868828297557517402230030357510377544736355634316181310701275345461911884946333316894554391270209530459553044270532781060365419989450322509631308718453957729623054285512688831668075125858575801315334838990489156896284765722951881284260194424300423603761685135814237740890163020668199994180472168249763254970458657959150214944989127405107103418629287639584773852536114601971409745050748994705918713880547292709982432508484844601559112341964981137661831634871194992372549433971758201691008339255416795677978092650862905362312799722322216206418510185074750134761936706601085942776085682042766115724009671272130956475408711129735858610018592052049930398765246753767119878610595459032222060929497541945670550694127929715889356014656011710257670073336240381987768999754033248187167646540740009146101514805260341624383405091924366744023495657022809433876884265172849073088130404840469337092345308498284239326933485529729593000821320821523211557372939171404897475882785984328904203999063258256618942689270546539164040931621630250842195671013433109532137519266522947024718729125903402133116260309444218)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [284125167235591924536393333,11151712112846476792593413095096084874974019296,15543233682906386064398760194879748638805947412089315466087442976123346073548273663771,231612230259015615729757847472414331071156740983801287395616621335996802187127,28272977333129443109784090593094545011058014016245957741571337924331356087,1307904426976618328089290111156041689459617919074913120763867989533517237769142226143708889049,421300192842491601184676922172151655818639206049879432986870333426,15543233679287220640694991066761005043933313852217436612999795481293847660119834148853,1897367391055390781302972062999201156404376219963296850161025178795924307454115830,127330170300710054654478883541799630223025844994161905830269138332085673143776956902195197,19960040339997728289533482445881343]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1155549755272486042623990456882275790050209811085295786007658659664342422993289535063813568652146414950245301474710516943583080746758108318393523901042545496148555790697954167620869948421793570285521908879682937682646848457228254908151393236697161088135019518409000322400449991786137678354286044052802836787004945004967062037366968746847209050696681652436309728708431405777920837492250455044113023660559811365824411899667863447259185510667808915409135948450641022266781829553671400837531587529935576982302642225737903780336240065859547277415757426207915505826913679729426484176239270885210101142604497058490116846326629978587723534828713604916796038203925226311396560148964084238186277537068771012641428651975825652432515018413547551597407101019907621393248732042955136218057939637274485108252469263896990783417666751025595129646758239497976164280999549334795494659681431089930440902291372754665177408537290861692745956655937466657453706042411468971665170000803000630331619396558316497619839249722517777964031067802305703223926856979899055131187463265250786961243513151593334083291232019304338869050329278850063101308704180004370641274885782375940214508865647993578417183677920615189417041420202184660116245077149617282856289218638801281140996412827860452418963057058248980481818316456991478742721568859468443485234656882243422192968090817319480253837345251241609455995477447197317063056340794831857380833473806392238074652496400447148986439403258580551029051756596541028826477577297117709116646907003130070157025269540364750307131605560324691824639636193962219865282213079004766606255091559991759167151270481261947706746270947688517320267852335536610706974502353563536113318401000226950916331871883458094367462505904025815384352673109792860256335723031141461913451963902330662663417999434428500530326623609128884474594150670271009384703166881452987918647521589065422035312616297815616123976046767429019902180681011614819110388900545789017154185605834022820906850319905577768591673481272782156456642806628026727039414900236046020820529191033467935961096137807650605562181244214640552854534110095257875906952153921156149675662939852461475754520428375846422184105237151401988356442470370396286572792457993806951276957224854625027581730347744131429410497684386626418786625574280066254106284181943977944309225353072394488183155045420809665443380901591198853588744415109549430294528285635705617181053364094608748049051376004476246946694544817918409356156223305756830255522052454349432730833098780323815455749035004619742628687007095637091083501196931510821297381137167554991385908718071985291829051794113375289377530470812622870195725213279076641383421055738256732451412033121506235774027332274491816100569842249594143936643711389232750701112863959898466789535129991065387434179648298386836272125728452081760362656192434290874185028)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2416734624242149627904492617730,15543233674762546001902863735605467087042186569359656729073645472047891293259323850758,1393956765137993804100312750860609145028616,46051902916956765554613332812399783199321336099777381137297204213013463071,1897367386195968165218520123078078993785535378516930983597002219066186727060062241,28272977265655520040072800562949165609263410844156241943286512226662924324,28272977359450083300935576833384336165840698522152719832969755284432928805,28272977333129442570333687221334820477034540182751122960709619682580021286,231612229760250020168276382211679564671085865529639713211310517499277486112809,696981374021653712682104292167166415257643,15543233662998215151179238667702851620401092854186696165700561403842333716678443974700,8544983069869003862269155463798888483031177389449583124288487756720237009080897767078845280469041,2297877872327701888645745262642,231612229760250020168276382216430827796506622142154748456669471929357329940534,1897367391055350315050680109451323399523298802541297853161118961627871704024793143,689911381092116898418108559406270437907363895368104022284227865729937104984934317700329999650778333888577,3090490889795254873484430724294074564352740436620846938583621605613552257234419787,421298786134247585830394385335003618805223862115075461103968239694,28272357180299956380695540581416574888923526070830504194207418858913841234,16876945707096785960011804034154611,2535592585820304750312342208628,1263271719511053698690475646754448039395446,15543233672049331518492476094496611885503752794754318497618822822282795633440226984103,3451291181574698083948851433762671380149188921600524541037529556500751,1897367391607530489047222017202118212214254786079684534946724414104878696037794064,3763492480381408793662777606418,3451291182378167070160482332489382308546011774026254546864727797973268,28272977366042547927142128420989144726006380411728933699918497339581317400,3451291170123964848641699287469396518272976972031758949501160821375257,3451291170123964848641699287469396518272392649824925732921158146998554,1897367392932908451838203098560402647984356385092077917855209344554692766354817307,2387028893689268060276178305309,10385851615280202795499763614630175,23319278725499609596192,92082364671494876976240320940938712678578795757859,231612230569148796965251067887354592003759412879518457638313311608666623754568,1043088754921276737698225577800061080909173823110579702186789039375211768583528943223252631889,15543233676573012103538656349544030323160552118110431353967898894059470336182572728668,231612230569055002401990205111085004571879170660381490810202127409971077235144,156867727846910453469977860506582958538,860318904472564825570167581280112098132430,15543233627717371209470116848255620123204154488941844998534055971337875470637736051152,15543233679285674487681219942316429734754608833079181439118098895820517462644943143378,15543233661192829206652103873670340592175981448610371913145329480402650692032108872174,20284826335856732030056890752549359,8544983077328852393593662606303758439677656248654883549302404055517112380739878079051374418379263]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 30674645722403616411055765129935547590107820112975084988932255469879384230054728328656499707648590017682926932722856339025673034855813820996454550933594511300007345203293970359072008136127840573023960370006890252681653309110935739860499754233948667359740128847631164994105384333100827461303357624356744171668419811728082230596498279388762557566421365681577927869880541908695358295522046179419758460615328825387081015751490281394910366932414381693108603472427944203125706927616547384809411394215891648760659983889678827078996781144882978220337924389876632785244821311245587080719695953747521599256888663193592144957215944008182833743787734474992869791436143849613571132598570416682026580602463284716509428510238016286195301386037184555207049793463676976399134906777301820128512498003663937919396000266650783113922477877884709476898464912416816110643659664648858220939946454516315932541433706208020318069224307528495561559483168599828841121126211837145242010980605174741513762357080289162553103376230254536476515164641767368222135851479980293986591535156649628275279093642903161143934765305209599749848415904107493261901960134425577303885523950061532598429706827411879884014048233082310616002875737746263392032460106122755590802440496367065233384343203767527939972478830996634830390666798188150545167159688933915263281670856747200415330034813701309021419731069615748868183413974064983524282274726001202510511553671878252274924745790391075171343321368297611954687806814977876920654962741406018094580391258938957413021563331819440640864041935081611508164610736390680930232038031299252472448743431163377892032970048661776156337878775338619597589460568672227361084419011022997179587133466259585123459338339125115970356280563487472623805835023468097520556186034172542013763730573929726169938907723058917706343369894102617551187347421232303599055785480771690313741335569996886713592357991903025747750961621081776314119151291186213938835143166990905243883496828903410997010897939651183716268941739317604817924551264422918179079714392207306066505702393026468776764266833852119556018774475729776292467591195335938023978762627566411219545367827567080389639149882245519766471022539595914527600565129800758901205433871593414323277664938407383518598246348275318452883699028406326606203518343082654008756237582044694165851988990053322918741265586159857818083114834730782024170835831831867334348612760273180950340157106786572990950805060754682842638979847114086145077678873337992804640330782813127414635007979075679851635760493566622133720804698867414664680843847882452197939041827075908696939562952256398816786802234175891480481395484272554442033147582419121083718322754598770287300869261622766782569194999416728283068090534220802696835191747327174597749908209555421941583350985305571814531501639345802768384056061833752019386713544158913215124640772947100636887736889214993644675932913392477625707962529899233053335663103454266858523434735775296245987895680689014980300419046604335665106)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [104453905574503351435112896720092385544989542883375501970761889234654807009640488051532694371416588829,28272977265655520040072800562949160163415987594802252229662203102070620817,3451291170123964848641699287480288212470448476214647027595297426424676,28272977293632512380491965238788934200740230176733381729148955012828676966,37192905966452840252263,421300192818097385055659355379842627551451644219306525173882995560,232139881090439204602037097,231612230353441253264545660254514793612197451925170902795547631169817625412458,28272977359458319863744446570525148919024024220825583873338407987106988907,28272977359458318956495113390952098378998318843776157912343788892575417196,28272977366041141709170972157408127032700911428487470064768574566544884589,28272977366041141562051400234282796630299596822057788437369618836919075695,28272977265655520040072800563886052827857925106185313809033642670667252592,28272977333129442791025018092989662472520777396462034660509112038857818994,3451291181574305666314801562582587452180620459039066521350952698430323,28272977319961388766653391408406212102704008837758416680783124222824072052,28272977265655520040072800563886052819217050707560799961660243099788428149,203116214722944002122072950,1897367390944423576641280490074395129673856564518265577987403188550091350586868599,1897367392932733169391904848798785872897783822566217588542408893427413619647103864,28272977336420451684976099305644758846136925180071342310688200590118273913,33058889516801528480634,36600664378953762390907,1897367392932706192990192124946930784333102991313730999928455533560497006707655548,231612230515202575558032649001346082306446405937994205138038955018004359725949,231612230582620549405076068077531688737650215231083037071107697477458317984638,231612230528703947883039681984290079161857955735876830614387415162477612024703,1897367391055350287077102634990820682888822699730953266347067182308917557238612864,1897367391055417706689825199444779856286208557767078543033441183818146335888950145,421300192818106364521719116447372070991063853062179291223427040130,1263255766827695813455123735332400299164548,15543233635859444209221662390052844121200641245313567795103148554435394951157105214341,28272977329838433455691275137024882115907523160140398848153881136723837830,28272977357811006593874115984737144480446778039711181893560288968618984327,103082735388472788173920572615163705339233539400354021425132498127206202172698006622080531767338386312,3451291182377872768158912117240503432560939380087919617546168866620297,1897367392932625332896245360882019289147434004174067026363073100519040866478637962,18499667229615485884592015654798219,28272977366041141292332185041886357559230520043603372120471533332605092748,231612230339961279930970340357181286068687636588352330584277344929265820287885,1897367392932746667465788554651949670110086350476418072927794904012974611602785166,15543233657573774210871776617164419330267465572018775136215334762152647417011742098319,231612230312971710967813747626542524810128594866782389832707860518502663111568,231612230515135109067688925521750126876944955960089757193056315947898716832657,231612230582589282407761127728758259281301420472814206027540250954388011402130,28272977366043551527759072950320118366234164746672526859663425837294601107,127330170300707336691499625104014143220386423386174611057310102442627959322416126545019796,28272977339711461437148629377131308676220570801277076067340472726192046998,15543233667525761280433950956665393697598960075645765552458044210707299116571448755095,28272977359458319495945516762711822913020737704751379804841018663042466712,28272977333126429561500701614568179298111400502871393830096276946013832089,1897367392932881462262610635887304878720504982683611316317606559780187884487623578,1897367392932571411357406502281223912962236331858857487775113848689427792817734555,15543233657573442873087744422932079895772814361228321184450025773006106864175729787804,15543233667525761226515699310345497489972774854429468267646051417433723480177841718173,3451291182377480449300450449692763695721988900936913220330889864463262,28272977366042547240521268389106348107393556388855844358591963501647807391,1897367392932908451833984837076541990071758747176815904992104867643677176367072160,1897367390613638557087825124110418316991355053429559865440779548649329817549718434,15543233657572890517700427840623966757968469799151226113467532932249982436515039331235,231612229760250020168276382216431006202484827197440547515660286703743236228004,1897367386195968165218520123143945586074786613731568600360609613764003995033977766,231612230582630423236256894196588300506252564552802530541289745921207811621800,4129911850349087022102288155561,28272896453289642892985018191418633858001598540708095528680614213897339818,15543233682906386037447042255841847711861684936122708562761679197194032642014082679724,8544983080315099035223863933338100374807951958924061306612756977007029348753205389191256415847341,1043088754921269312528184221163270037756555627995300367900899564285584505987670689102410204078,70000501393922390645757337182715213366185288085652229411221343133132648304594073636528237977906201520,1350403942564537833399225727999505953964978,1532004245303581378877026224886398446185078289622157336130098929269005931515489199480659428275,1897367392932665787631009749459116619865940872660781766144879596135142637997835192,1043088755042797299506670160206065196834763137417629113536269110454152765584317009671427638206,15543233682906385929603965381471068607335181311991450224936740101567429329020932506561,305894244352561382026789826,1897367392380593418864737761898616440284582999364500950341366746028210028249269189,3525793483219680904740319937479,85080896392741996492780444898810446793,38483182587277317920655063685155576963923325467285522231579677938373024927709257871898512642863166309274152256470,855686398471315326286340090798620170587075223830576434520333036993738195102065896616459889005759575278562,1897367391276152279900148406690852295240958755662546159694695887219711745276691427,1897367389840144157863580204098191632206070444322921246633759055825707480711611364,1043088755346383787128888193631158802959340530975365960819629727138124044916208948168212005862,213351479175073726508293563716667065321,1556422816089425630614040485141985825107897058717117175347728837905420639717088245980483994606,301050128710196735666799601,249919852403992775761147759165726049267,36750094003724708791284,499305107032317927720141816,15543233679285563560977366540135312192003731259456927480159260467446205970921162720249,231612230528700656873925039572205769223492841035124374804714801319367553238012,84416120086082913803270827221932491773,3451291182176098263293358759747210834558940131488097724320560484107262,1897367391386580228034230498001392144398436891107320191550793961156617758518985727]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 681559897272846510687049121154856655906351244362842904416063219084122332594252544619223712521817046209936944243908273284575972841102556899027416173500687331402659923352243180809017041692004469766776817056469078899012192918894836866693867006815514478351524920301392286778761358124686747796310940196021955188816409273472071931441667588496646103886846645215406598930219764466135661442732970546028145377760626383939977373401014357355370618524926910203291574914551763723896821142187912503270720154245602897827685546232803335317971019455216840944706669543025604014870483783573825826582787892252853878450814958609715299487487475868367231955568835852120592725238984821378927506770055367623906676794481488249550752907029399128626967283159347506878579982637684527823597300261080334986809382247980718223289960437764023081555287527244009185255665793090343608708723953727055198585340035813517180581675057089040170539932872968606006503914104881534445109910226091704741280947041969396481202976852748860220095532568173031013224581812299241999148507446469322051131111609462488109572622467555599097166177175487090555515329438970342895290844372417830604585553227218847395316591302206471095710515519596446950453069293123579481891107634907885450285808139360549821047896789191382809879042016900471928802790087216886053742533342830375880156621682727747055051877887126146290440663018937805023691712983457892873472568159703134044011804601988537979283781070503176864359518525548153650784501171275399643203876485157609521007065735253851377016644439700169136089527714496607809885139862306596575406475510897093581535886344263192731242188026160526399646300677677213043841020873212741431294994192782567470979946055638967596838872811182772480409639193317645045852341239587712399521368863158295125491125035647754956377809847782020660345507773283690467851613563348039101991554485746086159696450172587990949454360034228326142591453759474961477861817454718206628434269327170209295607297816266015847783814300485452809099384799222666386647461524887317191193820372394108748078058778843027599733991767728242520669513599351117696941305944134439411556773284697836861123614820413156464449258489485168412463860976159220232043934260564144659891940830253424635128023411592972086312169351207625047716405010351067063045446916884967170432866603218511421545554371692225555629111271021335829062660185326460944066130180056921653218100032216436976520037743954431052925291733297007948528287944994426911028599279028736912417889032245455587759982317489097278856651280344084170131139358789027681174382415417463673707919406820294286616300468666218797486485205836037990153243738888478494204816147229899214619786356709708660742191220752658809916616413853651732493241269945299398746382143314597202676190447250408618209447183273388166361878375026084014302235728208765503799418199844180727278323248141410447390136226884771471127302502241786676079337452667511598186250436353507510115588435475753533252182647963875148936515287970745978105666320541340006332884571709991563591014634382319405008551674975395141017411530783577212695801149990559190218507129250234140062846366446896058076123995888005040908892056811088482057072364772497677483736875251707940029)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [231612230582595867238941159624724017520077049107487045602431938744305050371081,51428221700623320897191972629435474685147017724608929426490378,231612230515135109067688925521750706734450352043456762014364278474093380781067,8544983069869489544315408680319290807779939913265166707392047220210227812936798199926517912224780,28272977366043552336916718527509435579441395082035775810357682350236550163,19489294692525540710826070772946502111250429117866148152855007573125806272968527889430,28272977265655520040072800563796817171316352842009481458060902516057359386,3451291182377480449300450449692763695721988900936913220330889864463388,1742357385470786584787603307797322553803808,822207278890245682281315712040679787611177,3723878399419406489255348454442,231612229760250020168276382218257570880802723225640140264543287047767945298988,1897367390392782685510465569880149758879876537295313054512310290033775116463031341,309522350517454505678586926,15543233682903624637874011840959520014531044379304996303237724181885332083240204158003,377257188695709823423392422399179023963394535959015630336464711904945440080948,1897367392380283379478065529540977770057255076576553318119226032332236115321734469,3451291181372629241163863621976228456807534245332726832374223870018887,28272977357804578743614370791229334316176123607059357596079642533715428819,3451291181372629241163863621976228456807464920690526851078829519062494,57424141872891392192098326318749645546971635782301159624835764352278917363975572165891633088295451025881374311906,102811498417867356606389962991387838256315585231937211732981695113375364393770560985426464710461408767]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 13052007700807668578463803172557068973141249297493196797376453500833311868044493734865640090158060510979963160212275489033883561756683945115144380022672060663357723126685220461208731742280589681661745513007203131170489204220063091266500062596059021606030301794567460408914867017191462898569108384741938018162043280157777916165042644722349971122678021717435501453920037333172911805701888497162934390512553929742280555678916846058432753136992072429789582986673832050729116362338473514522792562980627075796446099731031749816222976871353310022849365334023804296711314155233815778140874755673514095256900192318223726836681431980324710718924931302585728245815363392259609624663579807702015660967711684205000097295892801521073064669555323334806856712164656263444962194726625014963431597824831036692273220445028326349748031574756498490265628796191888137730434233308103456975858431710360165488182971505394826430868179307852108308311523536886595739724516965508358215527278235188444216686577068848500838282694726196310903734718815576739675356530536156859541340371342511621073261409712536354914036321945979377226055763441498687937853739518813172384410044876021440338422343629042448520733798179501830630212612275300958225005732472628717412599291888982751192213386399606152621876426903993544737772893068595268578295631277930509814860748762212950779576287043932065847208489418679150705627564276353947816072457330734007927875209250042679591540660506502815466881404864319534203586642785088927838379736492333347190683726173179041549800859887835809589498600208453098484306651894303413058876305816799815005461780408334149632030705052146450683972396225882720035345032964070753313622104347818187141080969925693660766905135495144604362653093633428721102667243232867543432075693440871332243077124423142739514000026376945823111971599740091517385236521289185399767376650022851788462806790736642843858616847144444018324155671208362490134287268046040000074412916982983775597269564056989142199055925844549819896485866615284751620076418717249549977284601125397381745107963162040943085635824879938333464374565855278886201120124439867939618056527379380696661404584705026061294672139074157657590007730707065497538740570883215771640272875696887242833259189963673595306586001834058927341748760975466099521160186570808207590854447156775120195932692483108913178202891201202397013306875786949659995425510817811082120670952806231594363200613116742304190289638871164069515184314318159861305810630304275169857722778746773998344559679886698158125476619860150426696353009992403220478007761598540288132064543668718304661291117245677939783660859427919498366949958554861499444241109043880530603815492762544032390995515426808179924007351843978270375653826550035716499989502784013898929128960500238248456893538000768240553008486058123601295696458951501909987181808834347848737938884494353558611486803424470830505)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [15543233678376851976048702897145294226990759677921370470435426842871560460058313541156,421300193038651030415510696042020075293860647665783821188750820955,5709682301696273456530777796160423772669625952,15543233678380496152041347957226278410437009883681369897664161620641999530033048110691,3451281305333183796124601270151657429436249992866171651205905198794340,10304583298561663656052465455253104,13884958822237558247262574935685722440166579482509670896930873511217559917194692904890545740891770,3451291181372629241163863621976228456807583790739592098721690853230260,1897367392932881460617106078566098836565535800126260811334870694146608021139015351,231612230515135109067688925521750706718097524056860662297026296006483198789568,159660302942357678371447897225656523621817590245160119562571635859837016773400593630589154054802263301542615835541823548884350683700104022015]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 7798647151663187580195226762731215907552795574875017799208152640314126891210944560288361791634497986143548603604674828433361086952433391371113554773829686978983960297819680486458932515540880826951202857995300052553243592697955716011294169555962226063556239333613009233622408244384026639824113793484525413595521609132377676347621075190812577128623862925243509051477429195930960285003436024089930653850200400302198915464630823738196880505748213803183464660398740085915969760310182468930001293676602323595988961466383583923159001083756495322785733790090871374324024952038420244198748560809963308892491232312007937293224465481973593623173926015744123876925936100735543222816704359024918842964502976751571810031228447011244514110468185439012160932476494677930413043567517627589837913907887983108760713567223091460272957341220874051542315540637170079020898713092446197632491153904779014035363657372006313469535670304407807411958342845867449383998901588248350699933640171726088778576618491115093316839271084567089212444768828934058601615849657333670703802922785622354188637586340158121073568618826453317421530556556915562131900509507340528121861544546758662935541740570290768833617286297386361258267099878149574347349963201929306357372094378969296368527036403292917666308001538250708575903656931915795485021753437083215928029040564038402544508107771045685515516731479314075689564936440696791448791456868549836584559802092215253182635978389303581005340063263575630990367435759664089733788742477299751900340494370887474801984851093495468004055189200879994636221664175076904849415930297062177845216801994624632823470301790014961052840408124774981866973890693865982732953185698630997317274624055957263612044946326904777831124727627826262933758621054832545295934740558974975038272567595458789837352830254994085707099621419686252327188551865474395239001312689994165556996419880046009022005690027926068751528698566251637485276648950944786808696346219484379496456822047601099261333248954762581798679699356269182602616144102996885871799868469258765211269324693807546992481676512111420523821563351159344918157099759755170061784278048731230838780626860183359799457860937626370531179713504161600617822242982122541576265373455014903621056967409201225362704804412030344449876727463152826133686329609677165790119063490123675999057327315131877327391963440354486260605797164895931648334518759474990531177817304376013305503315439432836920477301910512170290521604697359896943407983653642047486457374777230721648181818306867226999611481226606323451970382485285648317788825252615876436109102279207183102329418735811060345688807453178321953575655802459104911718948965859169333524878579540347607060047519841411784423657908538270865874662582928306708466601518600967383155865186315635200555569199462729894388172324)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421300193038651030415510696042020075293888452959634957659769063670,1897367392379986813482507677874183982267088184930169933620958854181119555135097088,127330170122817216030461534469917907524223910464052436417718899037297051783995649509837057,127330170293293024477549684058572923314147071640609975063005975632114566508821661533260193,421300193038651030415510696042020075293894497588733030805642594803,115117988238659740789284165379409570481693074655305846173132287643510989269556884763551467317360380415]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 187721662160369667828248373857265412763906286614365022887246940906420263056160395649453917217459117511080073951654407890821775224010980230453892733300001727567225538517533008761482400407356247535722560255984623850073535219645415285013988711248398414231388078771839999926731958484809942300045589437773459536707708045027772634768604768061282393115774038915582501441753755849567779740416680495198299721365011123190044779100362865970477814140163090448643854940745815022417280612525798292243480888731642418712241346283365920545922267646023607060786234894023115900434661170323122259626392198295325016510432247913942446327844430470748260689284802822012285930035721012561014032188264756756038333988105816428847689765039311306138031463757941725410726791683221383324326788124338283043365831095020151385780925200034396576093169365296052410638302913661621974353038251377184718011758971439118284138996564852867047501691858177522635938233059522099268791259097686095105954094609967193910612235516100162264735524683732203902086497296844718249188367306178722231892718110945188823764439222659878420431713923420337827124277531640972005717701131724381752270542606747366148554633750086959310818148479044947236446442293230397697934740674657917335734258061613955855047828208048850492492370184773332355017224470645871924076979089117887523572576861086865535923571496080892879423812753759094989863114030224419897374887134254160328183763013775820609015537976452130968650739821542536845690720196624701386381086330354820896664107663964839251210761187236413879684196077471471671920923487708934727115266688633700669948770772557708111602667590541840248992712964614218540787960203442985073558116334426385717567929562432504728148226316543670532616881044140065256275382208625257879717217741414611124315480241674426794350220887407699031306447314822376209810592907048508479701719400515452879991526602390557617783771544281353621154514296668552458242902533445481523056877673084963207599739510355271736160805851531246890972753648487619358072418439369233880250907033484324289286015442195166804405011048937186354766384743014072203663751432120240866267227594284018692334632410069438794053982297524403016492480871095566593675960492898369061661755029857069549890338435836689635907440146572267102272551070455533854138978883008365490874668270287283384842833553697691966993097306703123777251178140004889935458143558003113965384066908276191967332065150743455591892068270042162087427256576456370225026333128169243762699926148533110144860390394923449438838644084710647106968142616030681807575884894212670472969917142048336548203668671557841366415410244182922257340251353651390686572256521426683910257514684140946285982338530884803587064233233581967246048315349506292981122429873146454727404501666186864501002208)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3451291181372629241163863621976228456806989506983414907754727066225224,4327492740270716338074471432162692743194055501779063569607236223159156,3451291181372629241163863621976228456807464882004162753647747546401667,15543233678376851976048702897145258297432544590254481679455606891793174987365459446666,28272977357804578743614370791229263518162858041208135367156699075726723988,28272977357804578743614370791229263518162858041208135071990768500869090217,8544983081309380983409670746696272111586961355770349812022162394837126624606858467959724770347968,28272977357811207461129648358521587225706291829993797676890393530686426111]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 915622237126102491883306440815973476620668653044723864612767290351404458318540221604584823053670308179085118124651191887140919189537030695262679973464020651429194061486045698418054632022885185919804103927377237095249467990526007763023525777618168064302036561819749544919430573705928058811164068023736091586386886498031301195484727151740782825406479741247970457482305290956128961547837243327779279005661875610064023242607215608731801686636957463089329572484550138405823049821363534995276417529725416436046117997950522079606333751867826637404748731186554969954563876903312842404920107150281855209442323415858512503521268113039358642675497798450488133072782107714904029327146150295416855588703443788539021464991165570773121058059960536747256091396591372237435826377134863349179185945084850716991486639789729116450253583657787330392280245924350276405260028267137473809158602346399759463399753924465469155246824072415433581740861669108712840733366849779099876368436484252756914482638506804865341456096837747705871096051168566603544237603418165014208804935135791043003611104763306283277643489788365693412597109976502910840478411602300041029058444480979010710052452679977588494370155534894244890411529863986577852186985703355382227223006522559729553538629961980270906469684412337006392201122281647069454148817034905556722154252283768525859572094383883951492759185239334108378733496153023496313501541608567120534817497398200136996339238131638571695049430903066234315956460427861587201808614939796861060457158646353059942793777145329359544416022948136900433322689637977421839642806942656709325489681998411186698321512859957484131896527142536200534796777114098109948657160300921463004833302251450554847938484928817024429251485513943759806326272810595971752801670855613768911868166702435888291584651395359707352693993822055488033479274662619418359757331551692218998363266678400519736618526250831312796005862595447603050401144839994082553762498392601123748686786123534502696617820660624580547781635879865625348869120086150638858396679032658122774457662783392273259544564888314485160395470934671979287766739380759981002527181249265342142875822638725331654117273334072379206865934082025293017688387692249759590692047414922474487794859118358382790008636948685087267993832145508417571973662159841908919012010592967890885518027322927950754893372144551648715141652278773892601438191478093426248982448143384898741445271740834760220832392595455306448353300669263728725730674268931243640929073722470649507583217979999856812616255691825899850977614287442057185124493742136827998612460918689173604078116140000403619795579828410851267835317976367549741501837626458408150861630677693342010012705504753795800491356786514862361184740667914316314074345315918189730667959891377421078233879230389441193985292)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [51428246220538455861268395512941903722390376009341381322394646,1897367392490900075209783801917855285369316692486672241468329165676116121568070689,6277847099768559362156523604956708319112803840135806241826,231612230528703947883579132387661794274007230387436894444085627571617703840804,12750427562144523975985132119222771584504125780474164173159013672352883248849552366664559417412698,46773717415497865997893809079955547256299849763936,51428246235504232627536841395347636409405114130618130562469316,3451291170123964848641699287469379901705807785795447501294495909989873,4314012766935767890199535121355693322320725554845968580314138003033594,4697654128798235824413240926593082499278485958667291344881722519729966426127157489892803049614307463521029631]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 10204328735035046555357632876440294722382557160550560333319535616748659410791464909101544392199738944485423151974424614933292658140259686780993183926157331135951371527241224304091942523711059639866373754286828899294034210159234082106241486952962279197918937212387512007423618873112297507614382880988417880660187204957426543048960500225866460209394339808324283054279810050993106307481649119467921678498349356209114779106733434358390652667353200978037315241432950396664799302027072193443309678774334046751757302980321496884698215107601935794898464529452083491436327882081694447115061282361119940559103488185480319441849344870735576549568234349909317109488595271879408434590845917325408224263765971406441542570966476462417594452656260830354916108611327549368979698716119341710982572455646172877362847547613806888049004621378210886265550479488264874285249001528567313338689586309973752422607913536659149170320443444783570423933259947660789137778192158308802724790454956177316339380009773782714001137320159790099070166805347038104030707848868405403446108480050698416174159150544000647261156314895691305095121435954246492580794129199328571791107819190764800779388395953032369692952754309247465039977025618039204309232600868187149839169998157211775708712415563278350543104685760379945349541231124950169604067123100134571828525843799986037339903507682206483782724442571164457211964214997426821882731859382615395971258255949981520319569184341893976389502936937468323142184247857939927226639772300132790357195338115287656408968689268070237796655651666596374331833478380600673359225571342765800662368995446671675058714991694318348557252338188810151364901305967418853370627130793910258915228098928509193248855011682036850888014235597674192882442762655530979663944977214878238886323705015484897597531975859559530647661550101941663246535459479640325800955592580608718866025947634830116403591352981971892079263004482312778757995809323710935760069724251516880882195357968514749478062947387112738859762943682529645281944248228137308242602370018749089787784465694409702541968143867368287450372076932490575415381787952429815703156962794538136524358636751020861119609758885250702629042196665477515444893953267487367538783661518297254103646821192622975840862287627019323321249932684928454766309731431435449065718177901496725848273176863287322604685739071098876870341942340234263977652402822087160625201397476876533054470909648229086502843532738512366534603138911241766049008616281041047548759217300111508187787595322065583853170652817803666294651679761871658769701408193510079517750592197755436436634175738340817331957946981835672588880888093798517006211374530319161471362901829595762285143642261118899563838871774280919306398068344865998742451927630234339697604826661570726106991058529518278293138519838758323154887819927826177)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6277862067006871891211084016448475991441753476019556110249]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 426 s31 19968 (Replay.Compact.unpack 426 19968 202445247684713386866056635171329977758976027633500204712624812036683589343848432070449195759865068946636841874139413073184358010402960420897862176534331412941281043584412444121345223783801360713629440170364321497580781693872205217623865133450621652520730342254613273859741058666432502532512888123646659204440617853005634763299999453049848708185974250645399595544607252048267381916361435837128001977964808385827416739414810251904850197163126125374966286152800507276418042875046166659389137675429139877894211682043112455521923434330470927261076828085355862167055048560363468737927853068187103133493523839530570599075593145676689399458913921806016574232302210395015808727865701118941561052205031519528530257121192557747945626639980169579044573548692704772049257960704573623198223502824446365451284909709863205070553560048243595458035660233201613740194803764806748061297472982523751563763320197695242730173035032996221903568250391939114116236168256646218630657883509163603419702923047988128969090089501190469119461822559524314953375260666395816785170779164558362331951245046529697136625331163060653722389863921298931875575881886156003381121222617692443680475070551243510378048037946936996240293422942768957413312792836330905640879444069306559848855617857811352932719287031245297099964124105656839121597991895418512824191577594725038943852088763940487095354827400654763482485557144810328471155986364593426715181973050135472413465033966538553225114461848542532783572680029146030143177793502084787410521339646826805908896499020815148872540547656372546410977328597238557429446970254188798503867766967569132424750726022213816510026289162268400756206873203118945905002129472598207636922454662463353342994516375137068258315881978595666494613770347576875033700759928449356321728239610761687604117861148716644495677490725501640418705177354006094996041441594722138795205830942615434274756989597550560131729042025407081705844974391861500214087072169845762134493348446875789460271898875710758730564479723058970214637470937274705470957439780031068236976842716337432324306689598963942676476577228277013444164269348026455860699270836097453283325033914653284213141193949879685730547021192045853535360048230324666141487090251346712728787375285614135654550919848297721465548652476356702012412231666953867697339000085030384717151471673128)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 144740111546645244286343103743898203754261423252776642508399857453449076539392 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20393
  rw [show get s32 20393 = 144740111546645244286343103743898203754261423252776642508399857453449076539392 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have bit12 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 127 = false := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (144740111546645244286343103743898203754261423252776642508399857453449076539392 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=53 ∨ i=65 ∨ i=127 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=254 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (144740111546645244286343103743898203754261423252776642508399857453449076539392 : Nat) < 2^k := lt_of_lt_of_le (show (144740111546645244286343103743898203754261423252776642508399857453449076539392 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (144740111546645244286343103743898203754261423252776642508399857453449076539392 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=65 ∨ i.val=127 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=254 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
