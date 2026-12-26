import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 77524764762243) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926016521)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 110511187435657))) (.fork (.fork (leaf 7379454313395251101828) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 7527046280383705464964)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 114908697059465)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 1204243))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (leaf 86321931657363))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (leaf 118208171532435)))) (.fork (.fork (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 119309428007063)) (.fork (leaf 119309428072601) (leaf 119309428007049))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))))) (.fork (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 88521223397517)) (.fork (leaf 103914654638235) (leaf 121506840682651))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 121506840682637)) (.fork (leaf 121508719763613) (leaf 121506572181645)))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 52231030448159))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882882575)) (.fork (leaf 52231030431767) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (leaf 88521357582479)))) (.fork (.fork (.fork (leaf 105014166282391) (leaf 122608365609119)) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (.fork (leaf 105014031999119) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 87046201075363972919820304)) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 8265006124671624741008))) (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 55528357404707) (.fork (leaf 24741763391493) (leaf 55528357437477)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628540153895))))) (.fork (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 127005338427555) (leaf 6715398561535624495238))) (.fork (.fork (leaf 8486322021408760414342) (leaf 1384489)) (.fork (leaf 26940786663461) (leaf 57727649128487)))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 25841543503907)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 33538393350187))) (.fork (.fork (leaf 59926672416811) (leaf 59926403964965)) (.fork (leaf 59927477723179) (leaf 33538393350181)))) (.fork (.fork (.fork (leaf 59927477755949) (leaf 59927477723149)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 95119232770189) (leaf 130303739125925))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 130304007577765)) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122137102) (leaf 105015240155303))))) (.fork (.fork (.fork (.fork (leaf 97318524477583) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777))) (.fork (.fork (leaf 26941189333009) (leaf 26941055115281)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030849681)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 63225878437923)))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 103916265447603))))) (.fork (.fork (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 103915996995749) (leaf 99517816152213))) (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 9150449853405433495704))) (.fork (.fork (leaf 1531963) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178115550791936065562))))) (.fork (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 1548349) (leaf 33539064438813)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 103916399599773) (.fork (leaf 139100906021021) (leaf 103915996946589)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 1564735))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 69823216705567)))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 9371810785588483047582) (leaf 1613893))) (.fork (.fork (leaf 55530505183301) (leaf 55531042054213)) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 125907840311429))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 40136939708425))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 7181279307))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 63228026216531))) (.fork (.fork (leaf 63227757748243) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 48933972369477) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437))) (.fork (.fork (leaf 121510330785989) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 136904298930389)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843141784))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 138003542139083)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 123710025195679) (leaf 123710025162911))))) (.fork (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 141302345490593)) (.fork (leaf 141302345474209) (.fork (leaf 141302345441441) (leaf 8302034753247350751392)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606435217571) (leaf 1876069)) (.fork (leaf 59930162520133) (leaf 59930430971941))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 130307766132933))) (.fork (.fork (leaf 128108474179749) (leaf 134706081079461)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808365639)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 57731273498665) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076801099))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))))) (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 69826438324271)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762097385646)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153))))) (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 141303419314353) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956299993) (leaf 141303956299961))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 9187586568371679461560))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))) (.fork (.fork (.fork (.fork (leaf 70926889607277) (leaf 70926889492573)) (.fork (leaf 70926889361469) (leaf 68726792364093))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768189) (leaf 141304224653533))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 141304358985967) (leaf 141304358887615)) (.fork (leaf 141304358756543) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023808609))) (.fork (.fork (leaf 70926889590881) (leaf 141304359002353)) (.fork (leaf 141304358969585) (leaf 141304358904033))))) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3326217) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3277079) (leaf 3326231))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3522845) (leaf 3440927)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3326241) (leaf 3359011))) (.fork (.fork (leaf 3424547) (leaf 3375401)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506473) (leaf 3522857)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3457325) (leaf 3457327)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3195205) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3227987) (leaf 3277139))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490135) (leaf 3178845))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3228003) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3424615))))) (.fork (.fork (.fork (.fork (leaf 3457383) (leaf 3359083)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3342703)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (leaf 3539327))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (leaf 10201653272))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 14228185172) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 17046757502) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 15033524320) (.fork (leaf 16107266160) (leaf 16644137080)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 105562780467216)) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 136349643374616) (leaf 105563719991326)))) (.fork (.fork (.fork (leaf 105564659515436) (leaf 105564793733166)) (.fork (leaf 105565330604086) (leaf 123157516910646))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 139650191573046) (leaf 105565599039546))))) (.fork (.fork (.fork (.fork (leaf 131953878499386) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616)))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 123159530176596) (leaf 131956428636256)) (.fork (leaf 136354743648356) (.fork (leaf 136355548954736) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 29, 53] (by decide)),(m.upC 21 0 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [42, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 0 [60, 63, 53] (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [63, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 15 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨⟨(m.bitC 16 2 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 48 2 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 50 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,151735020720139,151736094461964,151738241945613,310099059052558,362875617185807,433244361363472,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,59379802542107,332092513292316,340888606314525,464033908625438,340889143185439,464034445496352,464035519238177,94568470122530,367281180872739,376077273894948,499222576205861,376077810765862,27651248167,57720213545,62015180842,53959954475,62015639596,57718050861,62013018158,160547220000816,230921334984753,195732665831474,459649822396467,477242008440884,442056560644150,459649820430391,512430675628088,512426378563641,28725121082,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,239715280654404,178141553659973,239714206650438,169343313154119,239718501879880,459650896138313,486040249208906,459650894303307,486039175204940,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,25503961171,29798928469,21206896727,408630210234900743977504856,32174977212080062009433,208931102888026,208930563919963,477245765029981,490439906529374,472846644777055,543218612277344,543216462696545,208932176760930,204533591281763,208931637792868,490441517404261,552014168559718,486042931925095,490440980271208,490440978436201,481642737930346,552013629591659,427975384820241810414702700,244119770468461,230925091967086,244119233466479,244119231500400,525629111111793,512434432610418,525628574109811,543222907768948,244120844341366,239722258862199,244120307208312,244120305373305,525630184984698,521231601340539,552018464051324,521231599505533,552019000922238,525629646016639,516831405510784,552017925083265,31947657346,33021399171,31410196612,31409672325,31408623750,33021464711,31946543241,31945494666,33020809355,33020285068,33019236493,26577834126,26576785551,22281818256,3664450022650534889795930886289,66311590034,67385331859,65774129300,65773605013,65772556438,67385397399,66311000216,66310475929,66309427354,67384742043,67384217756,67383169181,60941766814,60940718239,56645750944,302267762492004626020765857,274910391472290,266113224183971,266113223659684,274909317206181,274909316681894,257312835670183,556419732115624,547622564827305,547622564303018,547622563254443,556418657849516,556418657325229,556418656276654,538822176313519,538822175264944,538817880297649,279308438048946,266113761120435,266113760596148,266113759547573,279307900129462,279307899080887,261711418069176,261707123101881,560817778692282,547623101763771,547623101239484,560817241297085,560817240772798,279309511921855,274910926442688,279308974526657,279308974002370,279308972953795,270508584964292,270504289996997,556420268658886,556420268134599,556420267086024,560818315169993,560818314645706,560818313597131,552017925607628,552013630640333,218839483159155665702949072,3723878398533908715133967536338,295012731564574974149791956,24015403061363887770891570612670677,2416686261896018120986900336854,2505885644570463920013420826839,2525699939344351588941450088665,394127675786517427570020572,295005647204103767823323359,311907879299243541086212321,23909610725211147210978,2416152804,4026765542,6174249191,10469216488,36780085482,38390698220,40538181870,44833149168,3490025714,4026896628,7248122102,11543089400,37853958394,38390829308,41612054782,45907022080,129757137703169,120959970414850,120959969890563,129756063437060,129756062912773,411265941475590,398071264547079,398071264022792,411265404080393,411265403556106,391704363136410020340699403,31289353326164871090444,33650536567599693697293,394124871286943072905269518,33945864629959086248207,191337842970896,200133935993105,186939257491730,200134472864019,191337304002836,472847183614229,481643276636438,468448598135063,481643813507352,472846644646169,481642737668378,226526510551323,235322603573532,222127925072157,508035851194654,516831944216863,503637265715488,516831405248802,2525699939344351588937154498851,2357267556681259372349974155556,2476167837747515523381427867942,2525699946428766109927489311015,110874169640,26714110299565811962154,2476177510334501902959153615147,2476177510334501902959958921516,379619974628471217820340526,305892768649057683332469040,257527913381994995692802354,2079954478262363281442927644979,2079965361398734984301899256116,276870726549865660946780470,310730390442951855835975992,111947911481,110876397883,114094936380,4209126706414113260082641113405,461828554846755158853521727,473913975381508598435877184,2476177510334555939557612818753,494455678061052546466844995,2367220645020199975997378335044,295013469560449714730701126,2060145022143449308805405741383,116241895753,305893211515041635553841483,301056917940763964056211789,291385511383846930658562383,36750364204313750999377,295010370147117758516138323,278084965896596592349352277,2228553225847193157073919119703,33650536567599694778712,3268312835528038054057002471770,291386101679666085457367388,126291426936989628764777006963582243167,2198811229291259196762999066977,102823137635,305892768721132869556441445,84567363943,116242747753,102286266730,113023684971,102284235116,110874038637,101210362222,308311653576219430940381553,232141651959884456358908274,113021522291,83086161844304760700203810415336296822,478750269027835068952154487,484784271504135513069195641,3723878398533872666537954611578,102285480316,3819501137640591742,3070237586602510439716137668991,232141651671581512439763329,101211738499,232141652103999644434305413,267200943162201960253231495,232141652103999644434764168,2198811231504886504404969623945,162185370026511246986551563982979010954,113022505355,27747218134252147839373,3783299521305122794240196153743,2466236504464184582819367489939,470287788290532664729211285,105505984918,2466275193336913076345651794327,67797605706495997883648211980384342427,34156548384038512265191687525077406,3070244840157428127491185906079,2416744297419774144189433156003,229719520423821929511358884,85080896402656397139494066357909393832,302266581756288517379789225,105505788330,3723877189608053071708579172780,70456386216624327301416111297609929133,102823268782,461828407236833154376339888,10304702164991478401066422056653235,111948763572,301056475002715806500065718,10304702166201142054406405964435900,83493163454,111950074303,3793203041324257920268678074817,3783299521305122734857978089922,25151445801896717317554086385226179,3525797111177821447951515521476,114095002053,102820975047,3080149578991026791500423827912,116242289097,284125610047548079492993483,295012731672674566863458764,3723878399419406515654096589261,1881880445346907620353327534542,297430878405763610013012431,10304078169458791172989369094705616,114094805457,101209903570,302266581756288516842918355,282921849910791015609209301,555392668548685884668290331002590109766103,16815420743458435572145318164672261282710884831,2476152119350389026202514788832,75729922594317519256485578309858745209281148339661022053994988,24501695552863879513411458949485038,23203690671332491853376231406244336,25151356598886822673028004585443825,3070237586602492414317411734003,24501695551654658545891650421953012,301058836456188620449812982,70456386216624323759461067773664432634,115170382331,461828554846790351815905789,30992789678531565930422283925426686,3783298311641415349487571767807]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9836841210871577536625169235693692082294797570980335415336116173801186376540495851590226387093008400894786681670097456692343626544305869331849656017177980938661488847980626988339278583332151620348346136208287385655607644383319351700042133924547773605127557340419970576222058252483073698250854681796776328321905340233000167283642978248841027155988469618216363910296726758639259445643375073562972137632888032194179187443505231141395516940842916742220900894643065421307287375567281901198903512263513965599007268538641174244943623845932415515017016468254415557081798765952945568914410922702926242367642202924452598090759485403134782821737099824704093765057566807994617887355909501465518033682104051537257283529291389016931737966060480158524508807219479519870734640803635547760396841967964641006342261289646089568339131762803828345436179693420662447749834495499186055945345297143770420940511509834594181069186832709761810023052644435987526214469385936330654814158249138378748550596850551319704033145137959797507096564882556263102428921785026940654766136880568144537373357992598939208073149200280501004147541024243296483740322394868603767721679097966163760666508327032059781047059239113760915867160215444323249253996716058322631982877679391819823076750664640408328492801181121553057736039058437632822440014812241920848726146102166585602898525417639345447348544981440889054444084443032558018359152145889735251106843024733557110899684886692544687167951072686429950382012728369929217513175669439857758707134135782136323915990376624393845326956760543653874301013211424544060700014829536248023742085980242398492157469214279717498019705273098031565934725219945097702529360091949091178030640592208893453449339323834407780340437942675109730298905661516933815130499809738629267023447154330459542925622270544173307712347654923002830539593915435883644134211139015441222419293188707299276535899765874655363494315365128601956098368352481943918146616055448830735555016910898144170483850358932932763274379685570316533184662792047905511036214161618559238103327057751298849300592863575928579448921355798612500605708393492494543736818798376075490723281312420199121345612601585654204583417586952888662482990994834920900504571566938177897669714004008648634993166236053557358087863306934666107962590863634881465877832339787653800219748116974222727775693467933599020185696889152542219916100911623215684657720814312437292100868848547651308120418026506782784236718403129176077466034744926748692815439885406478563460627493418606996112822973614214533923664359413479453056479033966153790199743942613587771023235073745061019546818123169093962815798748897283076144819074444134184067095133718751552097410849300960220493627640868115078321420473775414636350409579400705702352199070319316828190265380084281556314104328171376057081502245679051020211378777867269470731935527553090741569150163113004029025845211958975326391041195681204348779854172380909297835219885032401035621042538333062567818968345023358448646518140435152198596717795278182506646905305761243392312312783022411511743224007953446076957540091435349778933333175039978396084159905393399336713140513743642527466295338740147217204287531158611254779326170082068607096762569487689848448509445235146726771545582338554586718480924534555612600679701345968751948417335236084648028716020529021006276054861051613774313269200523541400493868717032673024976593140689589802992433496072142715602466492441171940241134277752573225875198856796649861643207062486052760657636804192823034334941460106872669237945866901364865295737840073686717722327819138954887415228016200304370209136548070395676684883123048884490902759385127759778195484273071548752324940746375256790126971819861092364291688662830492393291023401701123089818341050433973499603094959406528499477482521740000863349285773452374879322110821874452169485797687577386062861763961315735203490483739119310580602385931817227664066463082436069864483242777462290170198908528483601712337855875240070386484852999834210943315280320756056185005469527611130293765203870143064304837495194669609348601915611215798165717471842067647328405631272108041555645330685445013505148992257578722244493529176308926174966864513464642214185720402302456638033118917352141997958438565546002856271078872732344217695149871002267362517043527887585814151536848250346700433696067278698441502381442733339874667347838978)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3109892780192018727675566035456,479948568225676996370371074,479958604479581744309408260,400169500385016218778800645,70457359891139638563532955323616924168,268405146651481279625531913,115168023050,24015403004544226530929624579445260,25475914766627096899847914417197581,3733752895034952956850417570319,22716853402797709424417319644860945,22717170333583424789525594194350610,25151445798269497118827035401425428,253228318989209752806616308309103350299,1257898213499594034883698889246,3723877189608053071699988222496,27585315141253940271372237661835810,101209379363,3723878398533908723922275439141,3723878398533908688737902826024,25151356598886822673028008880935465,25151356598887265412911171535933994,116242879019,3763492480676610742045980365356,3783299521305122734856098255406,3783299521305122741453168022063,3119763659953011050723554497072,696982703574088768684406086027454928884282,295009779797257605868327484,3733773447659456241663342318141,30506011840789780536692826153062974,30506011840789780536677421714018880,85080734083956028483959120700346536514,2773092081588683954088936247878,3367345621852282965716307153479,13827757944633161430636732442040208958226633289,3763492480381408725488492253772,31289353326164871647821,22717170333585490824875045145940558,3763492480381300654490599133775,162184964378319173067663356096038965840,113021063761,374776154674522877107835475,3070166259093691429063660081748,257527913670278155382723162,257527470516024240295744091,2079965361398698948907810525788,1383073708244919693518825412262765475566175,114094019168,113020539489,302259497341767517918794339,302259202175810550217937509,461828554846790343225610854,30506011840789780320504639868670567,4169663750920776907672069608042,37339633152170875228780,1350402613336522240233946066489203586142831,24015571418791378817272311907095153,3723878399419406482655862362738,18256367490790653247293427181458035,25151356598887265412911167240442484,295005647150053978173772405,116241764982,3070273863969513885511768937079,2505862675569808703868814103160,163514598081719703039442622885966910075,3819512132756869756,34831632655246777520766,25475944477188039748974511996179071,3773395996563080669823899800192,696981373615926283982748220930853237166721,111949288066,156867484428278604078075700368811659910,374784861591768861665694344,3070233959382329738058779628169,454574557099129818909020812,3624823851101936661010415194772,297428516934256594264887958,374784271350003903954096792,2347400303698572666690706477722,252695751842387430690394780,489630011036498777707057829,3466348180898822679940456747687,3723878399124258614864468775594,3783299521305122770042350178987,9317956058027188911068416241286539404453251273538647954099,32470161148251430589109,454574999821002989960434360,11463960655253588438881120046140036142209143502,32470107067659619963599,277154422952952319776017004200585204461,250569863037254002317940862994978312942,232140618113349487755760369,84416120135592052156078966266611766033,93912141000183815747286616608393645132546103874415,166172891318783489594643439000368780147,28337117550869238256502,302267467254038449236808568,4576057476125528954,295011108088938300936131451,127895220419994674564521869248765150071068923040636,35420667275173707649918,36601258895891119215488,2476109802223759500190170059649,2505820363166608626787749041026,305885979580635431469421445,33059484033738884518798,257528946796050265823351699,3773371812585659403318149387156,23909772878986988360598,32321614270791040504728,162184396035040969574486149202626941851,18580549281233080221687848424903580,3783299521305050712447506158493,1399390646182648963881408310904562674504609,1361288325602285287222826672348636333282215,696982703574187872805471228394173193687976,3793203037191682791817545257901,253900722036519262069841335454448718768,3763492480676610709047746139057,37486702611429177889715,158857918561147557048550592048590427060,459410703171527897864082358,162183666145628865762756640558666683320,760352814329030813921333231098028240448062587398984637,422945697718739515061087885687528385058574130294749517559115322350,276872350151616307126080496,295012731564574974148908018,310731275904626793197343731,26861197825991664505845,10385851581424081578169382155883514,92450862609894923901971831521896032000503562900477,93912631899724353046206975273656040347672660153343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1264046301399768068270837652468550905912939465739830153250693521365999993329242577530723324183230056081496375057395439957285029536556508537486302626625818840063362095674228107419507981932151189262760908513909002709467220978708145247012824568944922066224593070069835550113044709758787608634725102020332355836535687332454521838167799060674480538125586449633259682424403463733702134490629776350575549525647577704259701661927183190120652635335871561897006273515219238895396150033162559434664158965788939611672744597702329941023930977354390986081139481965962583146049546752237743698243969503127739413072117741588400147840988600755522714148139592581541952173613710986536472066467547420743413230103813435400285340313201926431145013244488565253656804084291394573502371643170240953216824182854755155287686594958311741828705233256416332561554402976891080555437034749283932105587541002022413132844087527594649928977296967824738712971250618812648099454012727012257494169823685620761879355929677849862075131718597078652355608915290096378587515419847521449323284290220931724495793773697007559433750722591224838548382360185485726427881245198040716311470708031834566575995192848856889394910757892971623256377746229539414318865763289793754217155709987390460818454749159665877744301998068171052310987278111525431685932150054420148843466098404649304643786377576719882122246478749839550788815630131421660254478398954172091288188505700773295274513878971433947529161727148920309038692124130942111074930576443950166240070656329710848518929166750562693518584410694481094760364347086682003646349225277486384717345963173688146339247798095387274631695967851753943672938253615182242406867651252520152948893788761675325302957300851147826240932055071028193875808422488450770318885762678499402394888200126943396828408182848454315525306073273209581683329249454958497783081561771452224393563151728576762646967468173701522740734789006798679208895682952527619259576797861234607010783065545861244025315422576545296412241162785649944820721824606878814574034560836258536449817868084332512870869841149687677909089084634026868383774580245592493961443566349776751015605407140437666876322290474090740871224494281084397382710528336470023531690807480137394621642000584998953269081585235181225244120595552862226864569528485077137696767760757107880965676579001027018294138589959511780026658000679141228374891368297158538550180707533109185865767894954589236635958754006907365283101669654099361585277444026502715331728296304221671460336372522798071986096732241657392705439269964817973881657483015142812166034364044809474689261810121180803471024421570186007718443695161483814457465354133548453225893206502813874744427175616640675072721355863281283045666845633759139846821157027686189705469561654704160066980910160557490470057243552326079077325261601691292591687338730468570578446064106716191480513628228185150873286305357559511573120270679534823462123308702203509903846426435831911151820863632946532568869102915531991634559866319031943591007408324305084817472587054669755021939182066472730074729909633044969131905032757888568366221929118984415648867881999385953355026016986275906573477476046578041926615865014471646606928359641907719289036969732040799476945842381864649148434198675807887356293154116633598318480913152598610053992420847838474845774156433011195439987738417146042528567146)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [680637185043761743939122031412482794525799,30506011840789780536690616122512491,1125473186451626877995780006771354576774523099680019574,3080149578105511013972965070079,4130035162553881429715332240642,33060384698677232178436,30507259758095331026126583596061957,2416724952245188739340851320071,2416724951802412891149093475592,6302382016124023738809633368190897446518446059673707910427,6302382012833548730320595304165715113610142748746313930028,374785156793719442012575024,3783299521305122770040470345081,2466254643221995685269370574204,468280382616925646485327670351186534471113,282920816586847321784849866,2515764992124333326563903804875,2515764992124405384157941732812,2515784337298918632445968389581,301058983453634264909747662,278084522940520851268703695,2377115705658155273135950140880,2218658173032152683010557220305,2387030109256474025168583267794,2466258271770738362762127218131,2515764992124405432545580160468,2218641246004390540363750708693,2278072040624667082946726860246,253900693057175954452616663,2466254643222374073399976662489,3763492480381408751883483223515,6302382012835199039911131189769775858541356298217740080604,3289482124984243279011309524700203518653735476921263427801751739143660,24738770897104843341109081020913762343703340972420313036019124568104867327]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1522654958831816118100595928162013824351549765685116160812612259598670887771617024424736761268646764815763014997091576035415562309601635662735901953584876054138473672183151998938118284440653589935690939648128469701038922685397366934256559804954224720345660065982423733624661883112385112926383403067247875226600261781196846872898077357078621400517609667230996267481150777031776151348414416693200328863629906756084629601213273965069234147008901841868589202510560538529624652165544166339395215911668867502201873298076317371714033256220794367880069450870917964116259303523633442599667931375338125758577181654858179753264041638958593275674456282113963055814119897238368047078985012969753525616262272451181636774400215050830985082969435757561046102258819560252574872759285378824018996872926795941704091025096281883603990716909793017963385949857312443716048299823643749989002115194127400513097054693198326035973253834148672163807091085945681574740128378534773618195503729479418633873863784037575676950153870154432041253388933436396953654228699866438909496949552087026795286056939824812462023272597161874682411674914129907318900731487256818783545637377197784858053584574914471091699843813087328228206841884645480778166105097174319090905139873231227574698959280865786127253856657361456560266188090825009321899511664684085155365900079319788246085872145455250585776998485827484437092535689464716209891908156971066942826618653066564371896196637844688714617524944088465815363447982746432911974329238599177910286077153621570932024302275464918041858674524672089220583038308095923946162474182125366164383124402728149942850019768904107166903378860654241232259718224497730597579521918874787932647161046893845157219634014596987875519118978678700157570373401992486256800079952414532651372405477502546812917852242451252975483027691031395413494198302343932769101925940212950083428977973484923198891419476290717261725155638106609851027296707676402806864745145620730306133562247001535663861087294924624321054785786828479589244815728223532293907174419246924095262616091035631368394018074634268645724517841814805121962131296791664907361633131736088346510081155318382159179418814818686857602126609897430406514551952238053505318596755282079819547296296218164561558623007691016282317493076540435294270255718651307624693984567037028258665877387585359313754533869253206867892528752841079976097881895095693249515729851196333731920851508987695871123086637083127336355764062971350748595213346811923233414163565256631905737642015021070202418442214054998080497194518950076598039618491941321520820035932591854480247074921897396752328151804004536979038119345755461382094349033238613792480408527116962433638935246213767639138689996285812094610859101234032455925321586223325072135790308197709970295512445108841199464600701338100148504301971765940577612850560160939752281493240198600697675651532441669376778784053523671619202427002423210346416885159820788632)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [769333741800970303994213293965541395488084788178621979,32174472690159508330012,26861594246142497986077,34535439789602838222366,31584104822205959607839,29517817253581004346912,30108185121534821668385,31584104822205691008546,33945288085635041662499,232141652103999660541089316,36159672105764133967399,360275537912893099765470760,340930363327552033328272937,360275538129070279925765674,442483380261475680100226603,336094069753274360757032492,319167042135229309839873581,324003335781555780356019758,253902021312832249476519473,253902021276796855387788850,19554540751508868847492566442055230,1257898213499540007081870235199,3070244848864345375677988148800,1257898213499503969488221247041,1257819624170995367112986007106,3723878398533872686328894494275,3723878398533908730530352502340,3109856503562975099229216085573,8600633083084024328786146398639686,30911660032861337989466484223645255,67796956609947007405797159546214553160,493256788495342665231177289,493257378863210619048629834,483583611051007752809289291,4090272371908672979719595071053,4090301394983969988251246466639,4090301396164705704361229620817,4209138803052015969734732486227,115168220756,4248752881947676631531862562390,4129915477421837873158001595992,113023030873,4169524721794883800937960511067,105504937564,475112864947218479671547486,475123491568991181428037216,479956833592163865285170786,479959195063670864927069796,107654649445,484794898125908214825686631,109799380584,109799577193,109798790763,109798921836,109799904877,282920816586847326348252782,282920816586847324200769135,282920816586847320442672752,282920816586847328495736433,282920816586847322590156402,282920816586847323127027315,282920816586847330643220084,282920816586847320979543669,2456355958758781312716815472247,34536232493511633540728,30255578934535570724473,34682797512225863112314,4863988760683452029,28337333750042583897728,28337045488880106608259,28337333719256258320006,32470161148247404025480,37339633152164432025226,20284796639806441709977091107198606,1267804147680352996499180033680,295012731564541987458782866,295012731618624756815861400,3723878398533530386369204688537,3070237586602510439716138194586,232140618563834795087664796,2099778444294981667034041947806,302264663006639271734515361,2476148492572930182314990343844,3819512132756706982,19554600181095744058267587171194535,2416735833167861145145346496168,253900692949087332160214697,2416739461273719756116578145962,4576066273292424876,2476144861072528324441068770990,162184964378319168934655794120283395762,37488252071820866033332,2317670402747001198388252251829,30831778316589461103425851427264184,2069044412102195597138909847288301928584891,162185370066125326029605977209815701184,2387034944959824541282809681602,286545674791597047582168772,249913038346299138246847887147439756999,19797810808792143628950065310078664,232141208373131048906036937,155537688445777277531608459808732092107,34683139858365310703310,302267467019816075650635472,3070244848421623515705372251862,2416739461273719753907621893849,696978715322273227600782983254887592302299,287752387290192760381085404,2545499734240176183113789085406,156867889997223168684656616128699700960,63810651965122397204138449283530168036,2476164203885642158507327035109,2525624985795799388758018594536,2179039251643550627919248627433,155536227854754387459920287258294359786,2129510768264001333967905724139,308313128739189992433129197,32764300128355721909999,3723878398533314149815147075312,2337456890013122228009368131315,291386249379750242970801908,3733781919438559667073521161973,264782796933714012697237239,229719520423692168885671672,166172485977601756558102564550025910011,308303831273901288814614268,295012731564508993519982333,2456291877425353621063954339582,2179001772729533281170834888447,3109912123005168592740819736320,411048357058066173695497986,2099788120866915185882015340291,166172485670591416561234960056685762310,10081102089498557185378438078499934931316119307,2228558066273847025726294824716,27585226001110549700297291700279058,28883389355890008650011861386041108,25151356591633120091309052928169752,24015571418791378763220315990955802,2416730997464582686614689027867,696982703574019444042058530777271878260510,3763492480381300674281539540769,2387020434898185801986774013730,2387020430027524740010880669475,28337567983399742740261,2337458098201018016701543388966,3109858921414632362678089488168,19148892559436573398894741836928809,287759176754973586400646955,4107742508908418860,37045314008291889780527,156867727846910454503139608633998448432,291386101481450518387627827,291386101679666081696847669,295012731672674566862411574,2337507670653596706381431478072,295010370201160965587343161,1328615238961551985241418645183443440244538,2297893588806168727225953851195,144902403888464179111295630985744357180,15578742729772703643040896451090239,2387033729982698209565729756992,36455018197933184128834,2317670402746496790831940245315,34831632655242214119237,2159214077718472558389831407431,297428959638095568348845898,2179001774795568621825156585291,29518339723916216670028,295010370201167567220512589,208699099416401250836962598248718178126,276876482834883922386098001,696981374102832883206426034821534257518418,3109856503562993133419739551571,193451598171349688572155732,3783299521305176813237878626133,28042438110221288937303,27156489905753658496858,227305653569578170133059419,227305653569584767202826076,272040040677724198036313949,2228556849082877147605302122337,287750321236831137860654946,1862070986719092325309359888228,31879811277092125316966,67797605706495997293460516603259197295,37192905966481298560889,1274166735480272073760805750426476581230460,3783299521305176784648696469373,2357323175976059072650696005505,390023151208452508659740601294537956783275658289467549103781812118,86239034576420326562845653651558541729221404792729,2416720116099134423836301367194,2436561009897618968197820127132,461828554846816746537981854,62276107467147748232643990811998510291053158996045869745510309,301058541308287839143499687,2515764992124459475741108606888,11329998275099575520777111812694760772060845995,305895130084535885419648942,10304702164990592849198520632842164,454574999820996384031807414,2228556853214911784722152953783,167500902667128020416826783050263828410,273244834714925284021344187,2218658173032098639815028774844,168167626213903181131345639724951934911,2080011867345974132072969990744461946951617,10142373488557809100456557798528963,37634727000958949562309,305892768649011490688341959,3763488853161210035830299432905,3119751561396466806824578521035,257529537037775644066322381,2416735832577565334785567102926,165508926764074115534252844199817779155,1344948793871870880754363599090285138679767,555407955725550533873889756378362844354521,2278081712621519810338830161882,2466267943767591090154230519772,222466703393909317098969054,74445774203715787254945616538280204255,3783433726238289540885537298401,27599482034482358163426,696982703330798934589699265315005591984099,32617663014660034664420,3070240004454149668973682399207,257528946742000473762338793,303470489268775985860319211,135596834322724938003780128137981990892,1045472393785732161168188804388404248713197,1045472393785732161167450934625455866648558,1383073708244919693518825412260563230988273,10142413177601617588666006243121141,2337456890013122232409830594551,3466348180898894686956422928377,270826097397773511752161275,2505892906980809517703680071677,305895129976429699126925310,28337117550870043564031]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 622933115289427035454105140828935001562320037078167214317532275738701772649971050442002564348842836277006047820024432136918422316182254563364898070573626839607430087558161946580375419857074190276985192015543918247729938077637033760121996114689299976939152357979525983976112809126577826056299095480765738016153018014022994300595776779202212051424628759399716864646075051943327983499566445193377929516930617572338749371351796927976242906447810834333849058861609808115351716602566864950915220817240609957544979350394755185808950732923773116102239434087897139783278025540706492395464699183883880710589531956070083193370454668342949923486611318857794276696351342895421292344758952958028186607778729538978411650455696318542277317909016304980982757557663851393654120383113107067881585738471320849145334325243591905518835052852535340488759087305345843823819897781309399489035118207230473182646604719760621132957578294886679321950494556695373727556233896273868277180826970481722198280138112964594394561440931344830790056902754962196876074907221491544195035784551164962350990302612274823137568809654554784827867452312107628873686951038138630950206283837681899611747636877155278508768581821681615257447262911094352155604231806701242084713259329454630098244747009649462925310906289541920288949724019644177233943133118937538374083290236453740452198854001370038830107362174791823705428707780697168721162289048217541758937508324593080022010325520796267032106879451614397074405718282406561917819584278801435181931514588601689184592489961458228080308187158552327709718087310337159330759158462895338855761327565678371329383982551180987826609633139384528913615354122342194827009313315741154429907792150522053623987164759947027250962950725266357913128533882213626969533171874483388334754257744635051208878445532606192169561711830982826821886575597851015612195482769429461608008573618520927685149585920742660547255962510191729422745007259905891013497164175932894225681824817107744194098196838663271112805777135450251563105610582483646613278134111285857626162189087560385328240569951205897903724324640489156692393447530279905013450373317690002067269249106154986333951981715101520964995208207863550531496317685080847394206659540837893653463861583167150836954334971321999068231463870983709624660608164565865858632336468867814600089520041799826678661581559922489887470484204573667291530414007566592217776685145485147474039874910874262557100681543437910358810727313422999976779732390743112338959021977667586346487291221132497629743739903450364791587937868518882921565711415283904778781678312563043496053849625614875657130053905864078244263760866202551344020999207956239916220496875894034465480861238728777534775299278328827214460641363750130073025278326267601992516338761048465536169834323922045580360225786858525456219674258297349057141467056701208249347733935670064985632118383281479337118906311793852878507000104135237604977766002028210145931755855024457106371017821643547757686572442850862989322959632904971618426673334879014268394468299484644220426601708255295909807471133466812493520149415626637635745960571993062418798830200119390092518764676253977976387572528039041297959158984395610780602103659459905588385113286275469579914667287184809421442901144183862049130345242850853160818920259761533645447388374770389806075690059782852819681067517271108620325716825126877676677127589559562828033626366550806434015388388129032841253979466253419022087094387810992710614118635292855754996173162429291894625833153875785067131082579516827914042095906059877534284779294520536215034371676899772668872345367566929570705131724948927904330523716155800662136817356993725450540807234864228313869623419331213205274864629030032173052899818340112315759492559216328339834295790305025683478935463772910833950760980716695145208208256753206653)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [422248705955841,1901671769201714720458137409539,305885979526585640750290948,295005647150023188899534854,2387032521352242679496432883720,2416735833167915194939288623114,2476167837747515529981718927372,1355848464654430051048671629087049395476493,3070244839271966386558696986638,302264220284781517201020945,305893211515041631793322005,2248773312146818621128288048869790425094181,2387033729982914386746694342697,2079970197102013431823213238315,285334093019179959473772588,3070166259093691409269766527023,374785747035484401603123248,1252388663997044768903163283301146961123378,295005647204103770776639539,74445774203715786664649797383481399351,36749301299813494134841,10304702164990297935546492332054589,284125314881608709078587454,1187040492654556085498254464893342642608191,24014927624686742370886763183380545,2337449635720280714297320446020,227304768017763046341253190,272040779520321841877620808,3723878398533872664338930374730,67797524626382444011397843746247809100,127621060600771240447890036323971504206,264782501767774641478080592,3070196483124643542324197759059,24015373314535170207209913720805461,247858867972308196580268121,34387757689040325974106,30507259758094297918360070739728475,34388009943404070901853,162184964348604985494857252019271506014,3723878398533602450560311924831,33507511276721658901699567054592098,2387025270896468041701338912869,90989450219101622767268362187481719517346709641321,2317695794468947829082900404331,3109856503120181183866148919404,85080734133492976262689068722957359221,33797822254624552360059,276871759909884328860096636,295005647150023189973276798,22717170368644487329768272528840832,37634727000954654070917,3109912127876189892110710282374,299840317068524611945896071,227305210955804592599898249,247857539806734889492551819,2386996253282290156061313079437,555392667169343382335576779598782557100175,3882326258719940343936451811473,78432889818080562102233055728447395992,304685908918776304995670171,307104350277216629134727325,307104351286161486278301854,3549205980934084767,3927605124642085024,37340443892473248225441,31436639006588096059556,37340461887071689808037,2387032527107716926675613653160,35569556421802632583337,1901671767873459075158502283434,27156868263103848159403,19960278086147424687383575307229356,442483380261466868974721197,459410703171512495842433198,308303831273890294772242607,276876482798848542256011440,454574999820961199659194545,302264220284781502705277106,264782501767774642820323507,272040630973543352835119284,308311652477198167364376760,301055737187024657055357113,454574999820965605759785146,411053227052551430178740413,2931588307957733810748174932158,3525804362961725590651708676287,3367328694677325181649181907136,3525804362518949643505245526211,127621060600771239709948209184481745092,1109328479248702872074074790085,165508034338067274143738734399155345606,20284578701906152033814639065143495,7789386226204146541703005213366472,9087618921352024811390322480584905,1197921552703522932728223795431397799237834,85080896432395979681468193672747456715,85080896432375420415290347995272288460,85080409565416877166995646704291879117,253907698650631607918955630976775788750,10527225900441934384958173226517232792677390543,57163132643667681455728475384666265808,2052663664323876836022251746954880496638161,555392668548685893131951695983097139042514,15612209523925131172426983630989572082039036115,1137445807864647083870656279453923267145172274601892052,9244375313765968602896380110397918853172734368122965006549,7061745378840254678,37339633152170874706137,276871612173769171545463002,2773168248785530329362929555675,9724170378953137392157761085451192270042699996,226095842306254599969642717,1862087911680566927916634642654,2505877188731221047675273091299,10884048715314325628384766451984207245547149540,2337514925536680037839022495977,15578742745490510257565925365520624,3109858921414614328486222698758,1274163412410282578828060271914595150469388,284121477454383237738666272,696982703574088819461061451322748981090639,696982703574088819461061451322750323267920,297428959638095568348944758,193451598099274489729489300,2268180609716298340578940164501,769323143817775160442369556646714385922680052496734707,295005056854228226041059828,16552347919230330174861205494045173,2139382856949714265776266058231,3070244840157428127491186432504,150907894869622587603185731867889738111368883313147,3109858921414632362679431141884,37340497948865331534333,1377625206260357015430742648150648764242431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 218589886296048995464510482184703226186041788021152944902054081472643131874040700698441707000299935054051377031108390491977767850162651294517966587757821145942998840451569548432129435777372926421753019219610662080628972998159247905955970533151891631576627996430201792573471642560205403129677542216328277745419187947708780386137430040045739055619961873093094151072831355349717531072582195886434063844715666326544099092710569208942679129010107011628824453876938111082997278865056413002661355841605973639577475213262036456196417469999166657092050015635860434989080872113640150344013446500383569046387961736155500292680870234855772009129181941002109514473534944478682267052734859408411374611771729740488145716807898939736450364554162093350591132581681997154272932824679455168165944832114427077315943171995202727489748726060520519482331898172971730135175662435163173611475971224505558868017228746416538076288446076494052277099574459501101747231369744510074849713198081289672214759784435058891623764423488919482872943716930759650642418910582106717013047276415684127359353043416688680118997947379673516598956856319909085611001695931004797504296235044399999803827472961741016701294946306576229435339076375006146670993358620105833018396244603322857803229486478900656500420201010270333285116340172173345839798324444579843891254760264442149035979015755741904656450917405773437990334602059682932680334261985206051540947475907779790855611206135785470150971284115427852845869849925399000723025005253945034516762512737325310474289285995249510734000502661347054008757916779129376455637483769626870260956303863393084126023606703580229558799274108674634038568802039071079419224640103590665051651093798923178206036515206901821364727567590994722828841416685590575296622843613653218304001247390640825444343016564178795949652720832136570801142137768769904717535522711565372016812263637409175013400025840478497013801652165695523449462136501460144945495832135438645235148014576426815848758355998020107121391276843183527905438778421176547002746726351815623649591406462037660361925498810148156309890185758102668125645877839150101432513242440545905363151401861283370509720657848838561523434245227892570581924462939358994066882917147176304675386788360241363711438098681635001703017891846252086804303449069799242618676236057019326550269576811998061457280388361859921229036488852482532978406187113596287964701120280355772180684577994596577435025012921277690710422954255281224904276406294193415014506295507543158410276565253417441745839265016247394332302206023918786483989392208833129249598628328061632545218886539614625246940684113767439904583851398240388531948524567375047420699565936817218248978527085640817141697985932121806622496543826008267218347371311457114156467611338260004133788937001628883742687467358005263361486856127147911605618973364901032626668425409346639853146465569156554014889388788545318541307215007720759230025998119177035282726736336498046904062511592371010461507454487009981967787814345671254821181860662796751074370531572836373640070878969336495353923746450271605732177296455814680625370773396513501865384562603962139357065741319621041040157577583671376438959308247230530927236736956497876138300387869924637638143991334078052374437066023807120435458665348717230342974956861958664703672456029436732651813055040210600709813363568873992688930370118919351033614297395376213353545712889651827532473283695300539784371014473257314007837683342991260401680)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [168166490329629850858889187626340850177,2505874764828293120124231490053,374784418923954293264587272,430393531643407235837729290,305894244640800547561445900,19797890041790804217986280237177359,17850550900179861893186884204632595,156867889997223168684656622728185387544,155537363669712743397447774189347936794,374785747035486605189782044,10385851610443466391306522017339936,295010370147117765495495201,461828554846755158048348707,1328615239042711351141929650579851876244006,253901135869125508853242411,37340209683300512242221,285340734711847580704873014,308308849382854663074552375,232139437521728770345245240,379621450331966117467986489,276871169560024181851691578,305892916078840100493892160,305885389230764286928853570,165508034357877941549763662685065452099,295005647258153567937763908,17201464286141474253042658635291205,302259054493771569484634694,2387033729982698209564119112263,155536227854774942888634960038787553867,696978715322273227605948756215245447371342,2387033729982662174168150743697,91354602577423562093234733380797353001454745426582,232139437827973541247883928,1355837826611247120556491958693208275295060,170826325158582581490940637689543662433,1230603282409491843918266367004386586008418,116070898748993955215154021,150905753736704127701821282953430936052896224910188,2416716485041508486718147173229,1274166735480272054416074121158949246868334,227305653569578170133158767,494463942418609938515958640,25151445730569651220407800007072625,3842681952546502449131768650610,227304768089831635495459699,3070273863084070169973710461813,3763492480380958365525756189558,4080405130438015715899931990903,3763488853161210035821708483448,305895130102515090966092666,168165922055694426847782988041685048196,257528946850100063522167686,1257898213499792219662293146504,10142403199118751949583155377511305,295005499630151179220687754,11107110618461406980932450052720874248516672397,2228539928253725423486414691215,212796772756637965832395664,2179001770811017847712174939025,265991427082939928335195027,91354602577429544268510369184872008674293646891924,291384329783294536016403351,2179001772729515266772325407640,1862055270388235384555915582361,85080896392761338715454327031082392475,2693850619857224027070871640989,2179039251643928925887216884638,23285474029140240649479316111661989,15578683321949887404290549089311655,4090275999424091667344141687721,253902021709162212166835114,3070244840157428127488770415531,291385953727318742602652589,1350402613336522240233946066489203585817519,19797969280835569518415182232165296,2505894108231648681763192970161,3723878398533872686337485446067,3070237586159788581946303749044,3109815400085126236027799641014,285341177433676756256201655,24015403058946036005546125238115257,3783299521305122741461758974907,2466238919954514436863683599292,295010370147117773816503230,3723878398533530359980925164479,28883349732136901950712539292801988,1109328481019049873395005070277,28042221911050895465415,3783299521305104727055732284361,12489626120434094049226979559127368649496861642,284124281611710407660215251,299841940742086534714661845,11463960651265904441699022705057663091155672024,1350402613336522240233946066489203586145257,232516745784445669075176505528043023673339674214207340447714550581291532983295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1853456808930990055428401871881073482717255830251342203085906076456813567781337877011605747346898819514536814208689188923850045105071653643202847470419625867035170447859708616803821988708307291426541636153334463871713262205104383283353891653531114088066273252764042508890811805975692343303713651113104477022112355529332054044275706631978569145446751064176989398776064287162465991315035268833647879617076514067205134099844532642974481174340149527065180384258460675306303638020643006051287649229318758250963374927554709685709518153249410116911035967385430657237440817872058954949649936054857746287643469709323027026625179399429566848679769766330230519266838221383702416375067765719135253701449323495810726365512023602227884678565096102011910959128180309698927745347278493473301382863967300490587356811341088421501721397435636866728303720297472693312957730340821673953364990367064608427738421550534136501166555537807627458239955395534566542450343450322033438490417218464581883208111265503636252555962677918850667402732692941785227769898724254793479131461933054679955327662152056382638380504910578298216857709056698190184074463862720586848158607085657390972815076656958286356752448405886799902660978485972710492890709001371102588937565762893595484328987919433078864079827310773675199239496195065728011164500458925683190520250047678590925264239713136724092577206878579649507118011570910414510197626983251927495276426541409342239880681083172672579465934243155070549709712269582037596936496291097710036476427595755998000806574097775780321448267967802428368627471203200808801441946745437664616660959477771418038951542812535152360073975783897804487853525995069771524330460450518797195628838114998577522574653042524383587069173578442550892306692347546044415792826990257550180282192092120095156171251678013826438273674147852859502570301824029861077018152179426382301012573112183542998942320092814879690698577562161651275153704116636142473619175518660524716979432143573551603679209694830673659703822605483078791194122333630954727644032534171488460412583280368644300738872531076310493117609518242574211687382996984230345598874167935294076413196427751961893103342272717683537034522507378351020126220894044193606888217426520899484217746984495033341279758128420033543637472202209036048298083791288352570168963680925250630614211075706892637934932050763471649425352651323109653158605525885435939890304903987429319047502279314968244935481469473083406646573922856963324842525834631925637669017875741077687834630455928882625679847819348601080480527523290807288698652717988896988270853417453362913001896807071590869965387027963795617201664074015717665623208943376079684093680253374200508259439564073902917502287737104400007252018876713247682726772489832796618903737574321642130092645713020620552528077706387739740020435362134217303239486649433005667343614998155885981848596333088125165257531435743474665188090558361366246046803657696145977931894865757829002200692736044994534836078691002594470180659347000574739740581944853717504292936312690942197736576176425033893732751347391430362094403246626018596958975798908438849915547216971578705207105930798894112806218019657831198342360893581328946874033773158522408107244262814187300752556963303755918186240907740674917408077140756810609001716414177924)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1045415228786829455761797949068030960081935,1045415228137732917650324074786775141325840,75731663524217719672497119274487340461822808748589907410361361,3971543769230211425550576262163,4040868417629307667988055333908,3922026173857911161597739408405,3971543775429326372593704377366,3852701531657929866203388451863,3892315612915062035000160427032,4050771931744475763144120212505,3931929687973079256753804287002,510165874185390987582451842734663111478814289618127530466738740251,8564041564191484836883591034997231456145349660,1045417887567339584087673761923824240172061,1045404594313766638323340970448673308810270,127614975214273275823576868114226682911,15577999904083731588509743625509920,1045417888541014099398050326985730058034209,8564041548904308061391455853815049676640099363,8564166793420803048093654938728425091928103972,8564041548903658935135530177177711047948409893,164844069010805937528557847453176011864,1350402613336522240233946066489203585358939,295009779797226828402891895,232140471368281353145556095,8564177683784798918624673400602329491743906954,3723877189607782855722345995403,430406665797251917004545164,299840463885652532904369293,295005647258153567938288782,2505873560772702131741129710736,3525799527258447132141183704209,411048357058066157857315987,8564041554221706822344680990775962739557997720,11463960651930518449504674724073199235402865817,18093989320935847619412965905243293,30505942512520507732433790361705630,18778556076390728457145327486825172222772780194,3525793483219752968948070620323,89162350132322890733549659933254594159267023035557,411052931922660649335397548,150907894869629232363822154123395178905048761048241,3070215825937757376390993779891,1017742977359174497359061725482584700300035361186454710,85080734143412214383964900943617301688,1285058431381535315335934931806830628707513,268409573870074366037433531,31436620943808122166461,232141652104034853771549886,93181256529500320193071226970058096606464763239627,232137519637010374876732620,2337507670653596743769121791205,31436566948994058132712,26714002281350650698985,169494582143972959198101776474941955309,162181394198801919911918657419404647667,2466208699761007570070867549432,2743507250259114192850645032187,222469064811362123680357628,579274657343784501690655370805927760746330578144090486994442525951,20689959498928633422456391489887488,1901687487893935094991488359681,8564166791426230838143274624473304208562003204,102317246523476110492938757676778194543122105965832,257527913670236370182446345,1045473720985308705425324419182185467092246,299841940201654579430202648,1274166735480272054415926547206359570455834,1901701995003986619152696614171,186099789925761307277362402777020767517,3525783811222792086979082362143,11107099728096193977648654817502880219724258593,90986684550984061440086087666515008580734752529701,70156628368618773996630263210554365191454279802150,1143432118660357440357986791319554726185114709613681960,162181394238416001906830512773964766507,730416145228296906974590359208388392578268362245676332,20852832871399801869550632661982509,3525793483219698919139366247727,301049243086313020036259125,70157654371702553955906098218579770770646611664182,259945322245334287285591352,30992789678531565876379096182627641,760343313363891992106192396237804159391348605891648830,291384330431837069465754943,24015472387221949565587707439226176,257527470606111626542816577,3783299521305122723869572930884,127614975214276902601035712001750801740,8564145012689565923378682229689880355033718093,1285033838554094122257387581832923357125972,168830130405394807618251284175130729816,2337507665930563710560560651610,1312285671329393991452745141802250553793887,1285033838635223761880920083193927930223969,20852832871399653430783760369884514,318459167814672997362521692557355454492445552441376352909011781679748619705708,85080896402656396549126187409244200303,459410260377588336681721200,10526997207429467880465131249464035163890523507,18422593422227070910214305196627728539778096500,16530282385046878002551,37635303532075701673338,206045917960596388938194337033578913147,18986563948293457916916842629176700,2248670961509706490331322045985120718822787,26064027515454459554238916940289964311346756907388247246673224144675315097,1749127277826904715911388571199799459493260389214266895018727463630751839114141144,7601938225276440545330873007948026076234724813181925301730,618759534419423417384926662326857878973088372743248872956063161835,18821509671522842142707685734959853052921315146162327903257386835488861031437750803960,30923166982983094959922732502825207070487023018054340626155657365260115455]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3005105050440495795806266118245304015017126646022114690131618389508574009942719247620185059978984605268939439747259770351139556352300098039266970219869935496888363930763517533657361331267639658890278153295675231540257850397063167109265480243378592222730427814571238812050857779513858302266658843981975234559272031725950813835388503814182947386867133035303006840077016225197787188474519480844952903863127798902954294950514116219958767638074316060375276393817033236810990180552843287453619252272635206490117282935136467082594320634418765416134987329709848564088545217698187132509137151038149278176694230019708081780864595621872265237446178508684564227286083731476318483806038243459309327688896156574848803354980078450055575603819712415482559689826525605220384977973564487858531057465420095535742603992234175995209054868790188855264367307997428521239608963708119853753264378712889322655983248739718002052712531666466454724535794759458261806201873948250859800712517196118318421602755472576171102520400522894443608123321162585805144447766386547596580678843105088292724807758754137366595407245729773769595990597610903577048259158481370146847745228513290281653999084984594447235454853196654383447815334279764285185101812681244697484081594868709817980532670837476196045880109914795632959443769237532837943157630460594662121404258640619920322225003821633003938019175253986819793854531155713626283388852329782878315776277632407237762465240911048984080474711174142257722645294710969472671332559133073212612306101906983279567471764622361324506968341856617751484571362080568087382788971417071333156426578003850579376094513520871709022980556524012743474220289662718818031475947862502902502337715624972088448620428881498726974020947147402128323104667286399310355317887003460347326638681787368964136055692427005979951250039903881089548756808487136305912122876143178084104240714263271998683507522856961774406127597668398675739810907117269132224696103139010406454565370627517382544832644024663144840722814935932926892237694799830123060331403804195203523449632336530666941999950857722374758122006316908997837685422242184072275361519803360025994817275473640123245810709364137761545685601623670469855962644972853132799060855412343254922301313150728217177805147227600462774024933279274596777833153293564370218454096900956358522954956752699679638003199289741797198207800060374065539798761203330757650693413357247484186313746106706384124809661594062841733100273984156995532162019179073713355943555264105759315323767519224607742861961599997732637962886325027696662061195978146430242500996384802670011331926583000099992613721029060672555183503566764299412319773457871450721842707642009702811369095068232691529934102855096344632479239851346639903229680606178060334048239279707793893183676551340343285603056721651067061666900926837034387024377790266173539859179025296176560566835251971755790918233262112344148237393648500509837648167324731412565346745925914951446802022172180738306321371811185899041980552303759652924682215022127008854667449657469375805736981221017990712159406336030484623302248416337813025258251488673763344888737162039386547126548641417960624553253606948879505163352343517745952829609234944194918458996967878610658894126327990951131404438052395604660660130652138977114273200231286318005693683808249123129111781021365596016607268)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [31436512846421143690833,1862055270683437321935680577106,11463960655253588438966964406332716886103727796,11463960647278220464257469168909874524421660341,36749967916137334841014,31436620998791220076215,34831578539479455080120,20528066657189261071789660187926201,461828407164722774384025274,374784861591768865961189051,285340291827831633759870652,2169098254481609867387779129021,146230658279083817792557353573640314558,155537525928989572463237199982736973503,162184477422205975481192584299027635904,3525799527848742913905338261185,15416433952269241792575318232866498,1045399276914926429127296552780604568116931,8276074915343749669611879468179140,10142413177598518121249085675249349,1355841817297328240944187692590731202928326,1045415228786829446086997191256831389114055,1045430516531522319109286453182776123924168,85080896432375420562882314982115385033,85080896432375420562882314983457562314,257528356446190115056688843,85080896392761338567880387636350820044,124236203214690940100156617822187967494631274520269,18421373885451976025779508284618478049950408398,12489898257260267394153936120323303738756767439,5811797840008313565639099139345200149095518897971180314321,2466261898843615327814699458259,1045415228137653678605411398568069415870165,2248670961509706489121953486469736703074007,2466237717670549623838492696281,295005499630151183516180187,10127670449136593311019204895258464452118898576031705800412,139587233524107021248928040063355519183711330738094,93912007195712624563626996765523949079411710795712,20690375466127450329217009193066434,1904778085318179449274840284014433985422003025330548012301974637374376561802518519,215366279830229643539444591859519918456494033482913727211665773866698689937366140981125119]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 30281220021530118199227016716851179124662693537760787822983723033564159246176834386954701593192706870012387687308875057377383733138264576209996631076748281607137690652375139190032005310547930774369875331114449918169065700645618135423462843770507121681302140855949154267390812687006854656211682720521923263281451686548566504750481807714381759442170102241745474901563195763488802600026401372959217240454588491804955388957957789261813024213331595337607945725739156508406929789874776207344104998909371776201016758638456464931415748694725258686088016650749974160358934925121037542811765932723095637342146015145092839840018507700474472411607137506052404847777983945831137684859585345467960904378348074188159266468543393037713422219072517316080134246692621971077447284041027848515256076933927134759760746917551985834666376954898460308356113062415430785414663605474965407907640082932364547742506223897780485172505602419289242447249192425966646855060777546318599001564455541210392379085981852932879118422029128779120302456765335468291235107045141914727735148055037013921149912668774423344717657067161952042884342755082854330761129585901179246807590460802317352549325006017626209127125811011379365448575945350956947532322001511040937877230880720076178078550243576906897666140600574450111590260136495177141253685693653762992648675347433125427975525377929957272737224107393349301390424631143949881491078942107402086623105907643829317532126120507034682012195675840044855134056611643307630581219580388071526293333712840163894560054468339266937234809526566710938902033242836829494447133468929272589294212138714492990315415710456638696756698086364149385923644143321551721212799814067336002671760843278242257676432220427292142554445073706579022646189954024012895243439033642595310697776459227421270251438210783460661340809846468686470517936343144524372651099801397946967285926735724998607902044170317474064683257875317032676473925506936181352822525572205778535801753911192423146467022319235803927298063844914204942284247594258063341935463871280489973430556690847398482754480469418929270152686701768512407960488676833405196453449937126083493707585754794758044629596414975630763446815760519661834309894591020101333797185798951640073499271312898959564129013147926583249524476968184631482296335313475538960280113854922833313453283760164055018107363922270374465252056947720333711087834013133372641200091955043228761015566284466013231917410901401453204775156482709727045266114304948473393144701456288439159348045330342564741088658787747368732630691706548645629718003480742318503217338943185403346762502677384827244136471861751953933948530078874930023564701747533022943654962132157509047617054290193866219531905910251836666945671105397667778008057861657617158841069815535789176290317560291974516288759522316065060678774889552568411680448876477389088297861272925134977358813429651404286565529707925102644540262451249497793633930507496989614145680583261649999771307005480113411604114050173)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11463966107086838174090522031710536336195493914,30507200387757775583611032619196620,2476177510334555939558418129124,270827720116710870238634257,232140618563709448882528559,18986355939303434069415758684758338,696981374102704114470388257062384223166791,155536227854777360888154419647360278857,1399368713433881251488130330808350215020977,2248670961509864946656350574660313175957945,2505855422015269322861316972989,36749859820935689576896,303474179122051077823406529,286547594045691218167341506,1355839158841326767592127908179186110439877,276871759909884330202276294,162184396074659886682524567770393518539,1140479158839642208492249178319502439657344572432556501,13827757945297775428563046353684904472483701208,3525793483662492838916586086874,336095397918854265183117788,11107110618461406951252113435953734097716650461,11107099725436439693977067502031256528483262950,11329932926262807292132083681948915270250504687,1904778086202304037370785005324295614562297883679042406734403293171265806234657271,57272550790608110255026545331031016299667621184808106020417275300081219489070973788830033575437121976379582947839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1423175971640153281802634601337558552893407032569032270859019939081436496578206787772585979704240212869844186604437549315579552145750258523413047212834507444875269036422675795546269698806474029648910955058934139759917958024942698492389092366958744950841689935555517893799815371967227978063884135549659019943694221233076899626433474583335552071709624518350686236496741281784365927177485661939865890796276498670171417250919522300141872256955170791692555835862276202995646727956558419017761891401903033964894152675278801432694824470388653646197962946010934664902596232499521912760185067364090943362395283993282083993225128002599884361247258806335247613336833219839840273308270885698272822147320209904636174167728102096702025093681789761462798030890368021991621279474790801232357857984798168984563416993704526960986729856360535042048828204156396079069171734875628775878258883465269817923844858268164902759546253009243298192245698177792127332012494554889731922227579571796690911514212481164560857369993497672558420532705142528620283574004006243069292400226322459406369284471350534101795028545868829842310888282442647247100003011345059562532981743375778931554171074564280663940861127854636226626191266183361166108185371403361152511196120788157056418124820370646651651013656150604631303659129899395222386065769112443471287280899903083154285868090725703397215607653863387784925098934929317851520677636233322760473907223002937540797028017461817252448334868585937250699900348695676566354859792875695155336384415008276668732082803351514802062069381041597228880881216271577379484564138657369477486660433486973305441738535136391483087094415971170430439818590799587028680976426297903238781101644642262478479530549844727867830130247480454282181730171625341248250446081457145212071019093477960152405773096171212051476234726735044294212045513085191625323580437265613760032547871278966142729896182470972586882803925223259078534490814133277925332484610422946545923376314426937152099951278302845860835657217683229936564309188009826035558072511101009267676644278729326404719792137143639406438538951156345106140771844777747633082738107858784849024590848415856010068001012850554832376217246145506458437040776350048153383584967611070522601296945944837514546630585152952996438621277737601974759274150205315148954138535522815289382958871783421092933286770273449497364392131076885667126551971745542170560949404559738051120990563729216445670242280164633568486089770037155697796886645179937033379829373571385470057901623544761508347273716815267876745002086228014167142360118180707338881268523247764658961429182019194237005137779507535894712624470887038894870054134732850062343013669831606793284546159080943612786667726423821168876345741721957088884338485991462485440979219774314735633905992981922774768965181283733795051026112206816706543897327091694759149891645743859001871750075247166830717820625025699173684740582670277408278900805185156258557593329587586013)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [295005499630151179220853336,295005499630151179220656737,85080734143396498348309954738367799906,379621155166037741365797499,15416493386689754300513593473180291,25477222188486942923629927127131026,8563976214690183759764965606263517004880290714,6302196418567055105260195402042080673019163838268205999005,305894243776030252389770144,1399368713433881234562872897544874494305188,307100218206544119268909989,20690494353107233696700559842616230,291386249307569485645390759,307100218206544118195168169,25475964284228668315058909844972458,37339579102378276299692,484795783947978890089440173,76738991254134389039796247067680256345210323833075318873891772,14006555826428095419675884380261923514299491261,618748283204760743944977408462853621325039173721366730402313741247,75530796289643645501057758778377270235680738477715705429173185,45610204528712211649343988990318346822758964814712304449117310516823073736,3723878398533872699523302990793,3723877189607710771740029985748,85080896392761338567880387637424726997,10142403245062212829662548412048342,30586903716127367748288533996118999,80427868042647220530197195795442476002,9724170378953137451583718674463939377330398181,1901701996184326053680916734952,4715863236872719027372758120384434819068481766541772752474111784233007782102405393951174588978154871290864623,14814636493922536093985460833410730245777141445330063765713738634454514220837755692031]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 35514245833898704144590579601708035908753748760133277800162657291546674016428628053745799123855085187507432039000313237760399363240919155101074797831194744200192692762749464455939781802386178098276593599200004042365882720969343457399573120782427188419190962596314430374463998813478834321378646363360850145745072275273634985772297641836643151871682306644151624138140842728200603158761066613259109173395183675125941143734628867617890316876943908745511178975283987410351952838410062912765175293042296633093143412065323290417059376662550555194059884433761425218518841637111744336092607334010994725267684175440688150737769486476573442105782326258923076060971086051589814771624968171806283003661740403477241989692858320308211372845892509989427096985592378468327378605146134131304187153370509986803883673241766565618383856316260462737195941973129267814823628857718728323847381501585312708122571464248436442579213695708666088445970933732194638851431213158261510935706520666320269976259993156572150858144056110056414543776394264495991871867541215161025990157559168215812288072994334562439957129467339337491804376449022378986691403392892760113994322682533257118739924635625965997498444577935073934840971300332977849529118017061466047245743943949472986651056985231236317194359525180960897110421971967555276120048164135775910430159973117528363336872953842817350675964411460897386455996676351746038906154949489177208856826298172813865942372043930491382720725788784840895861483483678881765721778219723826669599255615614422493729474819343837285184510662952725739832757926629895691441824805197805534135093412510672403487178352975282878481548730665744550117524652129861127796351739168791708065362369033584669894577216576648055170150376204026860962706252009010468886294197345360818230493185056936913729068186793805619818834554868848391330275617678810360386505934898623066017894518359673081348646555202682490238035996726975476983299258043377454444978076131574918928132985507977455621001413518352923326043837687275929048901404600459929422224223373708616520448630745071859644515052055169885535542965654175908810843352835884656829411558482390174430616668698227413130461785178364922907088009220580057313138217996163825016631083824841746374627436879395876336996802584938914089831463094560365800971733317753355870014565265426157241114432194036818280135202347644687082555787600173368345732299109699485032574719043180791881452734165413687537959594267268341463017753375754961089662838239366463535987005808859235142046668143566028921707416435907078692123715046364665550601157498147421578526271768273525348004836390672855043331026233931969780942165159430402788760292781868422719938966504555230458174982641526947028348049707857311861597002903666699689309596735105929911507308481845015304769644481035684691226515767699042983380990374916223788966290840464799387924563799101756312634109024920520532331687228809364288888686501384690787792361324243718578584443664)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10304702164989264179208858186851360,769323143817775160441071462570626433887644069652866082,310731275904626793197347877,6302295194155214114333257421784674110389199945923934069798,1350402616338358482909352967107745107059751,232139436386788674066752552,20528274684314352480884928457843754,301049243176385011509765164,15578742752744655471068462803067952,156867484299498982837296319194938221618,1230602618687999219108479152696937492259892,304677644092602646525289525,2476164204180808097878546818102,20122418503805838874157909256447031,10385831803403870842890248682513467,19797969280834093634738913020617788,2159214077718256376809477121085,21371462704820575015356842563269226690580813744943317681062307490565904402837366678593,232137075798055372184134722,2476177509301538271429877998663,18256278320419099347183525222589516,3723878399419406447471489754195,36749283285416058594389,227305653569562776970372182,162183666115914681584691928581572011095,308303831273901293109584985,3109856503562993133414639051867,30830530399284500837738257286866014,23204007592447390921342438517285984,5709682305021128763554418481198096366590895203,287759176754980183470482532,696982703330798934589404045295049274860646,10385792145795528748373012304929895,3070159005391055660314035692651,154872667908280402805104934551107150960,85080409565408413800796561580231369843,257528799168047884085929076,11463960647278220464257466806915879598187390070,1399368713433881234562872897544871004644471,2525629821499131894841713501304,232141652212086035491202169,1862087914927247936883016475771,305894244748919932557599869,2941491830782053207821417981054,276872350151616285113721983,232141652212138812049335424,232140471296223737095267457,232140471224095774313161858,19148496369050663838468216095908995,19148496369051549390322921769411716,19148496369051549390270145211278469,19067366733056565541563028217406598,15578752650219602876309153001120903,19148496369051549282183754154386568,275659882268902548737270921,30107680711777067639946,232140471224161745010828427,291386101679608872731813004,291379459914956231404823693,284125905177403645358384270,291386101247263308504245391,291386101787695263788704912,232141652103999644434310289,247858130048466844135072914,232136929016888057851683987,232141356848038860350170260,232141356775963674126197909,284125904961230863244600470,11463960655253588438966962044338721959869457559,232141651671449569433363608,484807589017359793157973151,479971885738901276459148449,2169098254481609845396737533090,166172485670591416561054809473175430307,10527225900441934384947292303790827762112406692,155537931577180436718400016866520474791,127621060600761567122745599630171841704,11330139817942382129306217776968309190312731817,146230658279074145205246684014941971626,160191121988451415857702555994817963181,1901698369406867165797894464688,160191121988451413348621129185427334321,19554471382127853062145411762234546,1361289658724949391381285926485934153802933,2327604149305917625493532058807,232141652103999644434310328,1901694740858520934814718502073,232140471224124361615484090,20203181659977184393423328617309372,17282514677053410013820765561300157,156867484091520222305033430161469875390,15416493386690197022331776322151618,232135009168210983774364867,20203548103529505638939644178867398,20122418465115489703475776383100103,249915471938308488546863392942776952009,3119760032732722245079463240906,20528215254728510756178784722494670,15577900838654786720336648629003471,127614488228432588200567603598845355216,127614163531601055678312773031934698705,1128489725652601117975966919561497952188908812475802834,9318147621066057212337441963426182932530959131411150120147,493270070439323704448001236,473927257325489637652702421,479971886423562783526233302,489643292980479816923882711,493270070511390095652693208,478762960676014545556219097,484807589774087691429749978,470300479938712141333275867,475136183217170658032100572,62276107688646360788797291378916106859656649901971512473724125,1045415230003843352996321075293932646802654,15577940457572337426774320805455071,127612865457386421971531758788262634720,15577940472081513693895267054527713,127611729563209572565275752648602166498,127616029879760787607634872989960807651,1045415227001749592192094761126699240563940,1851263690213724078240344193877598519567590,127614163670260012812925781173921719527,127614163670250338012240014369685284072,127616029850039345594143042645309072617,127614163452362010765636554326209242346,127616192158830149749253019072460203244,127615705321573701272928588130626446574,127614975214273275823504801724095735023,9220067906450640319957992560607993920520423635627527283953,1125496570611650429681804161941666457480579656724161779,127613190015554162245758587489891788020,9342667549354536019291272486007612200623694487225797223690,574732601274471323885123275316276327865635216873727243,1137523270439758151420258140726912126762348082235057429,285340734711781605979104534,147559886274853016744308416118303761690,20528284587834667214339868825658653,4090275999424091673941211456798,127614488287874265662590552745855296799,166170051821054269872063601293450552610,208713946784002256839533280177427555620,2226935420860184514475855400867840923936039,3109834742898240070094595466537,10385851581423638838244436716856622,249915471938316951766028972818628388143,274490611761449387114373332245171971379,9220067906450640319957992560607993920520279502844312462644,82218031609713181866742317763983720404512853599544,160191203236936909938843096685282207033,942914093929354585170684347232398487802884969391891783,2466273989577551046188070643016,2387025271191850134064002114890,51627593042942016946110905401294089690327515978729114641409360,295012731564574978445976913,144901105754826006109971062850874385746,1110809266771762682453641791405649229653332,232140616978440181561402712,76740609760987851803560341701909681418725053524543965073188190,2129510768263911259776335062367,30992789678531565426005931521189216,5567651920008814898601561156044720071137568947108435601690093008201061,769331915281002351563942792419298017590461379206489501,8564096016018035967600820571492275281600947614,160188606969660561279592536243552265631,7258473613045596479436136833826240030511427617258768311715,3783299521305050683868794791332,3464767858876766196417475070399552282735541988120983004953344981902820,6302367047788692973736332569528851467986489686672809436671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 31385035499913032630246038948418914175903236312660628302692613342786473515505779207372127453311574610852582221385390235684005288926108881015349082446033761377874965370620016482351581511204983329862730270852229323846356422587608722007380246041490339355476326550688731808458154724921176271387978113476931214830434024109456072584095571957398360500544937470952174737550440942130380013565324618650489462367646624783376947560076212580624550976823654251647214279394124098380829521312468043573618427994362978560125595363782270283307738262187105071104716639877215951861755049873519655025766198873353910487626683122677376439729077448218028493525225576321124601909110838364148032261797546057112403000571879161530322929013576611289631264438781888315094761972298986876263185626518363252316393152933112876457496800157139100218967147793027556529801899374814519239915447981640975809928875327062146595469639416808507291264797639139237565758638805633156729298027120977736717845285499947584650315416834842674316658214043316389239596388346621777065440206732665499370762903421295677676958781651508499730702424446168965661223062811249843224411295254801006035885910248168213732415944846727419459525152840902459811202414031262002710445962866135498880532589180344145170597574341934521800472106457762870204111348483572196215088119731828863781905196944913094381149840119417505492416846034630813724058154861777500591800556547893100681338438278319750489486933501077287817165675772000688840724561084366119302033495461153145930870306005911721821371914487613148810890170581905190466574140785217298014911097444289948229402926897524890785371807697485315499446180979140061597579758437146024639112288378174623008439020481514784450211517444795798825521032667511666177424174967541505895891117750163896396419957276014996879503672663101500556212852921202012342496906128221888196223180903100595814662894078947980611016471729799982558568000749911862888013195520357695899771308986040904554817982357529257580302799097684892402608633986943812812058040255305309990759376528570157093015206376794848501192959009745985979287359650303311998348900264380947959162716337568955920763889355743839919450776938719836249557749734929766147913789506549364302648232496511087662857504019269213144254017014021951901148272227813851192655240867345726744932618141284719336657136992361717541554019753041708138734395879321192544728269530451456114010189126644315265209774125012277953133176311242690918408434389070156066858520769742683793411602394792659660305378755951791191342058789157963377965209441064282797843637543044121581116479769098707157884601145893475911714568737797736951667540943608429122801266309061374284236603038173431716532204393300002141799412888603291662166931908086456715109596926576260172169115489493222250067565822105171401030662586017562696686052615132143640968635950291595348317773208742559982366688017878789480129483360546058777626077466054262380105613872560474396583651895322416712382022799082718890841284432203084690677215004883651373473718091398677472645934651246995277195660521075220485984625530336070760777065299718092864627873865376376509279507340741482644776163556537931959674255132436008177786565833855138030995021519937081415551692816336492829312366683846230833011513585836617997327726995095145936811535987997566612068240444475021855385919590645910262101277499772310756584737834810260176542704704519631859124142768261962244894676201513811006081207676637843846242733810322751395091483278626428686864375076807490807800916306310810390011185470404895314919099610754648127761902393803084843538449120)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [36749175161640532420125,19797533476369583633666135802914334,2436561008569273250905637692963,93912587281875808247032242548783813469226155681343,3070215825937757376390993585729,696982703330590918345087158075689385371203,304677643065920479614215748,2149287585451821041273694201414,37339579102378276824655,2525689065358411654156267824720,31879811257309774587473,6302277235223362233822976196103737565074772785607608673874,302267762221753456221333075,305890554319074137398355540,284125610047548080298370647,280504588657459513487664728,769311086250861218903832446538339925905615654875342425,3070233959382329738054484141658,2505892905800091855576773011035,2505867515848834523959157991007,2109703731620454446423601915490,422944893783671105808568784527410049597493207148124262087792043619,9817854985674709519345596144854628,30507259758094297359845538634442341,33507134947786305012396238086383206,51629113482057140352218518462914191782196040821906222251026023,164842852066229718428332432609404692072,45610204528712211649394879209508449475014058304538362914508819091785295465,70157788241512612778945712318881369633724371543658,2608821130959542848554302070711575523752540740349526084114051207344470751494055531,301056917940763960295827053,276875892503018385898579566,3070244840157428127490381031024,2486041130340668893880459798129,127614163670260012812925787771260085874,1377619888780327749116352601582060596897397,691536856231860154286297341609638661760631,886044141191504171155463084429327569190425898286392952,2080014540567569833150925644613477519566457,15254214270175963456093280316827260,137389718092242484092017103567390354824718275880574,10304662544862787635142154567591552,3070159005391055660314035791489,14929656102436279525083733486216836,2515792797565920545211183801989,927948316984571254773855734492373895525141450774947462,310731276192857165054092935,70154933403088011342647488109593751670482595784349,3801447146244122271,2505894113692605609086530791072,84575241884386138639855696992425690012784971163094594630756004,3783299521305122719464814519974,31731660751601301825193,305895129976396709213677226,10385851610444499336897261821273771,30505942512520507678364206554195629,1361286997753602308588195939857310089750192,1901694739825503257912902952626,232140471170105378160518835,1274162083182286819300072355935505721861812,15416433952269241792575319038174902,156867484329234935945426469988495009466,33945864616762796943037,344690773189881388975533211556515920263201024748567233795203261657869158491858,2074532135238013395104505777980564008085206,769331182478248341819702360533691923891513850370238190,276872350151616307126085360,3723869935610197326985517901553,36750364191117461694196,20040922390404477859130102515771134,232140471296223759107630847,1328619227943772016987679524007113486771968,127613189896675646419822737164685420290,282920816586847323932337924,24015472386006087626070777938880263,253907698650631608804507435111357589257,2387028900330870629520073467659,301056327482821820817909527,769333742157782227170703204807777353966107877222131562,20852783281244970367321761856366444,127614975214273273462069341113122269037,2831169084378943186208724416716512738006506023800126951814969147543335827770484600,769333742157978236460270991805595717407652916273391602,6302361057092321861169102153842968515833712398288015894524,17282514677053410013820765561759741,8564166801396739078844201721422237686587238398,9367187478373854875116600781266553029827822474058249218047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9879713732550355417871105845814515546038707146864986001804062264012728204016513128017001617237083883270853327544489415523242555903552179433937396163224922689675908481806193444725542069929907289149555470629238439459131298678920017090937767836061300117571731677756457836170013861446077336248747481662519336753039163578560960014408478321931234884388585667353863896788921533543380352528225447201922959845935977131260762185997926805037273307609807931002713528226442389663122627994274938159938273217896864334645145620151654850082208141859736256793577840113267933655396777135975543555332510101888028516614682258817839687343504573117762304218674367632127417887236711900910079092466778009960090509013462768068802080187748479404137700363677999488192978379698270887437845746914593388792340414397580528803796301885869486081347367402957205374389177675999909792615487915275027706630163782369883803628728744288263811750956109305186220422861670659348459267736902396858852537755373750052209941557064466294183291573336110573757810019349345301406600210557250853065741400792771694052459695076916841453442596714326878972233084946378615626000445785461243217149483145998185003624989683478627168999949889857343300567953405648744936661958522486973555825603483018880315320608723269894710259980658772414830137214492077774237913377065262770844829473806021548559691139608994772452960314357612346759880524363968271889938563176367128896616347031066194383876677374369485774310920830250713244675670588700078874264738197832136036262450679459148369293365312927192752838563909411084988299995810848573833388006266523373203026186804307958276368891064924176299770641138546612835064339919718922278046266276447334470121037634918548386684826814520172987471376099739710928670426220780343285770852347378127749616246277248340761396189515935508660261245920149489462335926734256619760903672069203868559954606526851724981168506872936690263358407578553841822193494245210061928690297713198989205962940834463547121737056588734660898335961158768178382524915367573983949834514979830419892737750371600209143612431650263302892983920458953573950107142999376977220793249657496282927504400650667055499481307819249545326377384998990658329262210426103695745352306097904039561071268575835333304952321216878089105905325966694116912599953428260786002084908816786204905185819783757362616286069212949206646625541258775798577106214060340118637473372308597257836809482659918966681243013125417472993864002151045401198668441679187019315651637324775397203601235483178649827686467920196446094914442199789213825090921036268428535329796138802353460460733435432209492273005268176505107178664976386521458869369746308722667921428776636324021160022875769732003394280450914670318520574213986044548177337438210883977031619658529773713494438838931442265390775279393174769782217273558142307425015680107270288015729762511885110256550295131491114427496702290070224762375360802519579321678084830562657077929106377503927958744697213365929081224760551959197589324751448436933435112144780015179866688818811239451809762670626255915831781170622495464944298196949875486865577970329364622253181908858215812176647820937182503571701987156685618276005036427964)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28382569432401035060201491593319560041624887871311647019213568158492043298,93912810321994900777673731055636884029065902991445,2588363884236639939532600448763585185827443867781717259747497702205538,34536232493511633545315,160191040858812998741939433396422191212,232140471224124361615485038,769333374329263700017251413397252773103431508531914964,10884075913310933051335554579268729427111323866,291386101481450489127512284,305895277352188717333227742,15578752659892632746753076316088544,305892768649011490688346338,305893211515041631793326307,2317690958323325861345359833316,2268163682245922360590442965221,1065633463234273643274803904032114844185176068890110182,10127305266277558855310721338653753155912875760512635218163,162184396074659886977672723665241778421,127611080407234622579482164292705462519,8564166795415375366992430854145365789535316216,301056475002731210129549562,18580796878912343854659841780230395,31436620992189586909436,1125496570611650429681560773026423375539460013047949566,308312538623541226846038273,232140618005263095088589062,36159077547030301649159,18580588895314337353836856132774152,276875449727126210991499529,422944692989975357203826805913052158789681383317252405541339441482,165507466272100938962866300661276879186,232516304018746416304742611744603111411319867534972853617296111533817420818782,1399393304963109569769270749497420768651684,18580588900150483408207333042432422,301056917940715560309369255,3464762923970449115845454492006413656298223279609267897778479827921357,24849212331798897208418521006106304753167812156096410268953100892811733477,15603756770494092785678915709173912628291315847510640626388763972005329059058040482294,3464749758527233199467460887733828518638317233724572460410622403389951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10689660791239684499197173382520009835723553625582347463967329918515008028578902894397161116028552597594129847137361183649114019998727534658555806053564916823758182192643557506551034599654778731672769184703748714243701707051945920210839436650539372883168957384840542190361761130202199487453753310957002525777310192796317522787846146022855664098841656599436810467577033452141758373328609032714135445214136211409092838230777702702345236906581508260252195577399765743498380400615456816935340596845046154166630060404057271279415710043450988333153853784624885718608058361738850712028053430768254139812761642713301437888395440475300408239927511403874890243796035669414163092565654685214689955579806703820548582392552225568729602103942556640416713720201394569260970214907510318168493272482745603173233964709875232698773170064378286777343836726856960361275785282420263913010367563795652395923306323712142562519929011900433764155663995517855596579309736785526023078404727973075175755192963813507524713359081725568037776238776993060714515537312809515469153074781620493552520972395441410864328454434098434574650789928535241521088320432660624915915938069581420465492742065225606924804169119618936082376036867512494039851021186130921459238005653258307013881980544181102087430527239884843472662417112283285217460470122690290814549467599084432264192354074740147018702989779681879617739746658522260051765656887895398718026133643957181766385738647756037855395164256000046455476606069285085026287569181906782544273120531572617529370226072841240570923525724036893063731775691291029490492036689041326392240703806592530567869303120507173401989494781743153738469485414094052216238489815043736820068023472809966634186821738476105149660621728627042418079052239091301782948748375172450557666232223725801141449847273826889055925288138524519160015362634161781045124461002287536316038798924895334743213817751846317618728838092495951321449878146530179589497990177301881565160197930051204465505347740938258156190966299749062548860714156608635085705284118767580486150631735810282956331022100925441646147605027210959842353490296516951095737429640078730424739675877381344888284164083855126874160969920235611748932552658349415739326666173710353038585338014987365038315459796410262920056987526057223123399872958305984562417624412429095695262634974962935667687298461782611865955011285457455966370667633068068239800729464052069003575632351656814488250938616796302459626659131175968852765813810743813058070997810545226688892802851943515945368398941810519167393514827732287990218262840558558943519372610062653768766626009967926938797840934976677733338445521167989987116319615521652931732349616807698215335348134433253618098192811873212494051869101729989623680581697829586731446988334790894693646582773639432426615056612288452296391126861687967618636853719182533537223237511547168184631481476495655486146324275535333413722788727963490434348896190762788)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [152214456177241998339687957629686000172,93911694985281174444107677638794862777614294362840,152214456147506048331223300772145933032,93911695099621366641526141025980346102929534790577,3464769505385169384738226103823417774988165146910672013886200009239551]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13526543093946367654842326824163995123608279245044645403242522466371023454385454321986754718235280476411245917183220833740747985655098399997427275930319687700887636645588286989272521353693045776936566303920871156685548130824222038100669789666771903834357308301547167136321238565609969101422469792330281696801434077606671806991883756005362013960379109020670202282866964419139955971573682529061476117753217030546389112523989220279981585952727503511103099626277753495371309488701598667323385996469225168317597329908475545350235058313574330691293074177716190965819209968097969703727637438699409521415592104371873725907728227592748081321729477663595983298390613428167658059237713005214125805038530247501793412171962795341258672556408689409053011722517494025335444290702523371829004307100262886935925205168353126125204985400086098010579813886722674672094981056113204998307325310750381979886223603687928993020752396071776244094665903725945635956066312598962176180157075483912545925204929638077603784536840596077786588358452994657316442697126740427620028354810396414124345342889887641114451808679279186870783486168133669008529490199492786744371806119373373452044606162256298237791031598761164104778725461699452963634939215859733320266978310406950514646301681386365274619171158986922170006901797766232706688070361648368705905801707621963473852820806907556926017627473321925742575144389182243850904843769735741386331983286158424378242459858397720268667605551287595040404132581525401962634755571645929145193817528116597321973590368900445700817378946193611395098898928722492097850809834511713455617295374789948777104514507759930949559330683523303513903282866920747895713293279627373035863815890033670833155050366456482674693805324876010041529913363564593948221079609350277183995000244660457468239744401171153420853577779008298130940056194427272661020561786329749467202497599769004672983684471687626789248558628292320661504507665841132810562385783265264347499702641443926442238359841984476707952671979724984314094069432334582038862978260065978909333145427668766666861237672761394107378902668354224290759260098093191826783221522519152664360844267077347045566798489197679482491983539605674146862477374835667551596232054034106642577716921862924287761992623279425445885250742628346430006264541123372496184588174751201062034588351352767965585602551043733497284845678629045689874841721545908521356957952106722158700079702384233132857721360077926260358265728631636017797809885276013944230825272368765581650079697719017856768588634544218587203910140139843154117587359770342487877246907759568408840458176738250374422715875027958795452260682382580502404004975570925159989667611043997306350205477565317150262256217623089012712127040381994942773096736548433750663585335037)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [252568897931919159744657111825641810949,295013469470373315278417155,10750244246118282175332815999264336001076571490,162185370066125327062785836501350493542,51627593060902776968644678902879091797659378404521318873869744,295005499576070600296902066,8564498919646283382766630910420094710625775027,1399393304963109569769271488193314652728830,18580588900150483408231524714163711]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 286129082825091425621651660904085626114251647517460724401722622290632565630311072399671178842976408516911740473154948983694228721193586778367586989639820445633964655580944148320562405246694904910715594564697289764250045352346923633817149861406629328590039946179991252700504323290014793283664944213996859502591258938845045455363492721589401810365214661180490444025403299568652024348512315793540027222524184706722463306645941597281873876703770315028915235805835192409334392517509786476733593918644687119760326758541705700212662021055064995090936891160364671522815589520341464400919142389645822296387559877753796251192949653309194900183033785803244912821861194346184615249349206507176005127412726399190787679023823439495337588132107664282895330824445277210769420608403007105063064278937546711048205810292698412830712225486262318532741603922025045292393129271706428607205941478274081085093934815997025882401933975555945029618621319379919250126296152891635349721509974932880543596235267110153758621254279030594898340446664819419271267014929641070111584602214473198159167566117923112490924064343739233121150627998096365273030721294033450790115914156753995334003862909864282925680335605471036104697959656754216766020429231524735902803764797113749146228200462681506377763724172565003433914935701794945172641391386236782796558968552672729276424309045434091897049562501188660995168308685454778386483815951041356300562148951384747467592862287666030826059070244617065130216826550294304078469850679694812509048181453400064943726621756288405820047812156118379496905886485563759858905872912429799801115836461067304864869083719197347772301443393969500448375560207984157883566966450168619325803165488330025003716833846428820816542611261070102639958825448856696069465881570932025511480133321169577617244595877317692925460019038025298419169909701908778347677152360859954364567415229369055359518284255608843116361811787292978502374420420893563110839358972455142390905296979659651134380153683699474822334057505668775639970956286763066297453218024285505296814280993228883602575582900993222795090562748902365046773677248049244418397490514429502527058894980211316107913667712081075115436458911008244313194952087895365198594158902044050299414742139035710149922565601742066985082884047259326755210352404720101927976309256391455543202654256806956991685376703821453924852287879415649609330185583940510586819046879480190850483933750208287794607451067479101931107157069158799923075388452870351960125117872500943678759318960839510411665012112674940933255158934379278442135223658724645098968426541634639103024397606358824366287011970956070781711830231216633693246756783862245283412456043848305017277716716339785699099722415079951293957893291393305468979055313640685037560953747848579711382908892240016)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28337477783860356853249,3070233958939589835101693488653,1399368713433881232144430962584424155491854,20528155833606477321852210735230481,3783299521304600310704133352981,270832296386564773354941981,307103760558005563345088030,15879981794533921498215212696322271226161671716,30505942512520507390133830403010086,1383056428280954676523677755275740563910190,19797533467904150984931189452058214,32026826679974988852839,769331914477908736394953066624055419073453001851317904,3525793483219644803374728195729,6302196416374757927992054449950893936719062819033622818454,310731275904626793197350551,11463938844615208295879941566941581382916550304,257532193476997654453530273,281713513864487812422708898,17850630121091625162952507038215843,10385792145795528820441601459138212,10385792183277394244725372342644389,2268138293475400806665931468457,2268172147087842946219788742316,93912810349254044712539207582256563205627813605037,156864482255270291719955710545294143164,25475914766627096899858909533482685,127621141819551010027527781891325308609,4543804501660824354739020026654413,680643163324260101222610276660983555010255,1257898209957602933970867891922,315962388212480461368368790680750067383738548601570707459157929683,3763492480381408793662777601749,282921259470834682499706582,37340732067866298298071,2074510197863727163606793187401420067811036,3070196483124643542324197961437,310731571484877536777744094,307095495732091390424755937,7258668192626832880002513363009606305549886447183622614756,18580866228943609487494532235800293,696981374021673524558879597248357961182952,2466208698727557532165757873897,18986445070986262760897520392875757,1328611914187622227916126225173267619393265,127621060630487845281949458699862290165,5149859979299957621708939857226951754857280222965955490529710847897343,302259497323739918826581760,19797533475160214785946788879675137,310731571556935130815672066,232139881108383221213966083,301056917940715560309370628,308311357635548745169907461,1399409255699058988759745595182140643127047,310731571556935130815672072,310731571052531972550176521,305893211082638871486279434,310731276336972357424918284,310730685608816434491698958,232139881108455801866956559,156199868277198174367297362387844214544,2327604146206774641489642270481,156864482255283591526852558208940519186,18256070309009600186567950853353235,1361285670310458566373899392167567995318036,20528215261982212869516766518193941,136261448320602887649570755840344207126,310731275309975716229033751,286547593829342485469867802,20690385396244133148085247079231263,1328618560327601152495490744129404183916322,769311086206259728508069432926226191201892304510299939,6302367043403965054291638508577448934417032433816822918948,281713514260855157166190374,51627593042942016946110905401456348967158057507663207507472172,18824344281914887105900260024659764,305894244352561382026784599,2505867511863815371085806841693,93912765725973613116390798607636074343036200726367,19148862833158561516775692134526817,1399410584927054773675914457647871687962466,305893210848275765781344099,162184964378319172034213272031303053158,11062498208452303404258849969035896047967547239,1285060426521840920852445484724933495893865,1328619228187190665770298213200332681391978,17282514677053409887695786739117931,156199868257376623824450305296642223980,1328611916459499692742634096122130757988207,2773092081736095763897082097521,7602063926837115376914396289235116449759518863597299871607,2069063686151285674116052659822456345735036,10884010579096484231150570349249894295028117376,1045472393704661953548202597488146803339141,3109858921414632362676747087750,5122906593759272406956429611017176959865499710190178484893423737483146,422945295886115807336354286387726231787476941821991495092319596471,6106198637265636233793613403755928696688076726615544967112,32690027588623704279535696103906650818015659342800267549274855565156298697,93912587015087786359739545011370256264284121378770,89893234750010361666028666680383597734814069829589,7258473613045596479436136833826240030216261693282859495382,575683305448783976540015865010019417213519131558315330655665679910851423395926343129529540900583541354480,280461796551356389952898194135849346159688275398275634739424444490664047620094,260550754910916874502762689139193425919]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19314961420768527017176046327319517563447773535804178803301081058696277637476131969874921592794064149190624357909326370712519082389296161627046158199186375848746974495651499504782285716693172871254008713377857564139928915385780566099204389612175440950804453198143567229432316444342774917371136183085828024057395740795244938372837022138028621003178890841947969285111707243496241410693584211794668915067098535535638562676504981159579014236979614466786388442175529861649428389720238711359306859855026284920157737540479440520308377852301586318927618056566446800257314134322793496952216842182124478558634005056831658774408032417708193167993353018865032427837563438743677667557519684739093495704364770563470077673012281622644978560690746142369405641103960987541236310398229909452489493172551357152993427081420197266073249059624143204677475981674087671973853125180128370777104243761148152695181254549339870948043509269106219028862289830003543472983373467994361479691641016584531854644718400885165811939337057698443003831318895643211444135542205660062877821457343862918530343043915069649378213077922974526211077712199566763027842749854409815984608449906114006497598833333454047569397274836850909343186494303095240053958998713652942991853996473467686316490477206522766550617929635140683916062344975615783799286101205573653572460788575542164022833547266597202961394185515852050260724342959930720747525044309491263417104150066346854456452188791699569714817619084155408086031547459261665525117063342619113442685103079977296034115102863295311490869407177908820960532971283204881520657349140414749246290434775116467821104855428323200690262100702624441742307089961565037975339221088324112430602877705698009887610473697586791298840884670133292567281429687067772694660901503094546912874193849154880672733230424749306674898090056812032626404567907032099939000738563030392369265346041493736653500389938116960677892044707721250425309479253996912498146228742976214787786230661108026606703355520868408641591821333854400184277574822973467408806363771544493356526545776492370102996551373161807314540343042707589822192682247337437738025869997335130221292022615304977552561531243726665208071643420339632069760696141322626243237143200669301669469608586370121546629896714945093612738195767956610456417674148851043824010006081416741612861840817600930749313117508878361252810566584938288110701436029350601007432216519995237043808806506151762594655625258045139283658433369456280180696394617553006922891814606556288437155492293801299499850442275390953185229386397845838028082502082623038269847704510113065402112172606774783150186001081052265182279195501124067885983147902261327399516643227396308928583608831731594225319481208440630253929742085881042400590617019273397338692270941673751639179098849175912346172993137619715885043122356705781713168018201439507282264865200109401588223239337025502603622540436914096865217441346638171757574753413936985551269628299637084096019266679660679558894096678982418911874197302143837090729207807555786357731132161710337822464716749641642495537487649815467572048254576157706078612480079809394743924936639011900867478710433675436119874535044298870914961533203761367446238219790320023058398935537011998489067048710008760709040518930224623890665225833355152160715539640518797082136388364205722050533854)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93912587216541593798212035796508704483657999397102,127621141819551010027509763091548090607,310730685014191750097416513,51628990864454938693946088626941780015293788685513661126291785,1047160336979154148580499804998405382231849594971482851710264912034245038478721399452083204567,575682483327231679659675523004068155616016840506607092114835563086483291145778262839131616764515819762152,300474571181167408998751836178194415089012560966372957308381390469500244965393143626862746297873948264135828012052991]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 361968810937846298737338422299111143672202442435610020478303253750253932274806313048620492837588035261423034274342216060666351201148359014332508967427105587644395465121585517749596978819970378429539392268550057640198717197568389207496184699226869799891926964458813672796113774945558219891045258953814180016811259337677032823057274153823504314495715259114884755166583699884255910940886349358952722442774696089300028517311032471812416694723296604680529345835354208204063778008197164662549518220363187246593249913510077531671439448138211150876090848119195783350840569202858087963552325202586415420942713051011640126335520711147652400777850739266363925490294462161055871654888104921503838666177740243933408716899725846143703729277446515474983805542919442079127525391077855487988919925640377653108552734931846921516198817930458404310801154812700720658152155708526304944656577239642667011669439169884026683659422717950355782091070393117798087113085409887931951474635928770443015224850347825328956555040361022294030022884462802067980294486436589696844785992962996244462533343594295087380680799594571676579688262287367068068928590968123258822554395787517863974155689973941350116756353812827326867106675773315571085797311867115509445547879552361635506105511704623188639406853111846108083235829855018012421614508378724692613171149410309307635941247892026645918422289674199691093466737640171286041744826808701006427422789290267865621631868510125484093920954305878964479101903945777542225691966828903678708755235853743917270220210076552631947809900170727022490386891993369621848277410057710536381151446847399496519860310392910290589699318323097002165091130718679010536147127651160833294435550394588089663949353240159655161807176654109906387106403671773225075658893493859932905487611559673350762089128411236585686332785631135936721620796080270431759778853643454937549598889650663364239728394307759741319725177811853468486659951640140757761132663757175170402584532439981061281110065942493513665656995588194551950742315662695807392250259195355735513751406395960397002487894969120551808177286353336847368760854073057611547140652327909374899239304193806212243305969613115165780589419474299318862535626499526620105303446132506826133524111695127525843863041186420275217693281086754291275710986752427911060293114550312752594283572264152788036304945428908505444635636603607301706078281403650858454185604406767173535231371009253419557863421164022545756156116227565442612022860567888450065654021907365567510581932434579923915111662588864206101300433917668764491161651735778670143433685526759486557361951550564535109068189366284551045915169917112773445386342133559639088742917964217209578816234316512412473023415240679120217572588079380289554592733863506519466742640)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170826000640022878287109349068361740939,1053660842133491104067797110923852409497521989729923724,430395450176852902573912719,20527828972701275448779930832220817,33507808469375222360948313726890644,168166490329621388378151885226412880536,45200453894043723525482106853141207348980047735728656205460125,757351985244611233916434112705420677760586368394736340,93910044675689308600133045820154456820809838408409,2109704938627686523795890647771,89161770214931117896584456280180905394416595120979,19148496360589511482949284469814104,516727000503669520513061166924811902992091882564977706860347896669,93910044675689310060506200937374103531893187457976,15578752650218717000179880994157497,19797533475160214785915977588945851,33650320221073265669054,11463960622687096894044450420745628708739789780,6302196416374758009661154091731428944722900129919744127958,17282514684307407851529116254745567,93910044675689308762431986306029244342826962301924,28383324360275062248730525001070752805616021940552318812958862940757603325,11151712106863084403964719455116294344109208575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 340732419976605046913741299430462747165464529894153683765804344364334622095829770050438611414058946680424366111042910179354450805026939788745368454328530020214529103910053406742052056960818688656005508821929685681484156371251028292775846112277354431902644504295283081892325684532156927006922719694136442480307937944703391456877018927028748685508273709707219900693133929051698728521408509805758915097298782437363579723751557526196487862581240060694987513988273074990847017583952044388077656405984793023019119602590448535692745006485692173363125260094610707407392321022101370589982691153208738201782513366563269447222248182508666660657207739628842363563338292287018540593551173066495036654750738307593984025675990220244907624113975331720872454149127339093413270968449694899047502265559486701505933860350245627408690640868272644144912047062635793158207880313779486897909850290278101129025204130256627876019048100483820256508689004107509008537356059932620532389047927590939192671792282296788449263689115344853423318400438647809029708179647495036397616084820115565746397189934891611068384609265376574682251841317333944438211666728715066275951236468972751172129446989711358881350972746401136831310985822538044807883198038706650360882934224993365966468121148365409259728727151600705627403925969445255725577943614046961783407471965718112129622896128801654015259616483724036217515072389025195866585896843935699868105628953977842179145587056052082153150409381158492814371525107906064918078202762938834017469686558773435832963199543059753359269348854763384941286883436222247014427708824673107720666788513270967793629534575441688834970188282329291103131863624500523501689150844237274720175415781681485567688516907106751632039765255433640689479192496217503013473731477498283896697789026573659059144647904297196476665292134914675233084978463657530763436987423221289812801454582391267839935954143734943273466944926635917477638101831255457042710533916836766598497750689625859029530988101920491496558784868207204026079489360415075242928655713114830576189149606215327332395467488270531021393278690148878693714052612051013166693543204080456657774311402164099636109612940776401726275845260804818831224120912264454265452566386963318198074681583482456374341213677563469523480426976583179053696200525068734600053215347694040007670391495873106452591541062593804973394814472882910661930328087838794155579157457243406691134470210622238867219692252078084339971870765717669940213049330463355555077991016202377818380743515328715182637112412473167503036926800930584446618243392671507156548526696874164958190630125493820556796102690429117626450653610544355584364412282056013041876304694119722592830438384580573808612191793636626600847996934980876025883435872483618216965754434286610744503595567287210321730436282347534115228169796586357851177754063488225536334747405435836)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1399368713839539356752884579246527831389237,156867727846904409283745786709583869004,8729669328988471099464954936125679498943789094279039825031,5082372880000103382303767069432650198364144395546729822995508771468497,6302196416374757927992054206571893095168990792813053785530,11463960647278220464257468431040111576039601595,28383054727896290751629815686356096841692818220110227493299548794459043272,46383200119552754793536681646893341006329510161490285403016456803177510383,10480733557315058517736226715859331163540339900234277528717924749147153981398991591205104350705151]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 48593434053599564365726407685848612934226704280979263014751960241605789608760228888591653211885949395140655119639927460779557010939754187203938433918810549344015458737576509053101542487422321295506062664238450408819414862572735253186390545612775722879459602920789782226593107448945086945132652844051705180051967552434275768130234222467921286173003113025031974167740979823950228773353434797842449285163805625797649059856329859185365427855450344675700230390083911328805935874558983400996901265751697414606945938426808516726749508575096248317881252560197540299827492471788809019538987424235746675447574398455869857036541779590124120415457380374090828663865539663363771457956347805549708573929728579177760106034981643664198518241029879461377459647424535972035945578721372877062549091430273232773184365180509677573284102180454149652818736376459683569681069914712762730259897071110574729012040012895056484410736766232383874093796225905874379535638453712164038691714610002027682026814852697241051307301613715755530735616096701692377919219964784047689258058009474822006086224939188224442886798034036187351662842048976444027618381322949793789386096522792820374741637034020348983885947578730840056882603492645099067207684339378375568007459216420387712991085706211081302797151867249447082614038861267624682992096069108303216160248115260923630359454041720972031696924415286336633780080590823672950126776811899895690718851397659249300448295290290825770680428767425055212442714389358899652733007855440503335051407214226294055430110374933325267273513611946061989367702657703676446721664340847690767453602989629300410436342057698050683670684129567985064709024181204971990142472033804656230457046417836447750242539031923542698721012178613918573306028603914694386233812697017778052349769697528031170579954797725189659265678473514830980482865103713114462874602720077223883052213068044945443176431659772408567526439583933896650701391213152003326205393110915376024313158661581377901721707563872090491773074807202681640970479430398713474548635339448195637359583587198426096294451443037172133646344723675189840602511402509134233139774827203315226797581389492819379807366264950729623822136062368568600632379509019353390655242420176638963132097422834143819196986286296086832100218787280889628526519520418283331538882859933193589043325015280783418174392719770064849610124706604707098432785229997176040389030395206585347498051936900628666678464579279707071244470303871946097809073996544936953725249710155311110060800946827132431799700771262814282573150220462150601235041093579654580350072218316205237954390367131448097200818874662622758068360087741586615889975418798259878791403633817272982568805684622375524739552704434700592433368579711660154286687392154819733703941747364398240298929634267372243652360)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [170821376151596830390975695501082801988,170821376151596830095161257576879142725,691536856150770093680450711038124427523916,769321317877414244318967436840425611315823469726578511,20642279942563439893422251339915189292787527627065280872402862446133256338763294521185,51627593060902777102454607241141018470308696798175720113485667,1901701996184650253465426474858,170821376151596830095017036829512644462,1399368713433881252696760750316220904159087,6302355072973867842458200343472300302322166307238586922869,18580588900150483408262311039743862,15578742752743179749556940657014647,20528066682576998395573255190624120,162184071556105019181972056551126873977,15578742739443815034053726894962555,33832327020622881808973414771341180,83086567591551385888401228096664123261,138857821098603289968144666383566168409527200397182,9367382056858295949102267210582553775551118174491451373440,9367382056858295949102267291761711000655268883084340410241,310727143239333995910018948,310731275310006506849580934,93910044702912564515135269165513922797434156922760,769330085950585150003556398145294808880830533753681801,1241496306889634532513819874398901175203723,11463628500450355053677605402671126046613747596,11463628500450355053695746373533101779397687181,11463628500450355053695746373533101781545170830,11463628500450355053677605402526980066306144143,11463628500450355053677605402671134844854253456,11463628500450355053695746374091609710406186897,11463628500450355053695746373533101782618912658,11463628500450355053695746374127647303518173075,11463628500450355053677609977481639933397153684,41634798632960846907775570148711809508161466075757556075850020522866915221,9367382056858295949102267291761711000654980652708188698518,7601947193780791984273450705039547744382749007230377703319,280466656256992681067700239443371101366857192545094431023632229908450481059736,7601947193780791984273450217786345863805433557883107981209,1143479254987584954724397852853105392174103372269664154,7601947193780791984273450705039547744825488890391421564827,51627593042942016856750033588595495683696632290715599572350876,51627593042942016856750037576279601880687579694810795325831069,927972069553319334017755153538371412366064184854362014,51627593042942016856744589071049546656882977933177955807967135,927972069553319334017755153538371412366064184854263713,9367382056858295949102267291761714627432493539791241263010,51627593042942016856750033588920281672298391854806280417458083,7601947193780791984273450218014129249771044518449011537828,51627593042942016856750033588595495683696632362784188726556581,82964478731286747732770876761933842508902538331511772859905958,1904751848522691022656737744486399646805861050987306725546943641559440108115081127,19064343226956976066649236214556744728795943341963654464423087546666891085348361811880,6302196416374757917073105885654854477488673019389452793769,7601947193780791984273450948428462989088255835527466039210,15578742745488444150077499603564474,17282514684307407527166564025907133,15578752663519410403676157642160062,2638487423531703254092467794489101006424514969691203946541009803069427536735844299,93910892158456021183668268189226654060834966517713,343792442761597851122336403083339970762735649102129639229444149286152648832983,85080409416856818012370565215232899038,3464730005843460000847621595852744460176399486462451377931669671819260,1285060426521563579962976002101728868579327]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8703375983405043217516651844041299561023514023537575163598804996401649954529493545221944448340455576648387992172739271707817861882898706278948898031516713661709067110623360495387566988492331013138416138260148776245925128491679630658492998120409993729200554368397206025014092139281790811962303995704214471145808737381159949474212999016571145781041038440884700763083309480647417114617376664687793572250884663656228637252791334146038542091546639535656160625577419766575749879253056224972578400156978871101839232444513081810774993654213286566072020859632935210630870873538870649229736905105651964587351539957745658744481372116958397279819527926087444726195521219511734411471526203732181099480199491879918115716719379598679135352397687172908034041528632956766641122819788217347129102620669632169442184586333441624314787963080461021170521959110810447097291363008568656898054629524476463785302606400968964929046642951342364040915958440675956603765502474724138634613867186354228155103467074776789698886059110082015599367864480095946369067152400349203731846096718300410976420984979362553065429433850897947964330366305070272638752130159285316410261725346954402158050596437773959907902590753705345202537530248904809959939108396034417374831618252593194993296848075079407551687469603748744362972303196070778918621348882553927288141027940181228011549599468892354666711979581531581371068529459906581292840313414584142593676577611633915515789487574997990939845365796032533631548242311915310587744162738870118435209395985037385357724867023383519376612700691793317142385411944571783800825070893653025592294530075805718892063377916478224385027377628086701781215615096917042513079846708663221827049541998525668691763628633900595061436556108791445230558158598431388043610348876791325622537048431104280614350248981347215415868065994509651589707225418701653508328499903172402822678727068436366205852899116755294821854245028854112089182221766955238273007088881146718544175140060938223444648387622760824906972503759600001293254635980955585182879506566156378362360986130998863476978318677898098763483524567981968814569437661679956384495234520087191954748863505012548776134823734860197251875431218136336161319501741857487672029138346889521567652874407405702993351238058106433240161052225327229515893107973714806501335988553722600050307593836636040866533183908447018346323607807959449027207190036066607853975931978765584107016923791351497315862359954917711309443488731431768316993668091732018644955911675349362890388103094343105843844513411072907743068284653291897494341821709504080627531471241946362417259023057406958466876458494417435313935291125777927889642219866059563624031629065003796491220635250119594616661769413193053891994533485045646032850573595774810709071136126269246620074129874015763186568117415261081655721179809744094715108558837592824761508428294885625502238934245144003529808479406814066401457308264879376613121680907392131202439077915047308879676846513492101712889934944633807148880365302083402872808629733616687412912335452149611911288008861111619103456153812)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93910044675689308599885475955187640889348273256568,6302364036728561962095442065540735867313760625449824467084,6302295194155481755958035082804692570850201252997497141417,170821376151596830095269343967936035252,1399390646507117999937524941883300744837610,137392617537605324666200066396255708444756429552122,51628966188878552671707028310045300728742259397438351112190460,3464761270430049103762423655309917494319015875761648689999929121487359]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 577170570008194133483179933462453678563063384614878803236947960812799174413328455057761633603065042026525194652153702785185057249340493486696964322401692359384223064323119832840490497458165235533996275987501946348524324246043726753108678682688146020756204607263371071957826050776380132791797569698595734169400155381866171194105809896584817597260389155490314780343945725638046266603834758830865101697085297757971432827360694924002474047696824092085394322414053470221396568121223478738910877553650218702920906294098886632945812658230871947647074491167586091566667644890198109700288757491130270971950523334242838176348133128638010046867783333950071067534136811142309686358911149488735673989646870298566036295361778294241038317546314369236875100096241386917867178071850906542895803312600811307869147161199007616991940085666928418514640184931191077596455069894618620726185277960022869149096711945201784721637143199972421543949586472239882279346240760399316491003197421762532301749761891059723403224057495730478285017691556030953425082930826947295027736073745237994340591532374387398883193652010153603198021333273657303638179349746757836697200256218377570920617645880789090795883073750146833052182490220940136635474378007753716414507059560406372120675413719606569686519769912728780976272938752639783473315724878089350289712947090228554136517471349124336018913554620386085084161202990900243303292334246968674931065571500276876970371563207257239841805381926417438912543461133086905723539374617794002103005322764464322919033153416694047971868343630038351233960146102820464068821716597745205859178482786378249737252811533144955271910003436092032386948865674968373421047499160841456647118402006890316567511435462229457498253128850143871470063315925840279161264129403271119744263301665947905935568961215612581418003544185110087868668059755053730275491708846868031167097374822841797031341513082023503810696249623925924169540942819553348395644738114074712065573985577101042843970668180738841501247522176341028716979971119310644341336930778042546224897480513016230222820331720035173213643709311861027132578859212809836391126914084870939857420705069381481886784619976610225210653803793255656202510776699657509336702303622759807406781362412636460299699818120371978984791609598763853845978536539792081590006237294298326723340011993505834666031545532939667526515722649326481675449677984470263662342286241867891655229803406314823575458023430723120522297737514174442449168885419404198327260983543059972966712193438841003571389033657076469926819240368983822613273789726395907883390943111522746980605836500447030061716188664964009236799718629606501219848384105509107640195576481843152519071860356703925531801531583739000366145830684181203345035292012187477333951153577070173812453280724572543117164820)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [20852218768505472423708134378617538]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 195 s21 14848 (Replay.Compact.unpack 195 14848 57308959644229168551979219608554549591244554783450094643396802473956207942596703147153226964634446331534073291902773952089742598103907466173413474916116709896945690554944406999526856292704742991594670878458069606452470789624648415382683521966514263878166371756324561056559944828538772994515270167268425215114166429566634112302572277616352081570622349182411154675123931092803634180443699803945475152315535687841145586186166569616761531185802692551014360283371230245130806728679008096826195541887552909997422309212046187547124324250637635959694632096743860522595596155107768727320195064956110772787623088981341731780835420360332427911723836676652883291691899121812173181990493078194891046617461992144788700001815547398394181969120134651290495472918669124499422539285920051237275702614465170167262921690255629891159574224583099601168461728581040782339817379259240196668733566604233465601658933410240967942128493367342838151837257652928293281751884655114414372899549861204004332091687491849196175283304613665613627335705552422396830984321328464663944905484)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853428266726190379508192276893724015489054846549249449000960 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15042
  rw [show get s22 15042 = 231584178474632390853428266726190379508192276893724015489054846549249449000960 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853428266726190379508192276893724015489054846549249449000960 : Nat).testBit i → i=41 ∨ i=64 ∨ i=112 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853428266726190379508192276893724015489054846549249449000960 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853428266726190379508192276893724015489054846549249449000960 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853428266726190379508192276893724015489054846549249449000960 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=112 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
