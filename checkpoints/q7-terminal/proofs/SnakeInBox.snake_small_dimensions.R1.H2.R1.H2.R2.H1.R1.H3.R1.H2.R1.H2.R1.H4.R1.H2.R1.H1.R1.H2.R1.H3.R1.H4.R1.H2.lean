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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432581) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (.fork (leaf 1171471) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44531361882121) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 97316510998665)) (.fork (leaf 114908697043081) (leaf 114910844559497))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 15944596496389))) (.fork (.fork (leaf 46730922074117) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 30238247673875) (leaf 47830433718291)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823)))) (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119309428072601))))) (.fork (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 50029859676187)))))) (.fork (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50029859659795))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (.fork (leaf 102815008792731) (leaf 120407194837147))))) (.fork (.fork (.fork (leaf 102814874558611) (leaf 120407060603027)) (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120407194820755)))) (.fork (.fork (leaf 120409073901723) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 51131384569883)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 103914654638235) (leaf 121506840682651))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 88521223348365))))) (.fork (.fork (.fork (leaf 103914654638229) (leaf 121506840682637)) (.fork (leaf 121506572181645) (.fork (leaf 121508719730837) (leaf 121508719730829)))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52231030448159) (leaf 52228882915351))) (.fork (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 105014166282391) (leaf 122606352326799)) (.fork (leaf 122608365609119) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 105014031999119)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (.fork (leaf 53328528744465) (leaf 87046201075363972919820304)))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 54428443107331) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (leaf 55528088969251))) (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 95119098552483))))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359)))) (.fork (.fork (leaf 56628540153895) (leaf 30239724199971)) (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 96218610196643))))) (.fork (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 31338833174565)))) (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 26940786663433) (.fork (leaf 26940786647049) (leaf 89462576903014139050622984)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))))) (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130303739125901) (.fork (leaf 130304007577765) (leaf 103915460010125)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 105015240155307) (leaf 105015240155303)))) (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (leaf 62125695639569) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849681) (leaf 132503030833297)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451))))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 101716973740197) (.fork (leaf 101716973740181) (leaf 103915996995749)))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 103916265447589)) (.fork (leaf 101716973625493) (leaf 103915996881045))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772715033) (leaf 66524279136297)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 66524279021593)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 9150449853405433495704)) (.fork (leaf 1531963) (.fork (leaf 34638710399027) (leaf 34638710399003))))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 68723570745373)))) (.fork (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687708)) (.fork (leaf 95509714830349899516968988) (.fork (leaf 103916399665325) (leaf 103916399665309))))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021021) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 105015911243935) (leaf 140200551866543))))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)))) (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 6912811079) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))))) (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 42336231399437)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 8855446076609906966728) (leaf 1728595))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 48933972369429) (leaf 51132995625029))) (.fork (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785941) (.fork (leaf 117112149942421) (leaf 121510599237829)))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 48934106488855) (leaf 52232641372183)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 50033349713947) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725718556749) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 123709890928845) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918370892693662) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018385) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025179345) (leaf 141302345490593)))))) (.fork (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345474209)) (.fork (leaf 141302345441441) (leaf 8302034753247350751392))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 133606435217571)))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930162520133) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 130307497681061))) (.fork (.fork (leaf 125909316706469) (leaf 130307766132933)) (.fork (leaf 130307766132901) (.fork (leaf 128108474179749) (leaf 134706081079461))))) (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 57731273482311) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 57731273498665) (.fork (leaf 62129454243881) (leaf 66527500754985)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 8855486620552901755048)) (.fork (leaf 9150666052579047833768) (.fork (leaf 1925227) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076801099) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900334283)))))) (.fork (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (.fork (leaf 69826572574827) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 131407411994799) (.fork (leaf 140203773485231) (leaf 140203773452463)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129856913457) (.fork (leaf 70926084202545) (leaf 62129856716849))))) (.fork (.fork (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419363505) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))))) (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)))))) (.fork (.fork (.fork (.fork (leaf 141303956299993) (leaf 141303956299961)) (.fork (leaf 141303956185273) (leaf 141303956054201))) (.fork (.fork (leaf 136904835801273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459))))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 70926889361469) (leaf 68726792364093))))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768189)) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358953199) (.fork (leaf 141304358887615) (leaf 141304358756543)))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 141304359002361) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)))))) (.fork (.fork (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3391749)))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3522821)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3293449))) (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3326221) (.fork (leaf 3162383) (leaf 3211535))))) (.fork (.fork (.fork (leaf 3244303) (leaf 3375377)) (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3490065)))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3490067) (.fork (leaf 3277077) (leaf 3227927)))))) (.fork (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689)))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235))))) (.fork (.fork (.fork (leaf 3359007) (leaf 3440927)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3326241)))) (.fork (.fork (leaf 3359011) (leaf 3424547)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3375401)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3506473))) (.fork (.fork (leaf 3522857) (leaf 3244331)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3522861) (leaf 3457327)))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487)))))) (.fork (.fork (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3522875)) (.fork (leaf 3195197) (.fork (leaf 3326269) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (.fork (leaf 3408201) (leaf 3424585)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457353) (leaf 3490121)) (.fork (leaf 3539273) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))))) (.fork (.fork (.fork (leaf 3539277) (leaf 3211601)) (.fork (leaf 3227987) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3539285) (leaf 3408215)) (.fork (leaf 3490139) (.fork (leaf 3178845) (leaf 3211615)))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3506533)))) (.fork (.fork (leaf 3539301) (leaf 3359083)) (.fork (leaf 3457387) (.fork (leaf 3162479) (leaf 3211631)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3342703))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3391859) (.fork (leaf 3539315) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))) (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 10201653272) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 16644104312)) (.fork (leaf 17046757502) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 17046790270)) (.fork (leaf 95667175669776) (.fork (leaf 105562780467216) (leaf 105563317338136)))) (.fork (.fork (leaf 105563719991326) (leaf 105564659515436)) (.fork (leaf 125355869110316) (.fork (leaf 138550008840236) (leaf 100067235512366)))))) (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 102266795671606)) (.fork (leaf 105565330604086) (.fork (leaf 123157516910646) (leaf 125356540198966)))) (.fork (.fork (leaf 139650191573046) (leaf 105565599039546)) (.fork (leaf 139650460008506) (.fork (leaf 12885549120) (leaf 13893107776))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (leaf 125358553464916)) (.fork (leaf 139653010145376) (.fork (leaf 136354743648356) (leaf 138553766936676)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 30, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 0, 48] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 23, 3] (by decide)),⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 27, 17] (by decide)),⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.upC 28 0 [29, 30, 24] (by decide)),(m.upC 28 0 [29, 30, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 53, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [53, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [63, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.upC 62 0 [60, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 1 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 1 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 4 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 10 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 15 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 2 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩,⟨⟨(m.bitC 19 5 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.bitC 29 1 (by decide)),⟨(m.bitC 29 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 1 (by decide)),(m.bitC 35 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 35 3 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 35 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 37 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 1 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,81366276542476,151735020720141,46182978195470,151736094461967,81369497767952,151738241945617,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,340888606314529,464033908625442,340889143185443,464034445496356,464035519238181,85771840229414,94567933251623,217713235562536,94568470122537,217713772433450,367281180872747,376077273894956,499222576205869,376077810765870,393669996810287,499223113076784,27651248177,57720213555,62015180852,53959954485,62015639606,57718050871,62013018168,178140481753146,230917039886395,160547220000828,230921334984765,195732665831486,459649822396479,477242008440896,442056560644162,477244156055619,459649820430404,512430675628101,477242006474822,512426378563655,28725121096,398961164933269543421546570,58794086475,63089053772,55033827405,63089512526,63086891087,34536232497912903700561,178141555494994,204530908565587,178141553659988,204529834561621,169343313154134,239718501879895,459650896138328,486040249208921,521224621297754,486039175204955,521223547293788,450852653797469,521227842523230,486039173369951,521223545458784,21745864802,25503961188,29798928486,21206896744,408630210234900743977504873,32174977212080062009450,195736424386667,208930563919980,477245766996077,543217001664622,477245765029999,490439906529392,472846644777073,543218612277362,208932176760947,204533591281780,208931637792885,200133397287030,490441517404279,486042931925112,490440980271225,481642737930362,552013629591675,34536448719079703908476,230925093933181,244119770468478,230925091967103,244119233466496,244119231500417,525629111111810,512434432610435,525628574109828,543222907768965,525628572143750,239722258862215,244120307208328,244120305373321,525630184984714,521231601340555,552018464051340,521231599505549,525629647851662,552019000922255,525629646016656,516831405510801,552017925083282,31947657363,33021399188,31410196629,31409672342,31408623767,33021464728,31947067545,31946543258,31945494683,33020809372,33020285085,33019236510,26577834143,26576785568,22281818273,3664450022650534889795930886306,66311590051,67385331876,65774129317,65773605030,65772556455,67385397416,66311000233,66310475946,66309427371,67384742060,67384217773,67383169198,60941766831,60940718256,56645750961,302267762492004626020765874,274910391472307,266113224183988,266113223659701,274909317206198,274909316681911,257312835670200,556419732115641,547622564827322,547622564303035,547622563254460,556418657849533,556418657325246,556418656276671,538822176313536,538822175264961,538817880297666,279308438048963,266113761120452,266113760596165,266113759547590,279307900653767,279307900129480,279307899080905,261711418069194,261707123101899,560817778692300,547623101763789,547623101239502,560817241297103,560817240772816,279309511921873,274910928015570,274910927491283,274910926442708,279308974526677,279308974002390,279308972953815,270508584964312,270504289997017,560818852565210,556420268658907,556420268134620,556420267086045,560818315170014,560818314645727,560818313597152,552017925607649,552013630640354,218839483159155665702949093,4107749085576597735,3723878398533908715133967536361,295012731564574974149791979,24015403061363887770891570612670700,2416686261896018120986900336877,2505885644570463920013420826862,2525699939344351588941450088688,2476109802223759500190707257585,394127675786517427570020596,295005647204103767823323383,30506011840789485172599468301488376,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,129757137703194,120959970414875,120959969890588,129756062912797,411265941475614,398071264547103,398071264022816,411265404080417,411265403556130,391704363136410020340699427,391706724319651455163306276,391706724463775439332184357,31289353326164871090470,33650536567599693697319,33650680691583862575400,394124871286943072905269545,33945864629959086248234,191337842970923,200133935993132,186939257491757,472847183614254,481643276636463,468448598135088,481643813507377,472846644646194,481642737668403,226526510551348,235322603573557,222127925072182,508035851194679,516831944216888,503637265715513,508035312226619,516831405248828,2525699939344351588937154498877,2337514919485463383937099796800,2476167837747515523381427867970,2525699946428766109927489311043,110874169668,26714110299565811962182,2476177510334501902959153615175,2476177510334501902959958921544,37635807919851809476938,379619974628471217820340556,305892768649057683332469070,257527913381994995692802384,2079954478262363281442927645009,276870726549865660946780499,116241502548,310730390442951855835976022,111947911511,102821106008,110876397913,20203726429766389912307142815322463,114094936416,4209126706414113260082641113441,29856974723800339790458176694391138,461828554846805744978694500,473913975381508598435877221,2476177510334555939557612818790,494455678061052546466845032,2525699944067294602927847412074,2367220645020199975997378335083,2416750342639204063090515775852,2060145022143449308805405741421,2476152119350389026202514690414,102822875503,305893211515041635553841521,301056917940763964056211830,5709682305685905030576451060872606052309700983,36750364204313750999417,295010370147117758516138363,278084965896596592349352317,2228553225847193157073919119743,33650536567599694778752,3268312835528038054057002471810,126291426936989628764777006963582243205,2198811229291259196762999067015,102823137673,305892768721132869556441483,84567363981,102284104079,116242747792,30830500685095895032031022117589394,102286266771,113023685012,102284235157,110874038678,101210362263,112486945176,113021522329,83086161844304760700203810415336296860,478750269027835068952154525,484784271504135513069195679,3723878398533872666537954611616,102285480354,696981374102783342633197795423551758406052,3819501137640591782,3070237586602510439716137669031,232141651671581512439763369,232141652103999644434305450,267200943162201960253231532,232141652103999644434764205,2198811231504886504404969623982,113022505391,102285087152,27747218134252147839410,3783299521305122794240196153780,2466236504464184582819367489979,470287788290532664729211325,105505984958,8600633083084023788327799076557248,2466275193336913076345651794369,67797605706495997883648211980384342469,34156548384038512265191687525077448,84567036362,664302963572076130396118206641637491347916,3070244840157428127491185906125,102283776462,2416744297419774144189433156049,83086648552810605844948581005076337107,24015571433298488652639064568369620,24015492190628864552925920927945173,696981374102704108421036125896660724355543,85080896402656397139494066357909393883,302266581756288517379789276,105505788381,102823268830,461828407236833154376339935,111948763616,37192869928888724754914,28883300220580992939598538756723171,301056475002715806500065765,84411008364206417289128929221346529767,102286004713,83493163499,111950074348,3793203041324257920268678074862,3367337155829698741366790689263,3783299521305122734857978089968,25151445801896717317554086385226225,3525797111177821447951515521522,193449531919818659144962547,4080405130438466144045274894836,114095002101,102820712951,2941500292524776632087035253242,102820975100,116242289149,99062419967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9968716153381812367812895476390575528754578648280778926574329095774789758985252219353485144290059807094041368705901475987339696475067826320743106656991093998564353929763577223226488062568444487788719969019897901858540907840214044237312913215678402085090405621362571860132008801374459183327175946052236560807234048628526581475419196133702093250197102185108728807377167226438741390143578915912876001536258806564913147832863569240036620913137388661487689513160842637845683299423165413535266875098360278778470142081475446830754443288121265850720155575824336351734159689162271369830281288099025864012455084498304223610210393991580651281055749259517137454345549652964305904141808665095573788849902839628290996972736303897486033755235701224066870475550987594262002110826338498803679170196223319409787643460154749356713142451281690624148673723653531807384937739643635413272879587827347267848142577737073801682837007069156819367961485317797469697662536080025166067025477824502538114741647437984978594022654143856415464982915258019012624697364981840299295037673797750385868952719834873486616808859925129974520336979006257467074598684253987254012112404881525492717613383897911782624256140001508930842750011122757508910081569291974279599777619086058316076866260296503603597726250788939494362961212002609734640620820593095532650383340658226163721147774162922874191907576620936907075807265942530109095428909250340650838303398484766253501252033661744006540465250072407145470162953120553230693304840292742428232570229708500578372523269690229362966205378780835486909870356960049216500089571097665723916449050025762395003162634877234622553449230460386500234178783186474297146703715542596291638010625835663877921644419292827797480910278012137460797850708889897297024728178502636502693678672325265860496889190651337547048016501752332406607484432814702370157154957352562002570009367123006701335690698078060201882702551020781923747827056747895412590036962741346585346012068810899662590648295200062248997509269912282935980100088886928715582047937606801025479752452642053020363704917113778752363536629273925333181726718946854560933542887922476108119424227522228458568627173674570459270007712753697108199974156015920582480428275212626798280297554668895312829055304119003955987389043263836595722077450327876198173885657140139906596173315595683748107800938860655017930133376132635004412773162329946220211806900304992031454547731992025996700306196904372611847588016223456407481266083041986477576558734053039920023643754964275225686870763097632468110245228842281947648563816254868525895729840604137568555063329929780377016237592690563221645276113965628481266414637730456956049287329507506033287171099658288735004141404699799355142590479481680604133109011237202369367329332472638041859985313351887109939157641605633174069914908178733333434854659667283653644892028282707991033850883546738649162886444894397984052442738652214971550010160431375159132531069352858719175230307180638922253009067048663493973004802034065289581074783164709301094729186450286807814589599824992639799413732247937685211675684964711080267374826627991436516353378965688066144647682448916918603909859239355129976256246230575104620355432419387153400101482629019431381847522162721317869245766613183775827651574873138365922548315375176684206252008907495229532270891060331602153397535236353725485908392753508111232779209825674887472785805083276753842972717697066231991928019386246151004281224763667356381412109519087115221687025210889025823316961348184344081126539437059758964984753023034684221554913468275415928637804342064235077137094839067523253192138178780603820885022221246739846854800993937094505284012679193837840979079908067572995898821729619348370106275322797735832901449565047413161309670461753759646236501951365690950297001393892167854266082162908020859413354981325391969552223774799557292502473710371926120013220397693151637103464196490173615239770456100986161070480772155934207070753873846826753951118046378945021159898597585424181196542890892755831693494877275414233739833023196305258274058625207611442524490391525990547208338735895535475112281432218235048699560377667811643480154710823230918479202125790140487932215832647322863454225532191950636197266993873309941836302560040593099987149072902853299990719930792260756800415921749752678947957195410757169037632844525499272656256832166715938977619075254337064488059093621570212983964350146800562291525315450636290)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [284125610047548079492993537,295012731672674566863458818,3723878399419406515654096589315,1881880445346907620353327534596,297430878405763610013012485,10304078169458791172989369094705670,114094805511,101209903624,3367343204000643734258936058377,302266581756288516842918410,282921849910791015609209356,555392668548685884668290331002590109766158,16815420743458435572145318164672261282710884886,2476152119350389026202514788887,75729922594317519256485578309858745209281148339661022053995043,3070237586602492414317411734056,24501695551654658545891650421953065,3793203039553154298817187156522,696982703330798953933988280747377105998382,25151356598886822673028006196384305,301058836456188620449813043,70456386216624323759461067773664432695,30506011840789780536712606355067448,115170382393,461828554846790351815905851,3367340786149004507199608328764,24177890131257704209623073411109439,30992789678531565930422283925426752,116242420289,70452816175774495827795735522111001156,479958604479581744309408326,400169500385016218778800711,70457359891139638563532955323616924234,115168023115,696982703006230821012279327862065770959437,24015403004544226530929624579445327,3733781919438559667073520112209,22716853402797709424417319644861013,22717170333583424789525594194350678,3783299521304960605267365433944,25151445798269497118827035401425498,2416735828444972180940004954715,114097164892,4209150892753042071183292895837,31073919316944844212372974356173407,37635771961429442105953,253228318989209752806616308309103350376,195868859424670205243167337,227305210955793596409877098,101209379435,3723878398533908723922275439213,295012141268698634814329455,3723878398533908688737902826097,25151356598886822673028008880935538,25151356598887265412911171535934067,116242879092,30830530399284500837764638585557621,3763492480676610742045980365430,3080101211478870072072065389175,3783299521305122734856098255482,28558900509164714133691705498047100,3783299521305122776637540635263,3773337960891534470669895209601,3783299521305122741453168022146,2416716485631858346873209131651,28558900509164714133691707108659845,24015403004544226548948421135438470,30506011840789780536692826153063047,30506011840789780536677421714018953,85080734083956028483959120700346536587,30506011840789485334709255623971469,2773092081588683954088936247953,295012141268764605510226579,2060125676673734074760981287572,3763492480381408725488492253846,31289353326164871647895,22717170333585490824875045145940632,111947453081,162184964378319173067663356096038965914,113021063835,3763492480381408776077034001052,374776154674522877107835550,3070166259093691429063660081823,127895220370994013727906730510039206600894300590754,257527913670278155382723237,27747218134218052375207,20852783334452464924625881526833836,257527470516024240295744173,2079965361398698948907810525870,1383073708244919693518825412262765475566257,3723878398533818651929728488116,114094019253,113020539574,110873252535,305885979634672033417990840,4209121870120538982411143484089,20528274693986792055417305246896826,302259497341767517918794427,302259202175810550217937597,461828554846790343225610942,30506011840789780320504639868670655,2416716485041508486718147039936,29856974723799011120428926998319810,37339633152170875228868,1350402613336522240233946066489203586142919,24015571418791378817272311907095241,24015403004543193405155310282773194,251480184924657299323392715,196735561181581220075544991262907175628,18256367490790653247293427181458125,25151356598887265412911167240442574,29856974723800044570495402229895887,4209129124560900398920001327824,3793181271361012626553895588561,116241765074,30506011840787714231125196656087763,295005647150034184015811284,3070273863969513885511768937173,3644777174263631538332431291094,2505862675569808703868814103255,34831632655246777520857,25475944477188039748974511996179162,3773395996563080669823899800283,696981373615926283982748220930853237166812,111949288157,374784861591768861665694435,3070233959382329738058779628260,1377629857990276328944770760079985747170027,374784271350003903954096877,2347400303698572666690706477807,3793201823100090208032274453233,30830530401702795198825277953577714,3466348180898822679940456747768,3723878399124258614864468775675,3783299521305122770042350179068,361484464525216039005655807,70456386216624325530816945786311742208,32470161148251430589186,30992789678531565876407674893996809,454574999821002989960434479,29856974723800339718409370964759344,37192743713720954688309,446112519191800172544725836,696981374102783361978372380764608531010382,5709682307680071592390374242083761383137514319,3464746468120499626334951443326517093997613487804249120803014017422219,116241961868,29938104371886057809117016161915795,696978714916565614411619260651752140182422,277154422952952319776017004200585204635,114096771996,232140618113349487755760559,28383203066843132963455850877585071546498829310431413931442568789389087740,305892768649042277016343550,84416120135592052156078966266611766271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12631232513959728967724486045862600457616161792414053356643611967190525372582800218584698137216276850465607947807761609621679862285370673612032543823800602974367344109277455619273356483793581361622612873689445226414366118751272996502951783496144108262904680153286327390222851552490795430609640400583257067004778430869992249629549621477901824266751167216351601719642207751370823343214759616660667595110727507908186512776792550694607578574423916614164034859026826057015438524665323606598760523456969009886029291059181538949399497092613199515766491826309398841968677470710028835182576050739925231583689165391261014971760354407860389661038685258880539808185622032535913200544878833094004646271046062606219018263282714589914753283728467058696598917326409573200326296475425186322983999794905959488417284070988256107254866374934200554425599045577350530455716195459440368996007056612770902842098276540778532682943438984229696906831979389856832134118342369069301699377773578180368298239003839699598799264654725062164511408120278318762968770985319906048368543219470824913398674175734487817441450926540328219927700459509859913845104575443124136037230618881704435933961861583765405827884078984016083030785289515625733322891055436069447096255799339668257304869312276542828733373888925662172829895820250080432608417397324154092205581439363072637565468207936544941827491995008683948678324177148177464044195092898212832099441578362349026960291918477586379118038502318821084492505893350928543742311866554516236464518978937938202516380138370791534031295314134754034628891347459722567482243191539386133239461479643862661759924314268969517180772171042127796606131636222590231565052757523998342941753410747357251256842119623367194617665796513014624441020825024671390988344137193435961284538719713087964415651960901988256949524627662476569500570855663340988893461509964960727794222732708189422553692305913635822793545167191417442157709656569818056248651978890817447511973613556903429502213771521935521173833782068376290527112790550859664809915532901148505004849597247299112037094262745916787508343819403404172176219415367170990448996856865541895984139568944819047004634403295532172154610701202580645945676492469357065939226283887283769619719749629476312189118081314508235712470883726889400530558861123075203979941561730886326301398898828755153042873989511229571223974162618064932845866821232375187616520054555944745195661840329730160329446567091252748650487349357968232747207159895600754917994140238521849081211478434845724103486602137222593582730562443902017819506646705751680448500658616052124104590541808218605801667649362493927195247934664308220276303826547685475089965363376971430370691287886486308292690098389337539571960114367402423274373321421129576754555866846107133278939041954428822730812849413435787204057393500343406497962078729909162444525558542652234475244657720719060449388558892075192741305793449342479944187787776705758946940765797965113841585826046602696401875472209410046801000421187047637111471180481576086782639817939157613756876460054179482297536819559093093686929486316299548479346809846432876200763846581231326681867923387486872389900384695676155143823342924451123316536736437634689639937696370413074864990901913420995506019560853256262891303052351605881718809369698354865443002725129070388904639035049724352239584819230607414553256289531017194287611543946124943721646512956019233169607530)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [93912141000183815747286616608393645134745127130121,166172891318783489594643439000368780301,28337117550869238256656,4576057476125529108,295011108088938300936131605,127895220419994674564521869248765150071068923040790,2476109802223759500190170059802,2505820363166608626787749041179,257528946796050265823351850,272041074722333990310548523,3773371812585659403318149387308,3654553752791684163433583875119,3793203041324257920268679124017,16772098722737419833344466591986353492928369714,23909772878986988360755,32321614270791040504885,162184396035040969574486149202626942008,18580549281233080221687848424903737,523482737404368250154554428,3763492480381300700669818606653,1399390646182648963881408310904562674504769,696982703574187872805471228394173193688138,28337117550869238256730,3793203037191682791817545258077,253900722036519262069841335454448718944,3773395996563116707419159270497,3763492480676610709047746139234,2971226568764546171632350270563,470287197922664710911759463,3763492480381246595901639005288,158857918561147557048550592048590427241,459410703171527897864082539,2505892906980809658449489990766,276872350151616307126080677,295012731564574974148908199,696978715322154376894088127588318923494603,10385851581424081578169382155883728,3464746469728418596461487710951296252854900283233012568782221797758265,680637185043761743939122031412482794526010,30506011840789780536690616122512702,3773396000105323967916474635730,696981374021673534231614373698323306943955,85080734133505069652937873131429991893,2416724952245188739340851320279,10385831803405642649062245852812765,2416724951802412891149093475806,244598398151462392337370587051221882355,6302382016124023738809633368190897446518464074072217392628,1904778086644096696573437520435028864786458679675858583600273916078457459134436863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1863136729201993258920437089375504231660199834540860963688550056737902815521026183550032619452879798215666201491379262298357659495555134097514828379150270191054026236533696977953923323499407537435073667280856647645111736554816225159978557510392913102552962336357235406498369063932603119376824871533986857241733318273977640413886091635026997003836653997858435781072450031341029988804606714360460684512265119049262129700455073958672994525720766208213080985925284722066434838215564584130068019396654395415616330435503136436455946467597150428819865228089864119744555234783785106700277676465779891481299826318888546840084655362892766926158345916466773816903842344568390352266845176047712589834260133496638112983815259703151579360660828832870082353086039307029096293988020113697094068905605473968512577327218451269108390148363208321841219310760400790006683769376451590822470715651033166479398359366930902264875219904839422297020838995783021780143291234688363980907756540588525020719671428075912717791444465150106168195349840972251127423963496237478352514012371226432448250391016333414317222319479339612137967327848441707565680836872337283613550115961452750699528734310327058219743174154696853673697676246320737998373992329606461636044049804896641985303805042976036262511274257281449974776630520004054297118339209353667219189424024711448260573278084554526265584548215709320616393401152974728288140473183087884377600549033098825190130516876544262543720858152814409923333432983100626288218056292082739703079988317327743162985404279149822355448422594382530377827142673516970481535440606124075157042249314269528683222348050079651319717943060584693598574053490206011412253700757015019226964025838635720952887923968085518009927439804791158432956809981949507701388118566984593523931128349303180844909984972175311506582309609252545895767629660266284400310047723174848375020861110748695739872745517564417901400611265656269260688785002005197569410660512950837860297975980484596644661887483470803310458144789783319179929917224529939665775108325420417820199440216421269457634327145130554097073966433092838714593318822005085280653765735400364615249008905945556703872511802075050335956805958410699307537911344688100992610414711001940557873795939359295305783494927447167234710612367537151879296461543661984604596704097336207094802551524368768899907583396135708053083184435816931737552338477459872467694121256986461237428074904276104813329432411064910079061819281500423922000156931730349108433082801226443077287090338767828063916300337215456515574009304573082865297023271062815075967150213970733717603203546833322950945077560208567932468124497008920761641543428670175887544852441914453294833601358219393084147945787244305873573260835034993942651077267368845143810280424728026316577625965926403431915791091569249722577476789252884084693445921275269315965545438331707616777252009519072474098920825930591425147775670020941545572929683833619690588617173616343607497876666852456365291485131513487976457152626997214132281319024028057791216861755882586693978862)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2179022328010745995177304397389,374785156793719442012575311,2466254643221995685269370574516,468280382616925646485327670351186534471425,2515764992124333326563903805187,2515784337298990773607721867012,2515784337298918632445968389893,301058983453634264909747974,308312538371322039957985031,278084522940520851268704008,2377115705658155273135950141193,2218658173032152683010557220618,2466258271770738362762127218443,2515764992124405432545580160780,2278072040624667082946726860557,1687964714027935174759746394394301533067025,2466254643222374073399976662803,3763492480381408751883483223829,232140471080015775978755869,3644650234838908650420291540767,769333741800970303994213293965541395506099186688104230,32174472690159508330279,34535655966782998517544,34535439789602838222633,34535655962384952006442,29517817271173190391595,31584104809011551475500,29517817253581004347181,30108185121534821668654,31584104822205691008815,33945288085635041662768,232141652103999660541089585,36159672105764133967668,31436639013189729228597,360275537912893099765471030,340930363327552033328273207,442485446296811935570007864,360275538129070279925765945,336094069753274360757032762,319167042135229309839873851,324003335781555780356020028,324003336069812544786798397,355439244482743809409619774,423138205676134613663029055,20203726411630141056451534640912193,308303831273901293110204226,308308554216915279507527491,305885389230775280165754692,406213243949297436000261957,411052636774753270960887622,253902021276796855387789127,3070244848864345375677988149064,1257819624170995367112986007369,3723878398533872686328894494538,3723878398533908730530352502603,3109856503562975099229216085836,30911660032861337989466484223645517,67796956609947007405797159546214553422,493256788495342665231177551,4119990192014934616617689290576,4278446517043463291804777191249,493257378863210619048630098,4278451353337037569476274820947,4120007117861997082942353643348,4278468282136083506145896503125,4090253029095270880087980480343,4090272371908672979719595071321,4090301394983969988251246466907,4209121874843481996410426234717,4209143638755366494641562392415,115167762272,115168221025,4248709354123799555275068381027,4248735956100614165207198209893,4248757717651027156438692468583,4129850183324784999436325656425,4129915477421837873158001596267,113023031148,4169507793586349827613654259566,4288306508353313674623413557104,104430278513,104433424242,105505527667,475112864947218479671547765,475123491568991181428037495,106578024312,106578548601,106579531642,479956833592163865285171068,484794898125908214825686910,108725049215,489619974782594029768021889,489630601404366731524511619,109799380868,109799577477,109799249798,109798791047,109798922120,109799905161,109800494986,282920816586847326348253067,282920816586847324200769420,282920816586847320442673037,282920816586847328495736718,282920816586847322590156687,282920816586847323127027600,282920816586847330643220369,282920816586847320979543954,2515777080644479565913584048019,2456355958758781312716815472532,34536232493511633541013,30255578934535570724758,34682797512225863112599,4863988760683452314,4863988756925355933,28337333750042583898016,28337045488880106608547,28337333719256258320294,32470161148247404025768,37339633152164432025514,423138205676125801732085675,1267804147680352996499180033965,2505892906980683546669371758510,295012731564541987458783151,287752387290192793398777776,19797969280834683930549271726266289,2198793095403964970727503337394,149555919016413627872089975658121402295,295012731618624756815861688,3723878398533530386369204688825,3070237586602510439716138194874,232140618563834795087665084,285340734711818994744170429,147559886146107252658628867528794838974,2476148492572930182314990344127,3819512132756707265,19554600181095744058267587171194818,2416735833167861145145346496451,2416739461273719756116578146244,4576066273292425158,3733781919733761615448401385415,2476144861072528324441068771273,162184964378319168934655794120283396045,162184639830015055013032595003090671566,37488252071820866033616,2317670402747001198388252252113,20447046011897116604632826269276115,2525699947904559670223688406996,30831778316589461103425851427264471,2069044412102195597138909847288301928585178,2525699944067294602927847086043,37192960029468036306909,286545674791597047582169055,167502525477800362327216208234809530338,232141208373131048906037219,155537688445777277531608459808732092389,8564498957529849447447732896316117098870249449,295011698492852656843921387,460619628919076135833966572,34683139858365310703598,302267467019820483630143472,2347406355559875410397355841521,26861594155954623846387,1377629194593401295419422526826369738512375,696973397598874853089400212353379520747512,2416735833167915194939288754169,3070244848421623515705372252155,2416739461273719753907621894142,3733773447659474267062068779007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1732366561399603209466133346676193038763417717943387493854501578738641866849010208908510444113001316602323129206799873458244373767109985282040517869258867648539032311902141564268450807201537951393131492505567700087501449233602983797583714281226409180650000700791387921348696012187451593542441773306880600119765933877071107477484509509539664586571905910395762638230715664837247924052427049489590391298280621879906267025128541203974286515264907122336672583959398822299618469021660895551760052257268098455626651228094449370312885360029986914332034936318838605114634695616321998391775796059086577321085799263435533927897828633885586671231183516576556633774516571159972475078978435683705036903311341173000960198087455657495334552370811478239181747319231323367373004409807591048816080513087305797373323413565379333977515568335857680582988642404293134023075071781599195307508734650286205702839948672117091843644546364838096198890018689729521822475318465746485929261765193311785776800370782735419215791263754896146961773526331261609946584787223835697902900824687912569693390994904250755105284382497080528237787733499257620149468128180903127393439625151961371865469954582924071837612550421975588225426359527450285124505471705241822679504708961675972962080252328290327370546995501960986064377285841202659855771588808600692878614420866728883524997109346759632334001867979171783080097692069870056357633606230454170686070198521413028164290685515132999858134823506352769052097208482453870169031011953624162895308833887721249519189462140210983688530420023577579004551030619385396204359320259847571923944982768509155786795893571993930190524901607174222595763523458867605836882556234281032461436977648664707160395366417250705804298280768279148632850459965193588496387825996701064528308225783838126737642401245697781406589806950560413554889260220726109416084037478051883888742994016212236931962361587317196967956589140995653687307323605046019491781600945980659694094151659356821196824250662597878697783233117725846868811633699971440683522757994361686781050676392206143298396657033468418638675401797466728258527750791972308815853753118804879527696621363381841924193578897099616812387634990871949495668063015365499136371415074810137189914484121921110159197867551766828538871405566673624926258024345817931712361115249562819347372157557975634831000406627959454487158481441039840616781401143730417915959195038421036980294382692230293359181702962561970887000749816200902918703746203691016353867748904991265923865163875266901688050800472209019485837830766546122268406724362577174796153787873162639034178412991688295553707418365863845545844187867095587499226672641156866337633425815627499551854586741610051346176789333962286631751876753984495686603814454596878318881206901260827797340430747126332480263755395139590969478880326538980477288380628787324404152705361009065302046971325339401007221760487698036925056656585032019416929166638202437519717558158854453561184455644269399853052799316259698259694142549905717811006589254739079095300052316289374170423765282722859568224319070252512946110816139584753993891428500003601292174180226841225334529304621566446707910091140183766448791171544979380820536022539761449023521083385366130602506954116964898080240771940899780070832728880182438526388224578030778563554138847195954374148983790014769125858977297508980400615922038386401211966710910636615860187181913806185717850195116556761446740601177657054407797296211964469472329239090864009325140860973966045496180)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696978715322273227600782983254887592302592,287752387290192760381085697,2545499734240176183113789085699,94230648836,156867889997223168684656616128699701254,63810651965122397204138449283530168330,2179039251643550627919248627724,2129510768264001333967905724429,2476109802223759500195002423310,18256337770557713761610021663283216,32764300128355721910290,3723878398533314149815147075603,3070273862641348312204681222164,264782796933714012697237528,166172485977601756558102564550025910299,308303831273901288814614556,34978161647371867461661,2238410805652363463629657446430,295012731564508993519982623,2179001772729533281170834888736,411048357058066173695498274,166173297343346817027320409715485775907,2099788120866915185882015340580,166172485670591416561234960056685762599,10081102089498557185378438078499934931316119596,2228558066273847025726294825005,27585226001110549700297291700279343,28883389355890008650011861386041393,67797605706495996407872655087577995317,25232347580763326756366459656607798,25151356591633120091309052928170039,24015571418791378763220315990956089,2416730997464582686614689028154,2228558062140731386156382820411,3763492480381300674281539541056,29856974723800044570495395517995073,122302606976214152304122268360259016771,3109858921414632362678089488453,19148892559436573398894741836929094,2832520458062155433599218325576,3733781917667456045622029195339,287759176754973586400647244,287759176754980183470413901,295011108088942715088803919,85080896432399607344587011642351163473,22068380863841420033864592078936146,37045314008291889780820,291386101679666081696847959,295012731672674566862411864,29856974723800044570495395249559641,2337507670653596706381431478363,295010370201160965587343452,276877220776704463463422047,1328615238961551985241418645183443440244832,2297893588806168727225953851489,286549217611371284277500003,15578742729772703643040896451090535,2387033729982698209565729757288,36455018197933184129130,2317670402746496790831940245611,34831632655242214119533,2159214077718472558389831407727,32764840562511371802737,297428959638095568348846196,2179001774795568621825156585589,29518339723916216670326,20447154954256206821151155791468665,295010370201167567220512890,696981374102832883206426034821534257518715,286549217611371255017379964,3109856503562993133419739551869,193451598171349688572156030,3783299521305176813237878626431,1350402617231220314772601216797487557384320,28042438110221288937605,27156489905753658497160,696978715159984189434856885181354175928459,227305653569578170133059724,227305653569584767202826381,272040040677724198036314254,287750321236831137860655247,1862070986719092325309359888529,3733781917667420008022474758291,1285060426603059688532029074533869735123092,67797605706495997293460516603259197590,37192905966481298561176,3783299521305176784648696469657,206045917742718942024021449646495733914,2357323175976059072650696005790,1328615239529489181629569740785372501121183,2436561009897618968197820127393,276876482852898333780482210,461828554846816746537982116,2357324384901914691888170342566,20690514167402745472228194331531431,4209143638755366494642367699112,34481304692310739782954165007095977,30506001937269466199600823354562730,29856964820279730287453196325001388,301058541308287839143499950,28883300220580402643788181124978863,2515764992124459475741108607152,11329998275099575520777111812694760772060846259,305895130084535885419649206,10304702164990592849198520632842428,454574999820996384031807678,2228556853214911784722152954047,3892234614885201898028365322433,167500902667128020416826783050263828676,696982703330561207783996320649941906823367,461828407020607583086942408,206039913258080851337445453150632974537,273244834714925284021344458,2218658173032098639815028775115,168167626293139806569753700024512583884,168167626213903181131345639724951935182,2080011867345974132072969990744461946951888,10142373488557809100456557798529234,37634727000958949562580,80427868191265314913304215336900892889,305892768649011490688342235,305892768649057679571949789,3763488853161210035830299433183,257529537037775644066322657,2416735832577565334785567103202,165508926764074115534252844199817779431,555407955725550533873889756378362844354793,85080571794990405781694210867874371822,2466267943767591090154230520049,261155133526676654541412595,222466703393909317098969333,2515784337298990690038127270134,23204334450932379557535878146889976,25475914804104092455817591959492859,3783433726238289540885537298685,27599482034482358163711,85080896432399606900892277393736374528,696982703330798934589699265315005591984385,30831778246471320627713809648097541,32617663014660034664710,3070240004454149668973682399497,257528946742000473762339083,303470489268775985860319501,135596834322724938003780128137981991182,1045472393785732161167450934625455866648848,3525804365175551058874964515091,10142413177601617588666006243121431,36602447773617727248665,232139437269527187453942042,3466348180898894686956422928668,19797493857452180447155474391046432,85080896402679367025142574303210150181,295012141268764590743918888,454574557099165003281635626,631635859755516942799583184777927449516333,443686401555536114834610479,2505892906980809517703680071985,3070233959825051595825124317490,305894981537693609132595507,305895129976429699126925620,422248705956151,1901671769201714720458137409849,305885979526585640750291258,2416735833167915194939288623419,305895130138592277502957884,2476167837747515529981718927677,1355848464654430051048671629087049395476798,3070244839271966386558696986943,302264220284781517201021248,2228552017806835285576793921858,2357267556533595338971657312579,305893211515041631793322309,272040631477986096472168777,2466271569364566459110237280587,307100218206544116047681869,91545704782,5040545601560716992998840440027482803316922703,615300976753017211059428764651775691266384,2079970197102013431823213238610,305893063778893483495561556,2505799807147490068256904485205,1272149491666300458289085926913464087531104615779211610,3070166259093691409269766527327,374785747035484401603123552,30830500685096632955841576960924001,1252388663997044768903163283301146961123683,295005647204103770776639844,295010370201167567222085989,17688162846152130068757161623689575,36749301299813494135145,284125314881608709078587754,1187040492654556085498254464893342642608491,9813373359747259914436883490899891325969111405,2337449635720280714297320446318,257528356446190115056556399,85080896432399606901774991719746804083,227304768017763046341253493,272040779520321841877621111,67797524626382444011397843746247809401,127621060600771240447890036323971504507,264782501767774641477982588,264782501767774641478080893,2268154009510857614275298367871,3070196483124643542324197759362,24015373314535170207209913720805764,291385954213784485354707334,247858867972308196580268424,10142403270453787094221273487939977,34387757689040325974410,30507259758094297918360070739728779,478752777568851908727478670,34388009943404070902159,149555675508627120747522684244203805076,33507511276721658901699567054592405,1355847134777367443422545915224913008925078,90989450219101622767268362187481719517346709641625,3644650234838800546445638769051,1274166737914488048416515396964290939328925,2317695794468947829082900404639,3109856503120181183866148919714,253908023169185270478725872963636599204,10304702158946406833337084407159205,24339961188000683932649102191532454,196735561181581219042491285537764317608,13381906321692208969381112104743418109030963625,276871759855834540557343146,253907698650631610280138872415893887405,4549776740750834836536948293493531763521231279,8386082106241005575766353622873513864410601914,455782891505949016371009979,33797822254624552360381,276871759909884328860096958,295005647150023189973277120,625363248862177752031207093051114491096197287082891502167722695116,2069142769780992557964132143445694497593809,2931567749578026543114636859859,37634727000954654071256,2515784337298918632445163084249,227305210955804592599898587,33507352825232333363208535753202140,247857539806734889492552158,307095494705136548119058911,75531605638874186625728054186433606664068735176385054102559212,227305210955813388692920814,1862054061462415769927009311215,1862054061462415769924861598192,305893211316826068484102642,19148456740462739556785849406527989,37192960029470452226551,35422018535405181606393,32174977212080062175738,304682366567314857698269692,304685908918776304995670527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 336510161870061659001340164521765002404831379537868617644268328704385834877114290039354397702834612166957757448236416903248558594031690026126449444100593345353435222275490568242240303975294909768732226675150281989083784607223662236627407627431750105289406484720325692651813980853097160032484110418664909968356790464649980482392862170075175735390920326116319572901637299773076288199769939338973075767936105992650911320723376509795456376311991875163904035470338637887280103738464149117282780786526843111780860967695330532422882054929019823285609091362843522506397557366292724168119871370878924067375225679643412021063602817594328563772497217954525644931748420519845610228440102212704199236052862912946917029170244217772329202177956905037105372548177717413910067765889395340837079093833657410240297463577083439923393605964300614403428470791534415266490245426841740405924444657190649707040194347646393375817216864094763210885635374244139128715849379692936171961727514697156201146711606004477565729105640532219345559052938037116175480188774631249133194963133259435767153982120350546316920206065898982661456054605661365665159377874906126507840367675404006784012263083880069064452586202337468695466706492664769648281388897963165368021598782246924371135101044292130271503961230211546700143454160745236886837527614991987766313226057476398956469899601178652900692073419973950055054135499422174240100656710099643933370696833991500050342114898898678645505922214307616845312043182831477417143977779793256041561671808645985404052198131670961455543780684986442315565329828842756577866833704445505136788144856339404547836366616723346403469903666110371074896028391028396114864887492913170813667810242094309598429293689811348676247586188115427299745508746866223856284149720049648905546608454428306186452171710299325046127266561538540477796063577684080263439749329301002382236162776859456717757636966453234115570786332578760814880253352812018852336707317828995924840122477615465569691561696678725361014888266688166282973305214441999181107218634287361167182886470768345278288618309559157802212302476514351552299346085358152913901799573131585276839310992161584249680700805509982214606783578038062335892378613831715633974273537132829661748315236868860824449857193481679404844397520122346960001767384681989838106006661330294975496370269531405548041248089182457080786602585124611709806968979180146882222375280216801996060974396095862832719485165622099452791779327201218569707580032087342321321353861811376056067215333052513948747014599967601709650344858122071506175196979270634013239914862019635599841614237429503513940961389973285871556351550872346326484767856544089566792198399688656272242788353950682620655301418370001157643465767452453224004945821979539707647338842613602728642221943664162326423531539493868354023770023452623978513348176073046909429822598003628822292740093750915086049662757513237593758741835772186829507659437082261694519390099997833021205397195982956518699597964412877679642157428108694539366670367414095933386246209946398068717222567510547757849262544054540795018873439785330924893341681639212917210041318314487743831373673430294006102998281363125662836041801954898144517740988945517499023268054365450024862442143827699182446958716113142360604854398356856114645492113336781561333418718850572347190378045037853648356983338757535533561662243787766480522964892836321023890634976067703793424280694353758799942458827498837132869504678610795525879763637539322991777996172127951311098477996049343622612262810283460352324659849141388139218363743453539417633791581353124298401444897431569401163787908475981617190187204760981353472428617571601047802459674128197170724552532898069908269872867929831145669612989418343457244000182613568982607820542616215957648125240031934485435376577516169366787015351216106091691829536877714701)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307104351286161486278302210,232137076789023220387846661,3549205980934085126,3927605124642085383,51652612997558112590344,33649959941898096777737,37340443892473248225802,35126834603619243170315,31436639006588096059918,37340461887071689808399,35569556421802632583696,1901671767873459075158502283793,27156868263103848159762,459410703171512495842433555,308308554216915279507200532,276876482798848542256011797,454574999820961199659194902,302264220284781502705277463,264782501767774642820323864,272040041236183747312163353,301055737187024657055357466,302264662988605082016061979,243019918301084286475344417,411053227052551430178740772,2951402603913293970901254085157,1238086335987392001253194373670,2931588307957733810748174932519,3525804362961725590651708676648,3367328694677325181649181907497,2486073775323033812326495164970,4209143639198070324804252408363,3525793483957514632296224037420,2525696320241621097392370752045,3723877189607999037300553325102,127621060600771239709948209184481745455,162181394238419629127263435800323299888,165508034338067274143738734399155345970,3763488853161210071018967538227,4090256657200985375872209492534,8600633083084024112648552952437303,20528274684314353165447461222390328,10385792168770284481460194453002810,20284578701906152033814639065143867,7789386226204146541703005213366844,10304702164991478743359784409111101,1197921552703522932728223795431397799238206,10304702164991035931339861804751423,85080896363065285472934564519535352384,85080409535713575534448336886492699201,85080896432395979681468193672747457090,85080409565416877166995646704291879491,206050379892671439265848464571390040644,85080409565427757499354152972433267269,253907698650631607918955630976775789126,57163132643667681455728475384666266183,77102688553871819059429653044181703244,252580904514281318110729845164036495949,2052663664323876836022251746954880496638542,555392668548685893131951695983097139042895,1023691663359497750948041213714282748484176,680641838234351290371258127511000225192531,15612209517943605191394862202922440310777485908,15612209523925131172426983630989572082039036501,128617809089700860333219428829049656055407378111066,9244375313765968602896380110397918853172734368122965006939,37339633152170874706526,276871612173769171545463391,9724170378953137392157761085451192270042700388,226095842306254599969643109,2505877188731221047675273091690,10884048715314325628384766451984207245547149931,2268132247813176961412035648108,29856974723800044516414816594991725,2505822781313395774426030545518,2337514925536680037839022496371,2228535088418015971499210840693,1383067065512425200060090617695749386803834,1355839158516600226704341780665115432983164,2416735833167915199338140572285,20528274628697566546495828275403390,15578742745490510257565925365521024,18012899311112706976300097765579396,2060180080992452322434877004422,2228539926335264039821157898887,279289906552890390252821132,3109858921414614328486222699162,10304078168249422613473980783991453,149555107502112133697378280161702845092,9902576341868581983547284680124854869113707175,1274163412410282578828060271914595150469805,3109858921414632362678088964782,305892916367151842653543088,93181390361200082581073870722054971012044545858230,1225164082748972653629975452234453134777036,158196793197129258453795472420391819981,165504464227878291589216115819995470560,24340129601038615233457584094714624,51628402230522437072613988359826635437788677807085555033611106,82219012864281982376934058461903703322389391612774,15603942074026980629795432593944635196501932700141039620786815088632287336826379705197,696982703574088819461061451322748981091182,166169078245577788972813620563861216112,696982703574088819461061451322750323268465,281713808976377404467911572,165507709779868099141744662542079237016,10142403264408420504685349713517469,2416730997464690779602815687582,618760538657738111216545043197642687926864460465148843432141888427,162184964378319173952674655696291109804,24849091012038895937935459970893990245467154937396763758290123016088361965,1867708331843715040992167857176355828625386991942723227149567550590177338869554172,2981270325212675125646898764799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13470113981491103874681583687615326635971967573295695450435111247696764835278167170589191521757817855391537546201644528660235703694018812220356270783283966128815440349821122368627735850601012836430304183053562324361615474925889832993454270769298336253987017910139086096472685540306237196125767576455147699413770566260442276130612585274043722476913266935217830101889914518153216798692926099682029552051829025553496807345673828385849781462508688932422774297129851457781334706158487352864033947858047734303143185437298599845706638320738681711663816196422340576295664355997740041655813488225429713663446321695429256798799259836312750692689823026141353044276690840446064553883210574767494573655402359432618111903413013415947808476329925790935067879291615543038576313023259510039331326853226550582620381295089268939309110491389062959807055097598081897495050370831797594245115888772282585636136120240090969797061040068954841006320893683232026299342027348635686055309624161297732884665677195538975001640356233602913062503040719347324506127093631211153269040802757035221984976513241639848231715640168786307463514280452081975447047227713791734894250725175863471588706202829924262833055819971126511764811326018007650288665603357225103110071315222888834817232605178729524760691326398994342847770561281140313304195414734047007045708603186076682018012533486626197230666628107182463859050857711054796451921754692171958797059351060994305949875932887448988971504375489939611916448856717549644610797243378756211748640867147918561305257675438312644144148623164673445076596875644039621944591813010358421337586414683364322532570585592042672485266958301247268020094063805014284108088262442376617476361095760692743728624363050981225521467370852515303490296997218563066848976810196563037193248789298400179289563615834177891264085112553814704475419200652947948465657226974288571423139207263450959006473057850067026203719415486523910324203946424520530162711680983916376071195854041038646261601803188301120226389239689142727931050252032612985632206009259498302343170342200333074209621056337947926633140936949533323581368533045265273966555237014969337541344798230595664099172810943683816438149359575209327590081133564640749506854671022448698016491205351578151990167721439066885751182014369311959159361732882879053149119992277832021303075053060207625474653907713423424718781404447946152485266719795367653888437922818879899248343043176125754972859597104292204535830025869584737652731875829043533778707064671452534820217112286207272485170867687054177022371568773244602444464124490671208785352836732439950840655037061516534014128528658195410140715175039151425616951986058584942239987184897219821021483357029537846761704320252439611336016467705712860165758710317720899842949164931656811117194788690657101107968336528457464500453193686571146233934862260511430067746597889499891340554180874503140940877952597420574824414439730400229674241665605600175047640847551765918283920407325888891787813736692336991466415799880689287648177663842978811308300604238460169295674473998519998379875663406612518829166632191182238295793531934457259084254302748999405021629823669406158253848246971729688044783489476604990604238940513011242488581078790106724223798088231369955307192372296269500113994856395478401797702720852403937308987205987212798)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302295194155570931715574750836555170319794288067374488685,1236237474771948237645946701200454775748410263541095690,2416681425749963746114091490577,6302295200367042093352706275694781852237087715051111718188,193451598099274489729490250,232513653262797798282304569188150824423598230511040751536890254693161072106931,127825732689561630346716716714863503816313152065430754556499392938910097110922226100903394,8478115318455352936326929136728171739936506419832936531217989152921804398994978095037016563817983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2822802643452424453962775899071708466375314103296202270826197075971829300730556268345315864613682283330620808016102952700970747092198756571427653898992584419268838930995111440576470536629180639002559670007678379383162833711813162837289231997589259574604855285540558601662913536491137682987426865588782506262329660688981141211415469886139802609507028715667246249098298979990197823472539443658949985076556630887396798822565423166752208605329686826343860160707832797373935906397356324103977907818711645239164721657072582766902632030459395640615697779492357070243667774298045178447151372277391691187660760088638089881578578318335328642636096808738847316503186648821144991320867573298303358474322659883387124246074058293853127143385521532980253334591813638365998672376221780320428731687267406792976503038295297531177729478359394207510017933538795994531443828982496352172515365001390056889995453316919616094159704674003423741907835657376667263814132481472258275064435342317880404557270006244394545451421068705128159697430276160044232007618532768419598566644695746151195730112279220000258142656387942419708233452813296520411841710323785193201611092661308428635353684017317837226818924566888653194797935205212636007011081451271199341481605216574119022764422380170482652729611159796996212515205435849633706613714195857596234819035945787448083843772740773598582729984215776245376637176380381959425156843552896775260349220536663730661695572028114621779074801147517392732111825480076693947317747272227345422805739052041157421181094905293166010024263041352949301126068954046323501595613394110954674822981203546476307690572872111801036621834462834990344690580722477272842590064688058866871811336818465892368342686378422261128885051451466171876240895606837805042318309870229896765282250518598316010348157368099750536543562664666230821797111664275982669232750250606288247554248521953104418237555226411326971083103495599248766391622962190429184769888535873151802354110514912290144544108036036936739857183728542237095571855865689917668748330593982755418848055502329122014513123303638395297251729504423260613160737785840401877362727520645841309802307379887649861677008360875795307948872894534763816083708381221668715553659746121767195018708436028054153424423870772720417210445973192347592581357579931499168332958338172224956859833308147488367095126050331423043735047891724795655423215249607240992050755801292343968070349880517453547400065474871444728955114115110764974973810433026312079660317856075091997998914582256507142828229715914037860816090037981724751749046490600292205698176237267695503407105468506256850116288490024843785595411739887147938604860262394322879919560722438585002087029418916804351857216013528158337286954584703125694658360833691459298152088861145987953348582793)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [769323143817775160442369556646714385940694451006217817,295005056854228226041060954,162184314905402554967696391214505008733,3070244840157428127491186433630,150907894869622587603185731867889738111368883314273,37340497948865331535459,272038565226472660842094180,29517817299764519411301,305895277099960736231202407,2505874764828293120124231491178,212796772756690750714388075,374784418923954293264588397,430393531643407235837730415,1862074615858022673997233528433,305894244640800547561447027,19797890041790804217986280237178486,155537363669712743397447774189347937914,374785747035486605189783164,295010370147117765495496317,461828554846755158048349823,168165922333026846161007245990796729985,691528875508913310793031386910261880495749,1822466577016127052733388955270,253901135869125508853243529,2525695110135119790055116447370,680641838234351290371258073467804696747659,10385851611655196043942966307626636,3783299521305050719057461845646,37340209683300512243344,2505855422014891020492617424529,1842265156787323341012868406930,2505855422014873001692840205975,2505873560772702162530139643545,3783298310312817347042902777499,285340734711847580704874140,299849025319003227543576221,10142324031407546594694035724639904,2377115707429132776204614508193,1306833179064279535551787825961109169381028,308308849382854663074553509,3763488852275622205095306239654,3763492480381246611295070232231,3763488851832612105955277446824,232139437521728770345246377,379621450331966117467987626,276871169560024181851692715,2505885649293406934004113481388,206048595416975807374064143963965333168,305892916078840100493893298,305885389230764286928854708,165508034357877941549763662685065453237,15700770074212332343911093436341554752039952057,295005647258153567937765050,17201464286141474253042658635292347,302259054493771569484635836,2505877187107439153046144163518,155536227854774942888634960038787555008,91354602577423562093234733380797353001454745427720,20528135976995314944658188500901675,206050461398655715811387715161016573790,1901701993380420958878332624781,1355837826611247120556491958693208275296198,275663423106890615898808263,170826325158582581490940637689543663572,1230603282409491843918266367004386586009557,2179039251643496560531780018134,116070898748993955215155160,150905753736704127701821282953430936052896224911327,308310915688318925056417761,84416120086088964778120943507185508329,227305653569578170133159914,24502240263407307255064124298731500,2416720116099134307285116035053,10385851605610567035968202602881007,696982703330798950301011905231397888139249,25151445730569651220407800007073778,3080149578991026780494838079475,274510732585297806310147881850239229940,30587141486457203185341765692727286,1916655063575693999305181991629208116862969,276871759909884336914472954,15578604080488008370430735510675451,2416716485631804297076852039676,1257898212318245725861173305342,2525699947904541684425098731519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 117105258116903712193048501980027093526944155838934228752810287867200744323889221019137920661494559131086688898923031754096865123271759219480797950630719114911104479984011571484665939619221715809022446449124964258124427308246991053860106779605481418764532836563214488720434597296103953968460789269531925294613863248927830476066833715376424374105696809282855519320310320448493837868756482379714391476568015184485858693960442278340341830780318526902952055928855128598717242849103447095913544561981505412241300608703817472239796893024416164845711524463631047291175940227906335040404757089507564313560945379511899050817504812199808550964490147503632739700284747046586955485222610816750313952438522422372198869876378630553947248130651809856063145127209139357155308371706796837326497472914140620303405595454001448191461363615548177130440063955903861099288308910659308574638011473365562460834690242195229983652621388562221611932208040588843428976581716618586649096722799390446174627499378443131593473820234206549710591687260348348498951315940721085540367064907997081660012154222247862858295743826801750654030891046543378334418324795604295941234755340517189925163329630367192492626718224506069030672633069669521804463789929097136835384920311775123375872635738740169883765061049588003415490097237734206938557097960418011000521515640532012147030096098255802349579747927106343249214992651182370342448458088567566673661721748273634730018229288251601855016987893647343560618637110181963138594707333412908410174576081901529675439671082686515728433296005873510825474811131552756699218833571188311098860936528193066006140414626246002532261661569381528856677321734755490049785147647935581440557817832663805963117963090692116094778638908930806946806237487237248590721403758664896329652529579270769930809287249524430822742142509677943475944301622787005144874498609187024749751751218279328611180618786476263667070894608072753169064958653204728515890894846271284682455416461837989982777864371951623826376797334996388336928829198006532651212962956358611377305178396552574250477081330661741127825148526732504331412937937511337107179315309553936991048888262385932405589253050553072304565689455330697467349320207750497420431184826332639445596429755276115880690204856994045809187452123543741776762954162967988656931784735823251136777342684158106122849798042745362989407348720746013116905461458267420654557513958139423418137006262990916036811270983651962347450081571072813048743529597257944012941800504896065454427338841950739605138620966062486992138542130290429886309945812060326219770678311112378591298689461766173210555586222966451957498335155444855902990013886421064025545767794644009098236124908628254262410235121087049821870230547586569041619557372990684753044499025894815278031445300600928615472764912475122165782799618010649360497062608931603998479603426685714388439312786587625371663588907329377129905027659450545841611370434143268714299516119701663773166648141026663652884828567494674960524325774689533238406497058742855361906354733650278773607206886315911770810657717792980497807101106571251890749046287335934091286354305841611154664778674337545120474801897648)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3842681952546502449131768651776,146232605647891251157237260398805655554,227304768089831635495460867,3763492480380958365525756190725,305895130102515090966093831,168165922055694426847782988041685049361,305885831952626452662231059,257528946850100063522168853,1257898213499792219662293147671,459410260377623521054335001,295005499630151179220688922,388114463072884636310192516892902544820921236988544128011522692276816089128999,11107110618461406980932450052720874248516673585,170826325158582581490940602480206422066,212796772756637965832396851,473913089847716669783810100,95841198133,2525699946428766116524559081527,2179001770811017847712174940216,265991427082939928335196218,461828554846766162560098367,2179001772729515266772325408832,17039707665120274088873382851348301961787220033,2179039251643928925887216885826,17850382531872038398223483368841285,2505855422015125207673240854598,696982702600533162111968560114199327711307,168167626213910435128985185269029412940,23285474029140240649479316111663184,4090275999424091667344141688916,3070244840157428127488770416725,2991036020456133491182028398678,4233027589130396953784078759299296020976923550046038136068740934770780,1306841153458658967574555208856757248893023,128622091088706546979642891466811168208371040657506,2505894108231648681763192971363,33059844266730003112036,29856974723799454220641849069543528,3723878398533872686337485447274,3476289180570295207458482757739,691528879971449522330355999681588249731180,3644650234838854613822638235758,1045417885457652033969117699810419135357039,3109815400085126236027799543922,3109815400085126236027799642227,285341177433676756256202868,165508034338052766886329406259382460534,23193337304020768306852325270504562205015861753490145664667353707868350015979102609537,189999819328024708911029572467102479997931130916572254347622506147823309143947646988099718,24015403058946036005546125238116488,24015403058946036131662312263229577,3783299521305122741461758976141,85080896402679366139698865363563618446,86239034549197737209051734329979252795753684279444,5163145749147265687152754696900655860967540292978331792106758263218331,1143431753061891645018202707665286334998234207888679073,2466238919954514436863683600554,605605138510050872870511056527709496353425086527188446097259667627,605584246746155173723923065945734052298986481368758649852575031470,265995560126407549630193839,295010370147117773816504497,473917517606792294112370866,4209143639198070324807473799347,3723878398533530359980925165748,3525783811222792113366019252405,28883349732136901950712539292803254,10705577402894577955255964119807912333621076151,30505942506474107692912768907485368,1236219568611255471001806895837006494341994658791727289,28042221911050895466683,85080409565427757056632295203404030140,3783299521305104727055732285630,1257893376614985299336512184517,299841940742086534714663120,50825570894167431761128638486053444219821355202369572971749599,769333376291756500077300083435370679512209941937299717,1045415228786829455761797949068030960083206,1045415228137732917650324074786775141327111,75731663524217719672497119274487340461822808748589907410362632,3971543769230211425550576263433,4011157850487343594347348238602,4040868417629307667988055335179,3922026173857911161597739409676,3971543775429326372593704378637,4011157856686458541390476353806,3852701531657929866203388453135,3892315612915062035000160428304,4050771931744475763144120213777,31885849523972140216861078991053074,8564041564191484836883591034997231456145350931,1045417887567339584087673761923824240173332,1045404594313766638323340970448673308811541,1053660842088895054864968653201357962073222691227377942,1045417888541014099398050326985730058035479,3922026176366452178438856745240,1045415228705749342203498732358870035996953,8564041548904308061391455853815049676640100634,8564166793420803048093654938728425091928105243,625363248862378294901733566702607489763229765853033193116243468573,92451041015859833513124975723189467766222573543758,1862070986719092312114951921999,1350402613336522240233946066489203585360210,1045404594313687399278428258183578378346859,6302379020410908815320185596528302623780421329622828097902,11463960660574070591675624728141269594181476736,59461415775209609740936331674086731309069471501458323752591747,1499414649735376469548562663077887871796821426467519130296225191815274767537978486205155352964,2831058699944250980811945148938064612232209058434779957461110308152625784118518189,1719217691138147078858483749977055792664617175138510925011423126927507485015941111729603666725310028287354545848813202788782551802318,295009779797226828402893264,345588220208038449806145648063728590360377082328464350276014441897768090018284,1901694739825431200318865023469,20528264727594218314821373358252530,173989437705558793706791356781882560807264818412973947000713182274034193658186882651977327416895494115845769377984543222348849663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 35798742484981350349612508059386533724577849438616685530832535071746957328551156324138182982708536004068777923157309494924217618447075186890310106246372494248223662135967188956561594692696996886724946034590395384594630750420297203104268800986356151620363089425783703455555382130352809720787411609998464554000720800038343565909858673147333957564268888765161002668290931098373664894299529459330546376296683502878751247987721207850118290362753029333951611554643883149970312144408483236819808124674083881614781252825543428892177127276748761508737623071558912695383140507017915711020774148294338030191656391256938389701401781346763548148736964786583899370245031830358812519776159394388279602675211633583431558248435658388684222939263573981584672717065015540461479498975859137381426782346134113943072846926065462737912501905909527899312791819275022800891234602101137912886743547171534883540448893279871199328760064749716805854327452198172179225429526144643647966774468102045511869913640972138616805131875306937514964160292376704208784535058690313362139287494151960032209730443486035409294215952841983716831642813299032961293544515630756492466871078893609810365453378476406066109804401192122506722638062634522900937194387569864101199361116013177262233346084893125484916278133363775495576976335772699180991660939109797704828878299132471544523292390773407650980868936256627895336759707651102300051041904024448435653415748626711511309249962497977443472653292491632730905903883200986372184603354828598480269558901203378619602677131311369465584207320607046313519883979255759942660217289720599214968057176806839098342098047244729318686201642565842620708333415626642822695501394094711216263630377399738551027413940621534159917559001928689174681327445147950693701870442960106296989315133231878673779952096866395645248530907912708789228511986660495166120083764710279429364408654380771953106475703496189453639113436323268244015569626506446473294954178415767489768835874912407651808742147065756439821817328848399069321361466720221299359861755285205338403150435745174195821603448286593975057717856055299263479847278622525777201303844395824616071124112455864380211587424239778371534754971118681045881612882457241569240346329701562503298218249652162235679394848555587441432956414119168697873948804824651512322277425323395627448830556845479624804566668399846821285592294918132807536491662941019224071659393969520678186919489569563810361044695440212517783982029726889696886380255643891555079036574411495775273292820853570920823897910047883508987555871259086847898951525260040157725653640212609865367522475656778043159034405411627050960582491819971660659568357560828575526568842248904824557811356941617374190253794129465124325260590201398909646200945995453556490974556567277096803229950587019390168974799133353481507649914266858521536544034044031889691016039559340980994772001751065737710678318200291084172280999406707957526096632919112408807133321639709074932064395769642871085917452178490167678749919706372494125642315786706518024840466013382230629550171856236470024285696070720758933282137734886913753054242502771354044645329166301230370530682054681310080493392333548825155019703746169051555955829042096035456475074883287218377371433963201890630)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [232140471368281353145557603,10346969490721905719381015704593678966126420672769594934453731083070288701242934553668761172517502,2337449635572706761707644035711,302266581756288501005001480,5783356175912687723490484310580827963501645290987753025341879910343434,24015492194255641885658020816921355,295005647258153567938290444,232130434375680704342434575,2505873560772702131741129712401,10385792183279755500077183667577620,411048357058066157857317670,70156628412184222288647626676436686762459057496932,8564041554221706822344680990775962739557999462,24015492194255642137883793501070210,227304768017763045266858883,11463960651930518449504674724073201434426123140,1388499616923743398028569838906529378476934,30505942512520507732433790361707399,2109703727635435256167126377354,2139417916241204947792704414603,34676962010157618431142320139134680340442638847516782684428561890644042636,3218876225344700218411908735885,4129915469156669601857227531150,253898125888145605391393394132514775952,8564177685115730676440048972730814321442104210,2466273990020326920764349260691,642511599809138600658772494793726065517461,302264220284781517737894806,150907894869629232363822154123395178905048761050011,3070215825937757376390993781661,513810151120622790387409822,1017742977359174497359061725482584700300035361186456481,85080734143412214383964900943617303459,1285058431381535315335934931806830628709284,37635321559668350362533,268409573870074366037435302,276870284008211258962715561,308310915688428876219196330,232141652104034853771551659,257528946742000473761555372,2525629820613580088514552079277,85080734143412216745436372754591622064,232137519637010374876734412,295010370093037186571707341,28383418779336204144770321148921788660813791835419968054575556435547300863]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 60602076842244392278031989892076668399460350911850811858359583642606764920468205599274993742023114904193387614041120362736923330609346362214989536208473295810015820489897140784971232146687276474573501508035113056681201318559436996802263478144472785070418059169885723159761161192450895089131915149111492695033883556345557672355906222885794503780724388514337590743857849856702535464766911213230443151687169124998830205943470223279740843388790450237550294490811693598095191637577725988179212717664091603037782097038727752657817627099799759662670979781377524217268220024573038804336003078975330496233911400538951312404891569802367052063901038536247480454145793890186190497310103401326816088147056284638297056290852781538247821403820688187649012401331042894866061598790262253438992665914496620332261676566429405047873419681944597044478832514402066593692314146818064296890180412314419050196676325939350704136631464340806636725263549513117907852016166632655553329802766788181768157239635949798604685534067868890275282911538228392240763210838727946198076729839749815393872230893705643699663075248716331695575888038414515182380212491602729635668535350008951151201159047785029553454162859540157845746531292198837948883056106355009736214553330722288111314003053443627532648118091225398119298863373114800505776071390506502886654829224341042464299973294308288011106536266923615783034037618090225672619802639882555097329033683577808162363835713754262179255213985856883242103957920415687232352364770424855035914296630107877018578346628040761581524466613347420805350339549480664913215378242759766437682143805118360775806839373229946826088597515236201348538568715051715991975144057429814355845458224502729621163971092741943343407991908628981904662526473432445079062029376431476212815908301502920422836611165851331492773393862026165498314120998010277089039856730690986002271805992468558975444754588647347397103557640761800588811846612315979494441109090106372252900302916344994392981658149390090401931883969339516072592351804280939845731347832073282100028004647459251378409964718231628649609597597421782792679256875570001609583333518549082411128602243655776184087924771665056749396455691723550023359810464003900494430411259759723314833738971942352556587127616002459896073863383269848919184795012364781335585313282915794448091208887797749304671183121353047814763922759718701722303671819638038588113398339236141496947427497083509182973381306356885731237639133508002544717173191082917829522351623014018762333479440335000524101260525311138937454865316334392859198368151449908416873398759614597902477412593001041832790137897723154698583803251902771724667580270141155188306129364958055917336225669088930313071710630394292809425704666548451301526621553891782594369826499390435085681585210740130976004402591044739445401253444252488346510943514746502654897230179543326072106715385589674813194068224875352306299849060118195047917195266539364216001306531107800069130916686835255418776470949764)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2337507670653596743769121793029,31436566948994058134539,26714002281350650700812,1792741509553738363145053381649,315961986183655411831991147991732509683763528179264126610726659119,169494582143972959198101776474941957172,28558900509164714169720502517015606,696973397598874853084086703286658026480697,3654524732520688619256872707130,5709606073129982796464839158858118672910165053,29856974723800044570495393638949950,162181394238419629127011203428690961472,2466208699761007570070867551306,1045472393298776047967650710456218142385233,3065356287976622728783988425358282967799826607901048579286,251482546107898733072393433,2743507250259114192850645034234,487107918251196480882795312829464148236133204229016674813092242688,222469064811362123680359681,1306841153458589642932355227561362897937666,4960946149344821951198343831640851385959633457227615577244056458306822,22068380863841420196011771655824650,1901687487893935094991488361739,29856945013239101721368796059968780,769334107221220692549537698885552409810054974629258537,3367337155829752780159707653418,218841106508680543764784427,3763492480381408787072150283566,257527913670236370182448431,696981374102783361978372254567058719941937,1045473720985308705425324419182185467094326,475120244689819433395430711,3763604910482632965180806800696,299841940201654579430204730,769331549593355363469430842437095156314770576747308348,189996541044532215008562388061645870501869919654531879050569594879404663992408397289825601,423155766994518179855672642,1045471728684926727660488857547639225328963,154181860249070908418014879591953594271747194215947975363636028186749846574332634116957520,1556407395304938752057857281384009608586283053949795784428557355101262058875596450476853503347,76936867078370992386158272700443033609741529343384270024516994,7601752614930038711754403002675001098338434813252112000390,40640070850493656355331650413778879662930252351570825227280282709336991116,232516303964826514934598569446206166430625453165696510906307217515905140270529,417996727211579594574145464856825177030699537045901758634773390817,11107099728096193977648654817502880219724260835,232516856266315339384803064052874926840567611243992936854014815829494598477301,11107056167300605583820944257810848504052983287,694388956131313445863855745620158030984823230972105617446056197302990798865538051565907605716448284812799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1376933473956399226939129516292673391997031421320449561356328826646118094527640468116070684551636764022255021742466268547582863789930631701044249373028413338306119845223968206061055643768014701165152563621319752996159041355406212191156010686319115488593751437330672566022174372171757696066201433110880770807522646212180738518783577737370867982994907002453906244915124131553447452141436033763492143999822121468523476063804906532130580828085191550232773488959027675955493367584425324889913748472741693994835829199456042687050387875869357092929084714756213085384228328640625715342841957040144305061602960562361518014517669794193408052731922533642242046605848144959288542375290829688334975734429996325824631988213534048569477709101603051857451224011134284293029485488255500110628894264105078984902325272592114659723489753147517827648387219966429447953104666425795670511815845068271536981005721970042310093727043411915274245898490293191658762054320729736985128362584721806475417595572040474326807041902295828996521636210296212377175035041723473277487650803830785922241298738852139415888160427952925730815182369130292706784023270208059265586310704275365031079424052704820981870985519753755255800576632138347838622611471161434442064530568033436191210569840278131189823526310572690353763917612799235155553903039903244399301015088899331737205425955126178722066140606352934697073400386245615189844239907100146298604602471641352502858224766457944407234614382655920005272229283507283466471029905484645927776247737190165859734281192842667219285652048013679902798613867918782628477342458327750518478324131064117900195166099548222830511781746255977321002147239414202792866512300174977977663810268021253669186067204064762677714086432824800375565604153791280590708506087024477575388501108723907570671363137417218255744206763620571427664257797490381105157529164875086393226365345916086320758482249148795904362461682972782742976417956948889883455570723922850559305263746635132113226680147179149287787288929151968110576906893801947365879243708842931941157862635561155819637078140045078660793267857726853108127003031294293782717695131843941381894111228431964291489623114881025132715267239118452248400426548255860066425595790316760272571430250526084267226906080441641498171742735050443994643415770336546421243517050646945428539386268301126338263638543523359667328764523142491517821865474159555545134080444264062479886069894993784653984122687979094218004927822112482814697577155761658625073908631375921254637471514088239984582819565201137208932399369385369721808770012830133878931546440123699166897370930433694484401722718300116380476761569504230752716427700353277259260722194503232200140833039016750464104934056514581758802050587859114698400428376783915160704398712942594815404021169052777572542176607093631102030605872606054412692164461710465929662187969510350483531459605979430676433495581270726009873143119008093463103745684971157277870594521876169284497215148)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [90986684550984061440086087666515008580734752532177,83085918386070918423489461105858225877,2466234086612545340366073210583,24015492136224988880823779756386011,85080734143402544896157597950016792284,3525793483219698919139366250206,10385851600766894692003453246678752,301049243086313020036261601,259945322245334287285593826,30992789678531565876379096182630115,1901675397012191247867096082148,116986263029307291246060154489382938345,257527470606111626542819050,2931607644130073821478550382315,168830130405394807618251284175130732273,2337507665930563710560560654067,2179001773910124906287098078965,1901685068418946334281093359350,25151356648452781277227803432658679,37635303532075701675770,18986563948293457916916842629179131,2248670961509706490331322045985120718825217,1901680232715595818169282864898,11463868065882888740677123628603971289193162499,31436512846421143693068,1862055270683437321935680579341,11463960631327484514838478694064192000080783119,11463960655253588438966964406332719085126985488,11463960647278220464257469168909876723444918033,11463960651265904451612216787621297904285951762,93912765562613485465112017862156535922965194516243,36749967916137334843156,11463960639967466487440431867938937891903022869,31436620998791220078358,27747164064665387050775,34831578539479455082264,227303882646116099047171865,308310325320560923475388186,499298908349729660140627739,20528066657189261071789660187928348,153551437575069246501988125,461828407164722774384027422,305890554174958949322237727,285340291827831633759872800,2169098254481609867387779131169,1257898213499882300444222695202,146230658279083817792557353573640316707,2931588309728621241824291497765,165507709779858426111369846272594814758,1257818414802435851724675295015,2505875973606628843156866246440,3723869934872273547237672101673,3525799527848742913905338263338,2228549596708515042955090208555,15416433952269241792575318232868652,10385792179652536075982462998849325,2228556856757407233812298639151,10304702164991035048625535794325296,1045399276914926429127296552780604568119089,1208810588607004636663486899429303033800498,8276074915343749669611879468181299,10142413177600879592720896649570100,10142413177598518121249085675251509,1355841817297328240944187692590731202930486,1045415228786829446086997191256831389116215,85080896432375420562882314982115387192,85080896432375420562882314983457564473,85080896313541645765621162123046725434,124236203214690940100156617822187967494631274522427,15700938852936934795113574174210047139876972348,927948317252201991180957397785056097395277044061611837,150905709058991146362525255839478331828855159170878,33797804233626825140032,2466261898843615327814699460418,37635591797640520968003,1257898212762012445133373876037,10142324030199653918879105344382791,10304583244158525925768669290604361,1045415228137653678605411398568069415872331,2248670961509706489121953486469736703076173,7258473608660645498078991663895011946965130588118612911951,4708200487250915346026288688059634394569523413934133159761,2466237717670549623838492698460,295005499630151183516182365,20690375466127450329217009193068383,26046995269380353507308480947007117963619195357407043679036606290961448935482380658557,139213740638076182300108679804720698528489754896318,2179001772729479231376625674175,3464771154706204543100072311439592598612144764835321157141160241964992,304684728597470547852797889,1274163414519811672622768451036519732357058,10705577402894577955258381971483170388452583363,45609328225122188439125694850234110504518840126809053787401413507045795788,173702159889733599759269201880965708497421042796455337105573585858101229332447,70157119137484900790769870810821612426302574503904,85080896402679373814427116549086619618,11463966107086838174090522031710536336195495907,6302364036728338949193621246424435423032230757836441036781,12783594580916434611276623989116794568167051091255016341854478960100540513909912395960375598950399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 69971392087419097345908563727603366267252732938423134121570144431412420851757068599882371794469513853832876225525729072914293445761739189553043571629617919692226685085246334913929079271464347464410904560577392526057757473561273429483588754399463764245224333906122946534569017913332788807537984295655881927498502595253272387458720014206220953593878641851648605401436104570578495939380289017438899945291227020200564324680820988380905454339671697937091219299278862143397141253881583954838420453601799898083849241424963467851831686641363124304121241520959238886041231564204829184348926842381601175486148188833903162393071543139596890239677083494819720617651588975797718227330608705133403098864278970020116593211182032223655705610942595988424451951525804742790289264589717363672619577745028985587681481541716924535972171834279083284886568529425610005033094711973628406204800603554074554486923395202305312638902237610909509494444430934110711085604061976878128935241477217148236698540797233886920920110005223279319207869563579253006579365659526175617239279658263347690980947121324804206854476688959812915985310911986722247338457445310632575276806605502706741124193297210230075635420170003236555983932517984432334880163735768723282826805111507097126039714653789040644830510618681280906903772687716193916639058966740748531451753942511304944973369325472145990970397027701448646802482874431123937744263590705693461648048623923815731768907388056224111995029933552908650214329212897751372297601680403470705956859500104526463756439551230988940447434462817468317782518534921438501148356290903742433474482451013634816936044479288639595214105617231561088436203625961590063288421396042362181698592362071974670296174108128253530938667769982367998854025288408705237394388319533477215495378500551809768415715527086225519614872239500630761372947164720133265480445357602578954488581666932553424488745884104997144543731103231223305201783662184013973772220301090490085269087309099226474699000295262013700258333564580874395232867510720630751389597168516866899088815504775984471309813639361595622839341770642090234109200396893065703405598521876651381089753072255991093518480262366669232484625410242640255364897919400413155957681434121985978422474167493365388800445700980636349248415544063039958060722676572360587948603887960197475218853200090358260335015190534384361416937171014103525639655262957619954609797644097442799297156742796669137419354103528362454784839541836734427167577784285272682382165004508980218158719732363444908552847072171016987171723933842610275996511141489218954499335916241199106968586746957813136125334413031997306646748583734123650410829899878921577062784251167491075592013645881044790938127893869354626566297009539542539999034411927367896141153046651321023027213311576353400433406972864563591439005833099775631456135498957001581103611132999219125708085294135257488867657410992279437602833131864898664880958810414130103374890928510774960149673313517739542416750687999941499266135468299222388136233711472041257697540579270424753619707884077890404142506006157632479705490487635533915672874965606652658566139327950408495644538328632309519896112452303059338346325465178370156940871864060)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [303466651949645713753876495,162181394238419629127173348415149975642,10884005153190320713434165346983912170620528781,3525783811222792113367361431735,1306833179064279534344780719964689866959039,6302381995660458471328680538971697641777948666811706026438,2169089789344289188200529373639,10705648194920556830618523350124496852191553992,4468072241212074442,51227231803541676732693314878710135163221630068209919750678991,6302343084640866173369386284066711403458833347263681833440,164839850170556241463864134187724614117,218841106688824530467465702,293142381446853647771854598323204493695769434522487857353715455444974966743355928474626504812625667131247047634189672152406632959]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6863675916635348054257445101633052610755867557636166255863937646152445600229976678600813398031417419755154574838748294219111587381228687800227766961517828203886591174269917664689353809302919182316534122438136172207845388886607306253009948191290434380558166332994487349249408398130658063466181412009408343532820466845245850068216164302603367058727152066284236576626674963088192396703022102509115728287773633882121790922093782707372746898403297344589972991751710133028736934144930459123851684032246047337539708667690420716940764880277318355423361719101358772148278657448115906627474667549913994530574329672100518238875736737027270571317265310789552000394612641824969243411201507415650680896021990610481458234800688641776311078997214651020223553732470267236189858727476258940698238159190819359491661214244358051659731013417204248602265522137437823184536338821655273839803732831443211994565073690710504401989604956509840156419431393512829887168690132137683854697206886040798966377483210103325301368416409057283714731865296117389343269609834437831674760495672101111189866673001273371561994418528577504840050693317105248139567048348413553776432217335666778618451872469592576322475864682766417750971858395991289842734564768930054872346587764477765001349958240374204191647789522332772445435773062658776207690253298222804256668495196359157348866505116753024222409330388927176404257995901019691014498685734986716389821168793613618699933029161161630143738270806743142924688224280023881770317101055296752542184123397792648158497045359866217852382002757175811397242049340805705646237533845633349863699524487279277866868954298282024560812856026256222640979888677864185501747311964189321387620755835267894211096225086516917850317698793915191897199735453351150062214542615018435633258057650793218534427408042893243049236215201476137205378804566756556389933015215576385211662133208403381623334657333028704517414008291402034835703378181855503611500810634871934961466948269875659386898120028678791849785591200892300887797142279476449036284058337302565407280156437740252597166874667871692232726945359490877310250069872241410102848438362290448715409713620316189483579619597144985825159674872783798258415343797672699537303930285631962935004206144519164470717764012622839734596451696880101673471139025968853440226803728480868701003307985964598240191907209864891377918913259904777919746657053356330321563561545266043584741420135627860486783969341410122634228592992612170972961273222039758878637919011918550050463722242829578301772032885774427594753693899944755449475355830406713446173770070508738817835798823365685500129611136111755769404349229059792851577091473038812297166268268490816664453678725138807992437126578194155924041279915961312740068927698575077982966788980880647528179678782541023741)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2476177510334555939558418131874,29856974723800044444341829394279331,308312391463996776758848447,769311085983246826687006769238487580566162442277923779,1862080658273259230326254087108,769331547452189813133986968557670339725614105912191971,270827720116710870238637028,20203181668442174176176545661463525,3464771154907071816591743947674733469944101788265083143518735952030719]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 591471199179000735374182311894422538951620559800728927499195177569224463372123710464526797379591487172168122984693635917931782591750354191036667468799940135910683264025977911016648728262709600701594281261041987315692483826724924932660609439389442259723395358668608055024432666774431094177043839009452365835046086901686987678998400638218353265326763743824537867883190809617411078037358835631477849118710756199679329326054062134188005282363050070490196675632486054040830826724835125002416593443385686226826882429478719700884935711155959350460245637759683111715512058915636161037049458560919146554773900989848785262773081131304073993982168869178809453646383531211647803539059779554273738576732000754262353770387946376734488183110895837185413418478092062601282041525673821125429269429497022640823822437769703749796439715390402930727610338798134445473617113759473525152788246017597003879820262387216407819813474622674695158881726135493128061377789128977338253626162175321321556176048828659604068341391210609866959794542896748120769624143553243835459727457579140409902758228426929833028363612170212078456979985006935914873628245213196338441898054426580364495842887013040850691509549553597034453672414057333337346582951942373556169621533984187669097139806446089932001221187245624515896974040210450454860271378770409852068522085703287444192190350505188052264851390701604093511855651433344290669196892194276818867374769181791116565673728355220260852686866153998885882705100895842505601031604258663562637749435383817337863323539093930187378313038895541242366321581309450326157747143263395692213179934617692056093572491172298407138745392221046401275718276022150081313468247047029742212625225638008921660532017693023758971314357105278411712816578370171376175716588390703529905209001836226921261132197103027564383870868882364756033733411372834887823175018840619586904529579383844350055600716274239532828885140078410808034040290097338245565152438495596524370773330321660466726089942481211395788489546354104876682752545230915172390479817806293819131202332120110895646736053531907270944041790361213837266826948270455159454291749349357219829778308442591125994069643097177634189899129454466479793955168833417018110429169433341732037556693865466847283430669144436338162468591473595183227095339994078519872452379636630025468094702068397963550674183606611977419660302930715420362864645661796551382316102365853155720491576607462782502855001277301788464593770398972206428384063301542289263878029745877785145983449227681819334865355182030413000952506065100510819498410221587838474664138642036699195936435405543306816993937140353680423351651566736957258222674840641719988689564843292145182391360360185519351417142972587070826605219636806197903203495341777233758651302603553567681109029567576130523658577091512192)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [232140618563709448882531333,286548627387671304760994848,8564101457212512303560775245461622608483265569,29856974740725743986942751649836068,696981374102704114470388257062384223169575,155536227854777360888154419647360281641,691536856150888963730401420432914172914731,605605138510050872870377290176118937993670104566294822225955826830,2505855422015269322861316975807,249914985616125770868377612486201552075,1399368713433881251488130330810549238279374,10385851600766451952113692179737808,10170185243042041589041686881784741774662872273,295011107998866309462502610,286547594045691218167344339,1306841820668844905797095334622781094505684,276871759909884330202279128,162184396074659886682524567770393521373,10385851615281973592885236000533766,9991888214350969903583118857359853299996994835,1001911596980225380468667250389038479322496,1941308821377711254501098433921,1941288268015374266322330496386,6302340107927852360006672622224576360780482598346870271363,168826722782243069913791975946475449732,1140479158839642208492249178319502439657344572432559502,13827757945297775428563046353684904472483704209,3525793483662492838916586089875,11107099725436439693977067502031256528483265949,11329932926262807292132083681948915270250507686,422944693088189767463938934351001555059226139057156036020397190655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2377883506577095931267248620082183237124613799136887210059552334133103499033890236097543909366405604357381486124800779237858988302791504277106012783716292608910172611829222301517023121093024274629657910285175270506741233376568212077124246733036248168288918207752833038011620980789792281303979653708768005507748576949094820355481905451368407925077886575049400054406813524964940534151475727070100723701973134639422774682230541720515390178029919150396966297473287755907011979148037807031686814555534958967191703498206849564464175525106281244163211663245055692026465862398309072768226511655200248950685948414428092410590648542306601951283792360384541536452788560214577368780115538880518414811057565271450622146871950593717156574549757703970950572067420540681863320516346893099133593439920201713716329531983832736276073141131790483695730473298961546926968842176425612403551862823979365979876112587318729031128577224646966595177569438718258482362942611822176730460158489317980299688488827123778058491202913981895504355481008693335992879160261894361550807274335249925858712592969656541065093215910851642383644634003536880812249850323176831327014384809525914742731248016288817173082214572548762142424582536736186826096137541405133676760573720235372215471054702257002289534393951220064924046438875115431352409372023250159462344731688706194128489296227141248974895594498603281743250089255872509921376453461076003336814367135886392012605441943920858346572664805571259364231494263047604443958615845632272508792027203746962405390289731624362943515199956372938408064978185476247139149079842695154207989693616326805655664338049829810391660792007502306343287130087313907208437721686811195759167249765756312604621398657794316140682296905160750953090449850723691729083756141048938823086750441613809482928885514463493364052322180640418200295997253014415145810202289284703436431233860663436905480262907458041790545052442996855666719456955964370131083939769982820740060560519686239841987624228331192397731079604125091812289098725512705694187429159026796900076002204169315820305413228312489665530704886808934367414122060595816167849478618603755847511898588457084060401320319982093175556933076485859390223068991158927603770782871400197226756588547179455441465421198259688980137451344943462719576547898115525270176090031834373873648514786657934127567265238112872387279334439430404105208980839694779360040828838685121084729776149483391440385480337771704660550686756151547373167192670948879649411534270622521798944168377235512617821597841928330946799761840087005990192780986179387296614410980314610028056731946406306380140864374170106049256723691746620362496620673548734788323926907452338036854055376331659760442431228309356238686735254327399623098708434972363888415317134169046744784920555432562570929878784822925561843352125617657906158933268568907812477726032080539755909049218396227891472132822944503743471138285855309896)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24339961226686310358480019850046989,166173459780896683451999504693614685712,295005499630151179220856339,295005499630151179220659740,85080734143396498348309954738367802909,126956527791928646121485610054037188154,151546921076557315087465407751392013885,379621155166037741365800510,15416493386689754300513593473183302,20203181667233248320511129235238613,307095494705145344212086541,3783299521305176819833069088534,25477222188486942923629927127133976,4209166608049926446531474501401,257528946796050266359771075,8563976214690183759764965606263517004880293829,686083032467129923242922346385419213615046,98524639175,6302196418567055105260195402042080673019163840467229257674,1257898212318335824243342094283,11463628500450355073539056696031716447490453452,30911660023189931432540650705825741,2505820363018926587807552942030,3666868704901923072204529734044151641042544093143043214626471914188755,305894243776030252389773269,20527700220892117949340021455597526,73923858245385385619517095773011655944573661146160788500852698,85080896402679372190807408674972676063,29856974723800339592255804840259552,696982703330749425451641064552421783810023,93912854934374333580390044957901200485268388622313,171281256574610491222131291462581563512534756476967002528961026741741112190102985110346961184031838086897317230837711841204154367]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2336203597746662079177348619047143469041011164691050879744842403509464970301857179464924391754400889849121680703686269427444767044416191436414754580732936986651732815454666158642821972307995564648910010490708528983819523420443719130391706297904665905367306908549982591149956627636741443023701355366118777211956299439480312483577434252892094659323904548348235737070824557091299315602246815769745379316850789808439950691939949619526165490271918166814535362578890068478546977753829864277674374379306239612270227796646763168503384267624754763270433910539061509853705733504053367508275799523437310204606320605505153069199409410479135620399599555636192556771452337104984407456868369781144359315826002758830633122154387649501246190979829610906274537667196906597985609900672291168042772701275611136001055551052596033824730881411947963186530068591514765642517821352554605781944973636472818510182451658661501474946361254669437588493051332939014864165591351535395432547632716013541675021639422355316906137493259875467268060644127165369327163249395473432749037991093627240085619993132009176782630391693009360133986081169627257029599940284456078247397802846109839286480677671199755039938369412429396009646177153286097580356489548359858187083229749218790144622439978472799509733483626401833782176867455046152076778700726538034711955178223258905368645330902049967498868945037174031377453837928579177238224562006300169946296667995301412445926115042193488889522268272348495075092670970344746126336849175889092493376856843464210773501432580241355866019139182291667609689527058600519902641482259556473205099459554929304514058208869206382820044289161939600534808037949039203063162781101056917478821707440837127897634656291622881792375331243862127441353465001997920579421085240155569489908134230473757340162688258610826747240434588521964658629128549124834138286245180997317953921781874020970427410529772071583944384950967287923873744330751048199235177041236392499507444768824417922592918353044064680316411405943524179324804716284315683141178522203862008893485562009418160219906472639094004092655044672483810155077819899852296501057474369004457265425172751663605678562389006002965359416299723030677678891519380600446789260544762799152402707555300461185320282566141513809116595462510039242445155746439095853868520941131416897650482101877155414535574509379135149108319265886183629008076029196777080382676128887976305451465985361416819368966861761540001026288450984639432135428490796228367568488479790384050174510622782260631381253568633204052011964695369150615463896707996012613152989084672242563357135470608133662261771835776077026581181846376917980904276078627066296685856541890969591396927467897243773752726600784452478725717077626915961733615645109234968549608015240889250142490580805334553696074943577306044301603924087254181405837935319823518573320213822909664845760457535635262636265142285329136926418656470617860767424795384431224389310381155104154140182656389622118170146317)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3783299521305122776650426036269,24339961177118580614634365438308398,270827720116697672877879455,302266581756288502347182240,166172810664551530611238906168535429281,1399368713433881234562872915559273003790501,299841939787457569163849894,2179001770663443892922132869289,302263925118853128750182570,307100218206544118195171500,85080409535702692103018822832827576495,37339579102378276303025,301058836564314606005334195,14006555826428095419675884380261923514299494581,2416739461273719648348331487416,3723878398533872699523302994105,3723877189607710771740029989050,10142403245062212829662548412051644,10304702164991035066639934303809725,2377115707429276911183899668670,30586903716127367748288533996122303,24339961226686310160317237124542659,10304702164989264179208858186854596,769323143817775160441071462571835359707258698827575494,1399409258376436026356420543750329687388360,24340010744287881575528233358897354,1350402616338358482909352967107745107062987,232139436386788674066755788,20528274684314352480884928457846990,29856974723799011120373950611501263,3763492480381246631096749011152,15578742752744655471068462803071188,156867484299498982837296319194938224854,1230602618687999219108479152696937492263129,276877220794718876200480986,1137989315717761627991279716279594562498779,304677644092602646525292764,85080734143383199721626390246577942750,2476164204180808097878546821343,19797969280834093634738913020621024,7356864657108652269365480748969000631875487073963955335395,168167626293144642125332160143993221348,3525789855851890149130914541798,29856974723799896996555999982039278,29856974723799454148540266781782263,232137075798055372184137976,1361291649078012085359843089529713775882491,2476177509301538271429878001917,155536227854774942888544888046240149758,18256278320419099347183525222592768,3723878399419406447471489757447,36749283285416058597641,2505885652245102110209297264906,2228539928253491229706305450252,37634745028551598256398,227305653569562776970375439,15254224195458713541794656292778256,162183666115914681584691928581572014353,308303831273901293109588243,3109856503562993133414639055125,85080896402675740247755807804422828313,30830530399284500837738257286869275,143573987109859426045422723119135863070,10142403264401188930617701942735135,25232436770474742363320628578234656,1383067065187906646401663890903797273211170,287759176754980183470485795,696982703330798934589404045295049274863909,11151728411836428678344911216620093459555954982,22717259503954093588206726867988777,3070159005391055660314035695916,154872667908280402805104934551107154224,379621450331966111025312052,696982703574049205384822085774369082192187,680636520592132038016979820284234238832957,85080409565408413800796561580231373120,257528799168047884085932353,20852822949736596839897191621734722,2505877188731221047669367517508,11463960647278220464257466806933893996696875334,170826325158582581490940602480206426439,1399368713433881234562872915559269514129736,2525629821499131894841713504585,232141652212086035491205450,1862087914927247936883016479052,11463960651930518449504672362097218707678081357,11463960622686691235919836064116822021502185807,2941491830782053207821417984336,23204334450932379989894637319303505,276872350151616285113725266,232141652212138812049338707,232140471296223737095270740,232140471224095774313165141,19148496369050663838468216095912278,19148496369051549390322921769414999,19148496369051549390270145211281752,19067366733056565541563028217409881,15578752650219602876309153001124186,37192960029470448071003,290170534095339431124185436,19148496369051549282183754154389853,34535439787401395220830,34535655960183509004639,290170534095326230542201184,30107680711777067643233,232140471224161745010831714,291386101679608872731816291,232139881108455788981399908,291379459914956231404826981,286543756420250165801529702,286550103253245176680165735,305886569966517757754618216,11463960631327484514838476332088209273332740457,232141652103999644434313578,247858130048466844135076203,232136929016888057851687276,232141356848038860350173549,232141356775963674126201198,232139585888532598009246063,284125904961230863244603760,232136929088963244075659633,11463960651265904451612214425645315177537909106,167502525477800362327216208232658153845,484807589017359793157976441,489643292295818309856801146,494478995574276826555625851,37192960029468032151932,2169098254481609845396737536381,166172485670591416561054809473175433598,2357321966164867800048237687169,127621060600761567122745599630171844994,146230658279074145205246684014941974915,19067366730638566166198817048113541,152213238994951065304191844542431244678,2268138293327772738289067766151,162184314905402554967624289635704156552,1901698369406867165797894467977,2525681811507679491046239515018,2327604149305917625493532062092,232141652103999644434313613,1901694740858520934814718505358,232140471224124361615487375,15578713042182089272425761780150672,20203181659977184393423328617312657,17282514677053410013820765561303442,156864482185944440594154826910047547795,19797533475160657814053705651466645,156867484091520222305033430161469878678,34978161645170424459671,2495990595001978371716375032216,15416493386690197022331776322154907,167502525477800362327216087286110663069,20203548103529505638939644178870687,51629113491057069754206945857921769607188369911420437671489961,20122418465115489703475776383103402,356661452138209100639121835,2466273990020272877568820818348,249915471938308488546863392942776955310,3119760032732722245079463244207,15577900838654786720336648629006768,127614163531601055678312773031934702001,1128489725652601117975966919561497952188908812475806130,127614488228432588200351466005399155123,493270070439323704448004532,473927257325489637652705717,479971886423562783526236598,493270070511390095652696503,478762960676014545556222392,484807589774087691429753273,489643293052546208128577978,475136183217170658032103868,1045415230003843352996321075293932646805949,15577940457572337426774320805458366,127612865457386421971531758788262638015,15700770051611886245980391699095934060528153025,15577940472081513693895267054531010,478762960982228530670449091,15577900837447484358381668963332549,127611729563209572565275752648602169798,73926408509527694442201056704880285000334638813244518892351943,1851263690213724078240344193877598519570889,127614163670260012812925781173921722826,73923858245385020244096872681988051324480975205861269779558859,127614163670250338012240014369685287372,127614163452362010765636554326209245645,73926408509527694442184727804701880139098445539153551071424974,1101551327785631799988703366711909412511790706126762448,9220067906450640319957992560607993920520423635627527287250,54640601648418949130244996160439837211490524382917401892139476,127613190015554162245758587489891791317,127615056294389252417695153436982522326,8337350470526535882885827099392910608201829518679606440408,574732601274471323885123275316276327865635216873730521,127616111167880917784398394734172123610,127612865378147377058819493693332173275,886067894607767685547181807009217507877894979285365215,2080011867345974132076659447647800379879905,89893234766345910418460086647940982112835218092516,307104350277216626987250149,691150483726899796475744159287423042948152682998654336386920133101,24015492190628864552934718363152878,4090275999424091673941211460079,127614488287874265662590552745855300080,10142403264401188930626498035757557,166170051821054269872063601293450555896,208713946784002256839533280177427558906,2226935420860184514475855400867840923939325,3109834742898240070094595469823]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 27718302477662547424707928476101588727418565668840775845267787223919905354029751880112914361418727136314015110442311207224899106783382345088006757360343565291488587253100606885947167997953589795194346054269221144944754087051433777608058070628385720702321428031823258424059497844117404534859565114959584421802471063882995885678203948987780207328366899953148688969713220671839046915292035373351163860721186497109108565509902606314593555052976067340993522999021041701094166758160318827311367357879256166603039335032113329321944511070279791804819303849874930383601938187701384794768132842878031302851093405942847019828236575599210289757131852714794922157931741377829236706637611248449489858321846331038933274892923955638656065237769837921687952888320119728721059898417163637015798911324670605078003242764187368207708559683061792554652558867259719974889125552615555945935635565465314301284238081469464553807894380408503917629476020723098677110518789745056493879895202666762240957564043427076318344836420987292484496182427695129109793457012782929698959791372173302054561916196042602540102645520753258912497327934865612290843034260997802441131305325649107661615533590236987920128653558194147785435865106821017817045419466245534328945196340786866375807120316715178844366947444008351905458311858338854410250827774843602179722914461041895177122290170388424107463726039476706391912931748524296374546347382883675901014142412414039380091261980521790191547087797757920064964187246777116185446259853119864283140264901443945589884641577379904718006888842221674056918388760216209471507218111961686832308979613303250435380735275493124457391483281279321606463367782117742388494953206169982066252310479311692716911483971901999542996080699451701618355223187334554326447797990067245618491681789592291773890273726126067125983838166935455982156034890636125649854432531059242061825463840126318023526377689395022497314432073098055807375071567497001125197300550884274052749419008588777156997312803772586775710206384421345564938193810363115489866951135438532881443829810604171088941797194764560854832944985390830143488604773408670181924691339692168959490412083127228375291891072868342345325404882681078152592568732376130300662448852738834101085047440305256782271831444059621404546769889012640094632561936221589948426869067085227217624004171130597171898037620841024674523930665569476336065128285636239690260556391074954406623727382031372841188835017144126119803959649412545700075838535188083550444671233854484883987117519724719128116190294292698741713706621460414789803871974787496382242029744249019721968649384699586256183174533922075125358491485848441758964010808268235312646065443856648233653200467580883330542306510568236205730776806069582893776393130744044063547510716927260555038407104561122309000468119922745811681705446309570770809355117127161100932267601339087630501187492154634828226437356983483128321585631181149663531382258018707357288002660213108750303183695869053671336362471939528776447469268255392427116065336011985357029365860438570992169085034567208326816784600515535819230191193556731874047638334369534672197708166361803785048566367935614650996679108749794529684910648933401998657901624478233533320903892695395684689769368229185120209910781969528774289569500951511989304334386964992164687148346736114414828778895090379386913071554020091960347082949382010054426324139328372282384262970954135604573891853114364451596215877475879846168787360321335465069613326105989556156825655372124591186700228747798446546135023553965899123356760624026890009162363515358174171834430501341140109480652021322010587245504411409264884636247103718042314586906258166347657893593376484657781098232743929712706803301937851118965315546282800130227985335746990377)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2179022326682076018710340088320,10385851581423638838244436716859909,245252951073917751644234977377365832205,10385851581424081560124197320831502,82218031609713181866742317763983720404512853602840,942914093929354585170684347232398487802884969391895078,574732601452948074177169780344109969943006784928068159,51627593042942016946110905401294099593847830261771313834406469,85080409535697853300669314743524962886,295012731564574978445980231,17769292516004859024898828516995657,144901105754826006109971062850874389066,170826325723142483706913526121560683087,2505885652245102108008663396944,1045417888541014087307906470913724274946641,51628377794402864127928607905991741529680851001483004906615381,127614488089768795952467535344506647127,310730685608816438249796184,1045417887567319762537131455364674858955353,232140616978440181561406042,443704111907190299489743451,3783299521305050683868794794589,2466236504464166564022811505246,1941308821377711265497288454751,19797533476369583633666135802917472,2436561008569273250905637696098,3070215825937757376390993588836,24339961177118580614623372737950309,85080896155029703065822422508480442982,10142234890049179077453326530687591,33945864616762796946027,36750202129710532735596,37339579102378276827757,6302277235223362233822976196103737565074772787806631932527,302267762221753456221336176,305890554319074137398358641,301058836402119036642308723,284125610047548080298373748,15578128664358026624839021598552693,280504588657459513487667830,769311086250861218903832446538339925905617853898601079,3070233959382329738054484144760,2505892905800091855576773014137,1862087913304042560185091043962,3763492480381408760679576810108,2228549599512852503118748758653,2109703731620454446423601918592,422944893783671105808568784527410049597493207148124264286815302273,10304672444756324963756817030623874,20528215268028023045654385540903556,30507259758094297359845538634445445,33507134947786305012396238086386310,164842852066229718428332432609404695175,134466714812128183962165196836142137677095854682760,70157788241512612778945712318881369633724371546761,1017742977359196274766336286122419292562112612369838730,1399368713433881232138527950439840593785486,301056917940763960295830160,276875892503018385898582673,99061641874,127616030018395562831330351630654780051,153552027870888401300796052,2486041130340668893880459801237,8564166791426555435939602675299800508223009432,244588336937356662952553453684469838489,9024180877741112590006032126649421681012641480494059664029,1361294972148001547649525294997565167645342,23204037341696174039784774274167456,691536856231860154286297341609638661763746,3070244839714706269717056500387,2080014540567569833150925644613477519569572,15254214270175963456093280316830375,10214966463680302749065745340443648791373034154,455783778066649628510499499,3070159005391055660314035794604,14929656102436279525083733486219951,2515792797565920545211183805104,3801447146244125362,20528066697087207410053971615691446,305892030635161947978445496,1377615236238884236636744778091417317683906,127614163670274521694351237299176616644,13203641920893782702312004390577990345501225674,3783299521305122719464814523084,2545505775769932955526655259341,31731660751601301828304,51629088788521821942815680361321542126242599745500618135941847,23204611749505902407712652103824088,305895129976396709213680345,30505942512520507678364206554198747,1901694739825503257912902955741,232140471170105378160521950,1274162083182286819300072355935505721864927,34535655960184314311392,19311171596153290128352622249685731,156867484329234935945426469988495012583,33945864616762796946154,249914985616125778837641376060657119985,11330020038548739052325535355869743740246864630,85080896313541645322899304354017489655,361497155416667617337946876,2931578636551375060898769285886,430394269459054414750069503,769331182478248341819702360533691923891516049393496840,276872350151616307126088458,1306842482686674560739539740471879649374989,2505809478701620937881320567567,3723869935610197326985517904656,36750364191117461697298,6302382017951302460230340070547091016502216341046936515347,3763488851832612072969928618772,1143455502731183454441371067261949032744701708780647190,20040922394031845721925721826276121,20040922390404477859130102515774243,232140471296223759107633956,282920816586847323932341030,24339961197672090489566136931365671,24015472386006087626070777938883370,1901671769496862649829161972524,301056327482821820817912623,769333742157782227170703204807777353984122275731616604,769333742157978236460270991805595717407655115296650196,51628941779700300686697284844281617904473667365614078214845416,17282514677053410013820765561762793,8564477174141454544058284523454543496356475884,769333742202683172696876203381560019833611095844893683,20203548144637706665039233495872504,30830530399284500837764638854001657,51629113488062452899533733745690185655508065452656814398813183]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6589099760805393926896087313707845738088045652111716328100747354691685975784129044111196945008696809130252795153896410232123022464952259204214238111982862785593232673178435071501710627080410189875572298580890685647060355514745714064397787174616615172116385126162070331451937523829297448059386031209831071105027737104910144909021326975055075094536074221482293201594496945614747789785703774281471608034342231826402002081001031721142718598222694047669979841947384107612060363339247167347167848095541029064048387784726786780901419116617314318837390920028241220319281379412310517996701713391004687623251423609226725136366636225063343493486601269157790578033549357364890562963238772066588844716077396652685309986580132501033994422518849130550699220223998228924686345492550545255592793060945755712712731985642613382742732215569466564479119582356777023292358460817687390122260313948231458763098708815330270634191343630820702966914827961852764393176771364830032806917643533442841690625155673785366430045008188070413900421638045621327756790150167014370599404007138701643360155595158974042660727219939815518937240603871203658806224127539926728960140649496556613734879475944746599700918289401931719204160223196639508043382100744921752266394549609853007774899778170249476159156427596168060557863348200468269014850220385241144108551830239576773680019888333620519640288474994018927439538070507648207736896852917688999889468485223683405278533805882184150524959845274339131962741154615546350227654565781067906026982822108406542877368220041780186356520491265042929740619844259860953623155776915664156018453939061453811878288812607559462800409836878661345597821721638379126760667139783982833782339259230541360008284151162618550424012886416947383806896316925767256545806050465355997781881020011204219144028148489472338326842216518245506427217227852478412784955619342467508840368403480656540951035947825821253540312049609077319061159608314235627188798488887204441248707881307521178593150173473570295742437307488379983228012578137779455467520941171968376692687296484264323871830420630453671255533213966377324739266134273330858597980640843497506618031858198962641886937170053009850657572122101592708585106896782507304675120679553056269693316070916378872898256751916613259574163026993760303856551155104787620320715189964966028529168148160209816014479543647414041616620404091174970693129581570087912681746934420814366858159850143565584040977981734635244499470857533073327917459053482257560575193522981030755125542399138868425222201816020039889748584870252335310462078150348506452979980128170331989215557137707946209069126753645782513706262432229831423015882593365996127311890503620034518575788923153633577989084630187470016677159155052524680268025637258831132185235532274937145895421820882359977380403743235458208203488627986423600852682052858416335958236488567910689542087992351680061585344577370156823759549295905012349727924239047838095956063351600307255498367482459799388977388359835775536007779018366475000583937885552861776793776590649505491773760849131650369599044134423546948420721255314947584155160165436365172775311320133437187858116447689058911158727413780080151609075164011906034382027225197066869858338220003148046001345278052231751015809601230866735298938630982606787220767576717166195916984655312692910186213410812021192982003922)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93912810321994900777673731055636884031264926250037,34536232493511633548342,2476164203885642158507863913527,10883809129276729854930277397723856292332057662,1045417888541123042958391472667539313538111,4003868042660998794340029520374969110646715028259746096362544033674315,1377618558740758251260843593342763967460428,2416730997464690779610332050509,232140471224124361615488079,19797533476369140695613616439702611,2505865092831530471319061574742,305889668929450179017225304,162181394238416001906830512773964772521,6302379002505328230541323578550295926189130532526564357309,93912765421053362370010037558239577987700753740997,15578752659892632746753076316091592,29856974723799011426673701659522249,1143455502731183454441776784789545631528675838464570570,305893211515041631793329355,2317690958323325861345359836364,1355847134777426868172242540457853871731922,2317700629729882789383269004499,2971186667128732985179490137300,2268163682245922360590442968277,127621141710598986763031004286020891862,1065633463234273643274803904032114844185176068890113239,11463960639967466487440429505962955165154981081,2466254644403037800105506780378,3109815400085126236027799712987,162184396074659886977672723665241781469,127613189946229520045777292095541130463,127611080407234622579482164292705465569,898016762872008088191818467819573811401525355369542882,3644650234838872560057064109284,301056475002731210129552614,18580796878912343854659841780233447,17850659869130892147970825136780520,15578683324368624523270720794801385,31436620992189586912490,1197921552703275329003150310631536123196651,308312538623541226846041326,15577940457572337426820509152195828,18580588895314337353836856132777205,276875449727126210991502582,8578349731099852607599461137595642705686318499381509145423509174669105517795081517164680264103289,165507466272100938962866300661276882305,232516304018746416304742611744603111411319867534972853617296111533817420821901,1399393304963109569769270767511819278136793,18580588900150483408207333042435547,8578337506397135562791305592170156325273709072956001917984657749300891929478247722669483111003647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 60261373328601118330658900355768780437009118700374519491424194274041704978400329005146709293346506146251806856953938226832439838179689975218172045555303526653066062726871540446656218993269334565735380876888148585782235125433308718751851794867640997479813074873944267937526366109245533332122386906605830681746247113853582072961555721377550970341968257671827296204915280560684436282911247549042565206753186095056385489073786710272413353346160253244690773998812504854400537008887383913700452362459626585982475226587545951104908729399117814997322868480431145211070137187829843603469770543052606716102245541379734974217515600162525578451832319309143919697942052324072830903884989851951526160237624514070191719278069218446506543737450513707151169451718569174879499895035346329749967107756847373723160362920260083735928360037625315488198354940484752137038689533338165379954738974046097584470285311894736002159273998446063049804920293620689116468512918208343697500289545168653132086899692085752220726854369799629902315604092521689565173354697266309317874344821241201304340733473526729227701068088304820935765819196177887721695051443365456234110866192599356907513165337347891619571851476365043759656130792491549770955573564316626359915961986500917864493893804548521002198063296442191030008658599105376958740996825079267861749589421413047373030104080565472467724288873729678579806000889204748470103584814148821831364542792887369180883995935440704822098985708668469642117341304086473440888229515321755322420147800905870189598311622870268558618830399458551858859055929942105415013769382916488973513719247081300483133323155433037707484457292908593390460260665025189812766404031853307916184305435876312979553561766642256511395427139208678033815958925321556870085318582503857014338012446670887300071917707593927266918857043515472595740136598844812113230084434845765068892302249549828624825135608801676302759917377366343141706774368665607962482469845651985149984370433473056819256457769460711198339918098045695449657446159544236544495149414799590865682875920887182922733122102385763986583416781373722106759514260897749659342143059155869795069680249453614352448972281001003452513093549632394371451389919604889544836681635663161128569417116567947033200042927394517610395104794764057068279871691120841395847218386578382217645550609100440555874488497189968981384151358918536515968485991930253224310224212665485210122894281662118187005102422515443395815855464770540387745054885764456233041422060283842975928643307777981872460505302517719541683964147483744942518545898918324404723650127243185142506055790304650828908171881618981203253837691699586647698976644683007209040711460603557158953686628717957491165408621456339587890045021833032540632222824202962866758082892295357532708708431313452641021096138009256883872031749593050884715576731941434215359729662730457639124695114121860624303739207683682900131005608424922427249892320869450097019945949612414679710602400238249)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11463829954257955864759236369631326968363660932,152214456147506048331223300772145936020,11463829968215498857608169888574867413348431622,2505862675569754654075947464457,769324605319412491344719833050768818953471990089168826,252568897931919159744657111825641813948,422944491926560397791505777463074339384232212964302531071713785855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 33019996919191151156485488993013379239320247945411079980880091447139258396225724297859634949797746156187270233020703846581652598215186373877864746603200186453491887497320497638783375859335525955962984094982224436346860627603772391487731311691043550739204117295396127622063308733604312560666785495495378509963514297484632261098937027249472419390683280087861746857183677215700693937735994208283852227459286096586584739562650490244413446244292370660351061177382893977263803593813328156205160817989751748907819705795401300517436497336621827985669545994078788348629324031941667158013958469853655894242737536128524079128939352012718460777878610762062820662209828437356261914666403174359868460603461777245059403977082560382811707501563717876595803714415407638000726872197786408711647891069159462934652071871625621825259228618235715174225640253359544828952114047894233805748503305048205461213152847862769482670324184918455144897839942486143743748605195079311776532458560317213702824621774978377887824163952883413799742166701818426194516690724572717848547651066358358486865350772733893960608200388094060428002627218967635322896058750909726562313115956957346022978001173473453400088261109004720112262241481371392308939175864682534403470921244364189299452283002027497844125016442611293032227328796271646077679763616728494931739142371564334136337872812976266212405901400393072084604170583157163409530499268365320995254297284092041177860154594121881986814084257861516579714533692837489986653672535563785024145110412712717541235096012749173629432057637642881552230274053104217765696939942970799862207589852924862376888038498512954008659775734903905043317010245314831822849166683801565926556748758966458705479162734632543808849380753696432622282979967204086232413185701093683175619857965885890524069797495803853078883631908216523083116299961840234711892364960593245897632912536262504940988792799204981449884737529328185394867687104939177066563061507318133463053501826973680268561369788497312228261342816456640209764038957773579146464069394979368721448832032863072626893992077913554275973103057910911325995254179151382682716314902046662188240169986202618718964283396143778020412752603014813980879823542767885755408731074248284874959335917482390043609183121937688102893631508393648999635356856761793726682176965854506561159381919882388890814530229034049745713583512218498346067152049167584561148912888348159459117908107790215058114487087135215335139249633184199378086592766642027717085170306407043457091407911309449349361296629196787226510919405197026968298531680514615184278423873442465943312091142281110663705764183252348054267608649691514142587570258435088430083669806041361526445388619918504934182977509019768366255930524004339494896640958075876598222280)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51627593060902776968644677573407617963397086825648573207853118,51627593060902776968644678902879091797659378422535717383354545,295005499576070600296904888,1399393304963109569769271488195513675987367,769333376827235728346538344631862304833836677508413864,18580588900150483408231524714166697,84416120145490741490026515558602422698,1260188559723674671934364856853163904830174904330041775,1355847134209430248242730217326468611094962,19798018800855435240626029580007860,28337477783860356856245,11151728446399520941594979980969392207455861197,1377628529654716470109885565858413255506382,745384844775012253702118740897755755802167116832979421,8578317134047957855494581580356326439063833647650601826259348884698616882919747257513017227917823]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 22443400891555012739186869180338988500722577031699114157202732715156927834906968446923783811441422628859027928352098043662089813066978235837928940223324460957657952785257915948397162091993774499111888138832537920659771239330646146298011780687738499569079066272017615859570271571245924184660681472393219538409515860680595497669546200388504924299872766322490433543379695334841897004927517621139682287262579571473623792299360254768088389439247941126276850487695989412512993376989393736358439334557621759695056274966134843530535969434178241721015787379162394654154563591606487481429965378438184352419160207745198165852929118849372520506776628430018969688000147460431485650756780700723072975569757952699476293522091317474823200903964134975477000588898925582629099932326361756108133740051406355075426021201803419217762181410354342992207912619873234288190401361229913009230492495643458831122057661276570118661538343416294195663810774770609896673862796090509440854440916229640035729075741784930834180104563997501435252611919677349517271688809482201884956725480490304361122183744370999006944369809390098854139251828407200643323623228292282140715817860656527978742397537997207903907302866816444635544772650512650471373357429822557740416167221464021790925505223459715875374082757695102140458273080647567727828588908177454966912767608219528010097468463269842780213485366486065575997939228102172007621110739654108615802762358977985387285741633637492994818719987998792738853812108001320343373925335886513964749983001335325884345653465334108289948154676799979934891573675380761048656115770553854448103152833928496329585064088623781367033849160919226320965154127856082963520069524065964701051646722928153378552848576032874568085380217701469159754317942950403333328263448485480403681504433965550499450090907909291920125346239937280522091112066845046019572026408333749965279543225343185322324905366893872328904775724819062889772247653814098596898402795837877839548951435397483185259274366118281625633682630806998898143386249708997716021747476398812364494542119422353106091626342416414294348643203392070471230480416821077035505701905109201864672959764940495944735276979406034224197382363716974986136753888084103901776167485727611193345568730109882408503931636530423813764133214072191698922138425509389834314514665720308295605444588023704303381330958789670997567927956036454212752715601663972065780029407318749203943947128273602579422243855903794068247663992827247079745444197110336404488755826713794413613372220650661016334312170813463817821146951794993885928913399082590330425445907588432585404458915673489764064799975780179895981323983027736073000396916889989855343500360293421059433471964894190664404077924330910987868718476644322287188820680299216159431140474055860012920086334917549754893962707560)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15578069222681302471749589926656577,3070233958939589835101693491779,1399368713433881232144430980598822664976964,769331912827599145858580684697765622098104700196141760,93910044675689308762431954873515230519101121411788,11463938869209009461109563266805084005251168981,167502200899823163720375942702526020339,1017742977760664134847822878330573509608561089974516626,7700026908396208871209717306987380695584015498571949587386,1361294976367129029654307263721905242258364,63279487689114116857392749440383267983539530338524261074123775]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 25954716222950468639224469628105895939813185199256933307337107027629451794713550875352628886520673622639530655833105022942982776430668313475479308851216627002518542227443119501898965918809637719722962930809749138714414201443682059141057418482871253280510073291262837895630328012962726650751373413072453860442743619376157469851652732426960240373268946619815724722117854470081223107932511311403217388680936178546275845757979768699978017079827019193783524688168643157148516172420655101137926117541049779534074816670853159409520108011507316517067823819321742363831646051612033983259860843388196886268614171703632153854557135341498569030960824189649602614388864805288335006467997465971805099056412842545344794671648927442227661210517783571681685229089620394767124772399700419477140412696125255673536611857549249883177575184356058037131942374974432300825352920371905551476352646856623594921020457177462940328830843034246982735719237958548237917459945592152115431780721736382872803897451185151659394186489228722382939942672777982853880378521361994507454789578137308371904546850364165088952973530743788472461222298388247602305311120886496907311771144132161167250284146342813545003791029625003688721421283143813707159966566168992636809500010993967240860757560141429843910029741285928394245117726565887716838498606706699835958229673440927440123977013079031580384382567497773322898571747299336517825862939406129253945394169819145587422049505959594142469817458180414493063245295344536054339231158778940555254631059982161033070859433688144447821015644506829570639523334468833284859198241821358290429528299731427318449179275308152080992434641339844349954191330290076310348979459903468151045659173998069051127075781275207110481894661131181953946334483948828443565194650873491170105617895091905849069300692086328189286909417199738139848569608702127011569030440545118307633832568484442184281804901687628420541130399174952825917474016906057345947850276904902935209194322945298782715337112628636043190382806626750423607750455413156242223528425420074771396581262580176303046049163971415736675629096532807245432957256468826595563051137223362161051645415824865459030640187242987379638351739191411825369074637168891668634119171640853584528518274213015554972355334816204005148430119536048686596401864039912830712168939131111678345301659104379109953830091459714310888495788158369999802037537278988561238711889209642592207932642606657245445615249172551180559412841999549775229697411623868804977283521005394018246236636388400096195913017172704749920209278540921405124463500653257387670109788434395368825724581257017456090392417935550728233532095417124579925748262378997644836960193550265626702333055776304235838000878043536050654561052592779290702525718512019835838198278747604385260009853809380742072116873004705179344)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [769311085983246817381842584227357083470148721532255233,301056917940763960295832584,168167139366703314837716312158420089867,20528155833606477321852210735234060,277154422952948692408208216586257218576,127616111029211080317120609160298707985,7356553321449363542847442666971148205112353204852163492888,1045430516531611470137142120123205565824026,69124399585317286805828675893178711067,24502240263407307255064125641112604,13203086625269831150797376335921442239060065312,270832296386564773354945569,307103759981406268281601058,307103760558005563345091619,2416691098189592370070018866212,304685908342177009932188709,11374605195392837269390298463443255891912047666,24015492190628864679039905976958003,282921849910760229281217589,2268163681507980588435929840698,6302196418567233516680258492847609612753674171003063024699,301056475146855194298432572,124962523350801512203106679185605835840,15879981794533921498215212696322271226161675329,20528284579370858365524947104709703,168165922333020803450406572100442668111,2466208699613433593268043922512,152214455939526077101839087663285550169,1260188559723674671934608255677972668256390811356839003,1366737500395840636580868557600130926132316,1383056428280954676523677755275740563913826,19797533467904150984931189452061795,10141789177232341224050741014641766,310722272109935036528082025,6302196416374757927992054449950895145644882433662797528174,162184477570773288781391506868415773808,18662085013551253731050830939831411,8564166802724993419901503262145704299237358709,927948317163091581813443289665890880585248681918938231,574731504256153617434603843798992573281206767331196036,10385792183277394244725372342647941,22068380863841272622072378266533001,265995560126506518563175562,2268138293475400806665931472014,20203548137384151747351458447637648,20203548145847665718494772519255186,2268172147087842946219788745877,28383337868226191608941853372890658313340720644034923653209145683731594468,510158041760282680274566375338206741993902495440003646414195047654,93912810349254044712539207582256563207826836864231,156864482255270291719955710545294146793,3201687483362091454049841004457152851674496278752186572496226343408032254456511733,356661452894936998910901494,8564509849892961302728693148920144084372307193,127621141819551010027527781891325312251,838153657412745866590975300921810077393111450156481790,1257898209957602933970867895553,3763492480381408793662777605379,15577900838656557824017485021887748,282921259470834682499710213,22717259500327316129362839343873286,257529537037775644066331911,20527700217264896795616728038751498,2074510197863727163606793187401420067814670,139581970548240167778537205173176538089241284918543,332936933519295867577078443129132748806883422747379817032654649098417403313431,3070196483124643542324197965080,7258668192626832880002513363019509825864169489382815612187,18580866228943609487494532235803932,2466208698727557532165757877534,18986445070986262760897520392879394,1328611914187622227916126225173267619396902,152212184260121985325588204946034408751,302259497323739918826585392,19797533475160214785946788879678769,162184396282660411125807307862310272309,18580588898941114524470136702123318,574754526698525662230854938913301097627191497524133175,310731423892980938812472632,310731423965038532850400569,304684285785520988621421882,232139881090491981160168764,281713662087026933195390269,310731423965091309408533822,2218641246004390540355429219647,232139880982352813545143616,232139881090491989483896129,1290499624478360352660210358609216381402434,2218655755032849429157904399683,89893234722787773367068593509514224226782166826308,769333376826974388830205893164862336748111017893215557,1377628527950934616892193594165628629335366,167501714102182008230728296583543569735,51628720989594937177496526895927242206248310406926955699289416,167502525398566148541980957292096830793,85080734004738746006905368801891892555,232135010050949497161694540,2060125676673878196547737533773,169497097529259350793558867468385008977,11151712112845908795969853706225105007651339603,127827372038774731262903934420046944282409539515971674342765227336723264614588549685886318,24340129601038615233457583826255220,15166140162147820811601068781915054640019455352,42076510399157049952807437629275456508242743976013431737591465047089266052,3464669121773104605165892834709350100783681651873193390213098907155847,2265164022562703782776309435332247061052808,1350368047972203151947778730975510608002442,574749408855603632810673774358149869100310740128284046,1399393304963109569769270767511814982614415,575683304213765719794515520222416943608140493404570490060571149145325738599186698059671463268895907691974,1399406600650977742534772630270018525871561,316485244147123131055413815652528796199242537205491046088264298596288420347400509802258041341362930156899270900104672,1206053125179744061813240837313379052946586643146448557575024573576474003249448052343278714352,9913362001894852376744963343217028862651493794121055896846539652786812383673568834376650007035391]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 15464788431435374831396205684984458453703801466081518909606562714762633457519770306041998927660408531195907637924070748967622289588476300449914513106098352184479061877304849685243672411522099717401116556680744684424795145990737658353525480875634064572461916925127409881449613544650747547028455661773532858186397051048077802082867584501265221008629037490737129534050889308650821382157593848836179618897272637721692271169732683337654898113782052602920362457754952910231204130223720091537795165203661453237819604493133490014559792902913444891433673390014987910151196618555413520142733187334816887141622556817164870630189230217221212054768572099504079549443951842355320668498083370029265605867657682376084796344981486891806271833444447758398642047533428874709581539848089165267812623395759493896554761799496447705082730548723468463131699656091155358984816221248118589145455365249377221261904585639624789090312063593962126943506800114169155415477341041997800527902009198520341055097114386000362861415674685828287945289721397568386570354220560116331070752836537711982092624902449782049080406364616488873068268891605243975504917670924578831034062193862532282313452195848997448421177584961605570711903596738009225723622920012956776397686207633188071807134660252079919048616881625622354397745142953260633575850713972759439813509628903476127674611701573406712031072693767772838162087576891060079295480910390286559056973277993996961009164076569778967260573192586762633630286566477387711731692009168690151290146290039417751107032805730575185399777886947613289831539922800338418589059383739562696482691306448212902986370423605600002641390319140138366747872408625136396950590525272673646194292013246206866053355757765295901170959522688361882133526497574904997699424724278646749538611411681661782632219542866787004922077084023186212956567148236924465859669442414523604351235790996437329425585494250160100637735402805675588166526678078270237034628919410899647750033586634381625757918238788147332173122922910338827108095783916241455822072220291713570031106782163716074289579971432415699239514241743177796286982080506329181287520644752615688386647251265901764725151433399916913557477544379510550535635992991776580728398942587960765184069094558206009043456972891161680100596094395571091298841926368124223265644987209501268660870275408056157862983585012636061701686469474887604032835981885999791340270911366576297325411138803280718464974942871073258221748224169022864282627314529385163078718169183420884455028589604861146544198074498611629112296105574831262554661705487094717509179559555163243137798581980826697224032647291412756603430544568918217130508382442920282810967190192646655042556971930317123459456142457869200167194034919542276912534430399129718034198652453239814534775727177906423455410385776392701883559051733570630241652259872216484548467207733892646806971523420966167284391038553405277733500063042934927977346491550715307344334977234895150614337622383818632844040840639451674041849888354662519933477423500810973749933450809192156065412629087298672807344966355184256232263365081502117850277867478381753635095719730802885314872243408553263922715462779677473646123954367695092035981296921420740120062298909877589286192700909773595171051544679811330777377373613801)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2003710194002016743724296324674700803751564,305894244352561382026788494,27610328825392120376889635694227845343565261664668540142867808393994714771,2505867511863815371085806845593,93912765725973613116390798607636074345235223985830,19148862833158561516775692134530781,1399410584927054773675914457650070711221994,295011108070923909943049966,11062498208452303404258849969035896047967551215,1285060426521840920852445484724933495897841,1328619228187190665770298213200332681395954,149555675637382558158418707287119380214,10884010579096484171725821686092797190333677307,20203726411631174452483616342556416,34388838709089866923778,24340010744287881575528233089515267,7602063926837115376914396289235116449759518863597299875593,29856974740725743968921741038108426,11107018053016080683503470425241652804753735461,696981373372537377202736574239068621422381,2466208698727557532165758336816,90988691890312386961007698926944719298642448924466,769331914299502774806708012113922487038807433150775274,126335402233191878638083835861951055999484590480857688847957713634654750642486173395369983]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 29283676296079888765663462573428720611148739416756424448073565048917506942671488493987196583599611388381870046344259584083881666230854926897042340414674855483916392660825004971504962730808917884960497547331897525855211993652338029676400650837766583250762779436619147986755070104769213239540239501904940886428377491331862004746427008005246252457655841938766864685539581867958376936284631110778561992215265811423082036926074453070460202495884823401987931586276977362133670865675902900194855513318296738204352649561474770933661909724004932220156401967629856129871306907831944351452390870549136500111380806472225457733442491799031279203606687176754634166156587261065611550141705242039321534450505737275389665544192271914443580481891976693963398912409938296376141461881046612794900985095203263067422009270084887470877804478495103186994811117266013816602767224577986813012989879225825045651263338824364359479538210749662277132447859221846206840697037601919533024384202652468281788007875726476092442373138639478360531661871987095360978500539433007269815520455086535332397817249329810612457294115457863802630850263814143820192540240994282646851812302654717131320195828432282426939375419683107731560732483461893627480055051474108125019162207352890492334080956707293645303944557656074877620848945456020911147005864412215988869578787831355512305050314945168696942508565487073457270204574638366235841380086707615669519740897032008949125426045137821985278448674549074297931642727241691695512052851534909877929683896385320611692006382377952001199098162471740420369269787443433287939037580652285987644838965946676993543548228450436134415917568180984359245162026017715203661510652982510955387483502666012762135797268720720557411398181529196205098595503889351316278560982862933148377936088796705174736941359185204930569990218913970344054322189766584232432168563340183781762620264938932799182123810487131799343798974661559781570019539860799225456845787312006041495627659394127724052858139994027480161296708769585976223947951541805226635341060315036557061636802257426242281887594382542599239194541336220402683531883078993212732070189714850812069513767527599551955464487068478241191066418362190810250856769447978103169989138146557970496745464044325062295978117626799114503956709960356810692461519573299940750902572437865419214921846444114969169574398388895653801268131960045181409644614969657620889811303453521395922782602661285748907201628170667544623729384234813627249148443205711478867308279845661701633305023836001101242227976108913660825064484884219314502876655298428422548139190321370931958966475023432429681728093727820044154544376354213173107571424800278511370979129515774826745067167720205644684782717095507677624296485174487069242604173719594187408592934524217423751269379848178673523702517814117620387137813375064887366668662131651049409)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2069063686151285674116052659822456345739330,10884010579096484231150570349249894295028121686,1045472393704661953548202597488146803343587,11463938866548281532625973405151404243239092613,310730685608816437712929159,93912587194777480020534032439794511356611525919117,10526997206099185090432429297826153319904985493,130087472865113292124792332212427265941573907300845,769331914299502777465245371059862105846778017728479728,93912587194779473862527709812570056701768119927284,422933242354915548927137280353776539031242791536980256270304199163,70157654355369665850303250912181628007632214049278,5823835605701045079061704716293167262064246893210477376379068896559615]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 38726752748091853594014926777805793882390976598412026916547712326813016894871351424411266066206098540241960599228874012762163760318594251808317542317763237083532719505954055902253438104730313261202226281049155773326415483280422500240448784881445971068099390731957334017925473080082703972972751375936926721370334175907290283820633227872354846605229885338647322990014812444176406061776714749275750492901723932609185242795567203343041992262514510160860434979930049359631755467364072141475153858925562122384846337025614140453965701782393391383813255438589877951889990399447300956923416466910649925997397634490963792088098978438043352578989507862419684359573130129591197776002489523307624355850999436983521133599523080507997367149439789890303365517353784740988558375385412654966685401639094172497494982394584707492380091421001254862347239804653351498632027264394167243047142546667169795422961340361416750750212028756552038959930591252518168000988979206180040616944444927023831582785870329406392088723209137277593796172202275586946519938326815183064801926044369726427857272736049292327118245606989018354836286872718465653064855838516308371376613437755072071650001721616040213103846385899171570132632049360258477450462495386687794038106538893160055920889597321546903114103284573629516276631702600078972073270325919268223655855926918500319219905524937994821210583969197255277348992363361490905915416960603421351216679272847971107439609859086904643510426916229261435149255734563629911100650910218634533965719258022165364242675211352575442158442722789553165609142317119519472005643459238647060707182850704106396337047837225145216260459210059423430055135613616438964969667372054804820581277826714049446091502706230224565086459846157577989615612068210732998374662741292828086362823887121284957421909189404475361749790341815721503287670600063760409734254092156349960866905991611200674656279897007588318952203950347486143287174908031597888475693285761353371902017945972750348998024963193894635887203224309778331662380723294679179214481898712195912066470502560020538649974736815146455587154814794429874659808798845280336439540838097182295299272207706181560732187477317650305907009066799682741479729393331619089391672235316390992367424787722020971285636399954532759231794987690425878112775565498066239082077201397334207374126394342103085441392124015645826914601144227756251629296526681672643288774788584844160425155088571085311435485005265305350126644569387834416661052007779486007089974374853256496961660463053001052596622454964265629449406110636840828480774868728670540325827304853800913852657122120548369867358177520689058997173691633827280690177740453498136838478382737137204768627297612189269010686592753935659077349650098394602815791417234429718849782534449290912035802428362959594114916847210687498476616318829535185532295662697099297789)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [75109819798906501370605069948630647373,1399406599920444523025631519183521025671840,10385851600773387999962795708039854,19797533476369583633668359791329967,1045468405046534488664729363259405149881193,93912587216541593798212035796656278436247675814783,93912587015087786359670179259198289424636265317272,15421809411258889305758843220314183609302858150144701355755784677370991832601959121838,28383391821032630065478549157589869152671320430713959907659835734121300976,68359896256346075097835646645419926725757947869625668730822922856766859463426262165011635786128442367]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 243591407274312596701171569873421703924519890153173861439095902233123195412248553953948763388343571353784375365946770542032791701359789563329282934306430685604420118326260816045763975509336163377377051906332268844077971862754093148161318064270234667194803906467428713704556566477973943035860910813361365257172033140244915335260131105507676697468208527417813270176658026449327203082168553968880485774097254893028242194652883690223963593358429772244756038334423343600769845022332216576526941660090181091631214546620635147786325730453602644224507747138827111715292081563487154088297925835039059725636929828128420192029109912988783256138523328238855285283217642899030874693417679156526837130017981385772164502830284427596214843253939417073499107902318115321575605701994288936116741064264719645627142443509294103516476483384394415634758027423152383914911282310409537231865501450054999212469553457154294013327780882968226631092509403979709632503757713904916117276924360580634491852957088969602558978217268332449899669444807432206080116362431178964954522150760680853078772880340431551849080065713724107625875215264351948214695986953009995180331492770438650971275369906380886062657213835055663339236702224851697428343842432469565932516056354564062961687975346779362366831436033969118093037356981545759323722070659919429896045343170260490707839747805396706743445774235047797858573532865282323285906323202185017090187779157917473106975834159794080276370066961319636182221658423288168960739438045088921192074879385607346386515211166452591774014374337538451656362915664643946449985053751299448516208041786056506486001058091306060011969635265022473339458661040407111497004063463391237456118923349902379325014721974800879258191421305188711681813254494924610451644769725163189448152188611802278573328951203818687952124251651462072488778073253471255580637275866455710787965842828694299643839238486976618723681945494249636183526506952140773081439564648462182519202115915625430873952574997970492063089880494294591374890060424045541170054699871641556434204740103213622288076553538187547067113229255747254872729829990122214966667458063308830596295898986416883431871061285871781667290177939274515057424049967266302943127567355362042189479720860601013684286955560624527525392797193594263603245177339681101202362882177976907795949326155025460331968551203301490029508180671107244240808750825959678743362533358617184760841749912670645399154713857117348776602608321063737851418196883125724486283236840087676266681683345151102422152670877832350120656259402969207954031611688553552090449593012898510698595749252474358950835447276044571236046121573766124423200792431571746456959821244846278276586627466032119363031390101627773784486306611837287591922776716279805616070665596997546631047821877676511629897588053108858450413548)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [24015393155425721848620113070277666,1399406597243067418927999805582417786258468,10385831779219303918521697246168101,10170185278935010568186708047302312320996000827,6179692557730589463394694810992172304297414547248526443662,11463966105088371206640854989768112577090733300,310731571484877539998975385,6302385010010573826071555072179663796301904735916508104191]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 182831970617683084436891888893949419326295980110696642550871315109513802994212701283890317230701092970148419341707002921612707324729371947643586486227029032967209450551697830268783909431017387811558734056155276200341238344077738870226543587985962772499389217763657011020822874292021211028720821395152566046060053158359318783591149995744538705951623164647093588733311059000123885423338897528896011192356359371079607853650012540620941885354848879818087749892050596409456773473723944295537138595380887941678222659317291337002743664443951294215774496204693472446708778321305778606164876356495103489864536856352283422604763370239588398494067313808775721723880286895627952469140844225066867861957522434424034993666285825695633027051547890045659618648991260436962433487481439791785218045831290557797581018253407722310573352747940277560396215740502348346334360369925444646065226281644179109007076740220334631814547847323257725787582463397764335708728719637686606955541541691145562910925366567046210399064716659469586076376777016189352295475762139436785920218408036642215948816957094644749864723228301290203574296438151192682346493937073312641422694241526437932910948774335205140623306268641802153484747665960845662657194502071601471537663270560741268332459469062198491951756279601237973346532168114187034213166511709399317329219319031921605501159346340872497915745879694040956817567273609560585453855701037890817463412792257661152170326883313459621641314292176262809671540839894535438453312085998877827095544971749145493077480892256706213547166386339094913242897427616016492771185582763165387098537048659180067759939778202427817502533896727355845648022310565076720379900924969392614660346928647323826824587173978506317761830386907829896494090003896847455074450103747408319809979255006982670387987662758843929666568704294003326049890253010568513820895039077501623209456993641962506209966989339285712200239181041187825847137747126899344729716211541613232215824957496449026904082265613746554175411503589991245956344975224987309073423704943185653603039573789496183405624189849878079690127131024919793696342287938914912146007803792802123396343718496495334650096645113616839954295857756720123834874520061736517325895072582523385368851907677167209050693448293517740841690654039328956473402338556565857299097748772313846965063063202252977715800865788309080680912050223435793608841957713376921097839658586031811971231126759834196332978808376811475080060638884935918069120715862930809580470249518349402387048098111335223069831926614720630988461455861081765648180276536328125059547970047380018209905845938447258638579153588819942348258993086728920746127122840466217634626995749620931991108581333247426524616095885810267493830102616007889992415839485877295203875899881886395679580)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [17282702857238008381442819311945221,1399406597243116937742039608011487890949638,30923288396537660521255248577414994487867902140504263452702069750751872633,1399406597243067418930509355517735016384193,1140462345593527104875362394181854763286176817436247873,1399406597243067418927999805582422886893550,11463971549606241892137456363959402416351528945,118121085112634895359203505387668307776828400934061156123021733731698123784608741491463713311844780029,158193710122302190247139818704753674239]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 841267445539997717218912292327854317292915027986811364945805953541250155905228756471688615393688518251389504071759606240601004054066832240122292657224943924493060586328138509923715405850804910680041242957407027534350691012372865190453309755712130388061896687654890875413823326463182390022664936775616347127437665900332692663139688437515867092689671384577445144819227657581354881714621074557094382157782488271988173107983462474096774765127871647740273979954453567415150453970961283730542097095837849827600829149654913603326123922189295603274197450268132594271077056270081983879449520585112900655308507589975764241865592502716218520323623728923207220233110078153864338725309811920421666639747733331979362888633726414597977531238049628427361151518171972063442523536852646749945446221441134842517759325211766047782266298930906696430908073909408536502938035732877622213631478338032866483574006859849434509417190918047758323943307044722302406830657137249979868118653930491033435151739419529871578611193680508576138467041479250371676296108423404248584178775460945439486517777477082420200298029340731505157741731709741886819298436191461131297884280214193007086190464439939539531944226819984065745975382028574054479460541624037735399299281286372192490356125551519761706177938433303369427231743350023987880474216130816004598834293592309601619642542901401340332764024796368854325285194283465490942053489485781291148367080985905623384882955714965551210865784751105941687513984834496681739503750659725241499906610181619910298418377593276776199003887046849142489052296284636182169725380358279278133587240058915499812250884054198726965695994931337466960562235231282591359103147347747825095695097769905667392287892422227325351975138066559828272453526721242955169314631200353174525963306559696229996792339104728476507319795577681420350889274934257306889606580432948964147000313979690124125426277875197481940656403856019777997138688562590659793904238777592960090622165523784792362746757808565497400155412633598861492336683261262128955036953381835767189265177655642992175197613701396542592517861479229493298749987074165773643784176560126973245995993338483687674872382094795444477914483754131788509977179403757017389192875458097783893172327313102284902005251437059046437401500750424295302414201349390821838622151945965704497506846260646943669177739113203903269771117729441582658603775522658808958919804312539239896954147154240457988846024368655938909628863339875664738740695877230070484458277699421252882516199763089063265172327385061783062567548223285561549384419161531124868085749541989322680221548430208517842251272731720481430005140158271428072073603840777363803275792750031272123388838611209716643808023305674478956806158099549318321950102715588629558408723473619512651648498548846248832)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [170826000640022878287109351267385002329,18662085013552287127045514213738842,430395450176852902573918557,310731275904626796955453790,45200453894043723525482106853141207348980047735728656205465955,93912765421049374604655345394867419851933678356896,93910044675689308600133047033360011154523482802632,516727000503669520513061166924811902992091882564977706860347902428,39316930698213649730222455889953231356794968626275182323076523742424975838,4550847814184447646702898167370592380417194824173768755058870507619790848054636907646334670814791067853900287]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 4515540543500541148612815529520679558122986469535749513163604703295746852632944804332312792184844880360410529866353807820692346168468476189190508479777255170159327448494044340412644016697393327888214457850108652374882222825536931049572655693747095936005167329267595450179191906753819448931900521234376804995645058435702959009385138001190817136037002850613476755566432558735315513167069315258353085787554537051819834846200951113428564645443348112655739299969368510233884003114988657256931553317245913065234597682137877956389336871249886418204401491571313856123720336806200511982328314987359482109872717016224823942852250895129894809128076284438208429604937286798749798611184603099212970413914832890195038747664152819169223141451597842070668199671519718627493397996968651828594094023574969124246293683583020686758573489111450470438542745918887070048554216037274651983191864012715198763230867125993672720608655174176746410205671951376768404877595407012014208631569392778193018986296256763313486956753220592786518756345383948370597225017904403349483140231684842384133088915928204098379115078637999870869169635109227522515341608512633873013234779712827316010998810285420008852463458023651872674821303092144217593442998538879197077959453532918292508619859925008827368634873337420011463903714329364966459149408523004133644432663582431323673619345520355305778325043536641918434217493371442199775332515851488850655992436540204958239558584293978351557263018437043502045766854890722546645169689864554909533546165467161823222969227299333356945651353049837059677484125551728903837947545259599303972484051725525463810878395647898449021639534179385992529342326109086844600236636707642134282706249452974868027739813045716981200366442920873551785141109006011438962527463021297281769204261477598749847676967024902940545608301581307121495105159393547547209796712540854398843534100625663766254753928403479531386670647014987679582068129321373922912775957224114127077121831809135018355983892788377021977812025432601432671404517521884147056152398012145472305453093328100223473279763869228408533942125688988760135943269196462623054600041763308571298422192753398933600339924667406573687821093495471691847055028260047396808717303369380514949392019193018042877532463916055778494795144050191483232783183757713398421879578581182526583849701493206408580580666377756548402654291238138192692865678063256594859290587464388237626927162515630985990465117642031986945543053222702155464778552050538744980347759528139833822598115573693411599212271349646775191907420652712592770407470756967817855892040819352715564122974893246613626170602239612652878635405243210133342012375373356644269754131106710132387021559239191251059738050365172785324695295495802345588813482564)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [769311085983246816050018370674017254947004456665139773,33650320221073265674816,1399368713839539356752884579248726854650535,10385792165137308664375173450353343,11463960647278220464257468431040113775062862717,93910044675689308762431947618188686809909993720722,93910044675689308762431947618188542674926949944228,769311085983246817381842514888200541593016971243506613,10102979929993258766789567592641104485128723455680667470795,5567847748109248790342812695909882543492425661251531500220234180381675,1399408591085061096302105101939480290708462,93910044675689308762431947618188542674926950337523,7009729205452042890768303772533992271589152930957370491669769775786874496443009783015248040189540961865976831]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 473781142499186904007423626641420401017204163072781461584684783031539019018383285981143917812861400436988179452673941821685270849572968111365998530531729904073309067799184864646544621902602752829672416392128377029464690816948838871849831822467840287766613370856052217348204226607088338669258814410339773203680601242437434986556215561197993597522440759953944952984941194048610429480926916526485630792266401763644619967670692345494794485417635491540536364926107065270784075303810035020614465221960154296578429476815258778033530215515697558068903379436653549633661680216747272149488489462041108810176438943962510847985309424493702214426617873318294278946498569658549671772469512443565503444093615314815663303254585165199075047768721594200320334589573338098560727706656050661303457568001262121502258001383522401473337358192415939384842384787741438354287961420439728871544098610730373272522524668814124991595791859420836896344055961173690828205916431883373283403982248602114529357495496884826773586851489272966766717889863113313161468074657265546521287269927053104326573022874810088548868769173524693749870270593622182029860273682100060023528190901379614734148170353588768864131250166930912401143305135734409746011277723033009404536133940887912459324830367315392489789235653811953715908417103294230849757831586171049636094433758344915609872765235919510913935264516541710970363567434281920337114897848982031570225454558073153659767966117206429170264615703394632096701388701124585021884080037735663277330498988238861129847890096843591005700087787190318546396760225307490238711703093232786010294306515540709390563684865327045266413480757662919316521075309149011661671423101623961387090583315307532636729868802630659241730301243135122198205490982485362983752262754808914677701593121108657097705388100199239637076610451777371775930063321216544865323836777333634429857495053495640462578107468669254904757997189144747950903801559041206801578930239444871433848741894389900584054890577765160051729933316704985073332204837569893744484915336429002963233238736582135092808244596463614848678213627221416219318886560193819311718190645827200516897606833783560620440641512950649254815328288746014797477461407454286517840996808611043158185365462633074521731684445470433337437191830044067825269533974937305892331845560998238281156498950616226878315643527229341246970924605980597843600328532712398618996486431291025606182569662258677077456270392577607506165624462416877833636401441398095691259668712332443776665052180000548019008454818128926930117084037993030087864341892131309683728443459237822647426427303099913714022772609342983013579315874917215152315748879483481651263773887612455066973949585148460679827780075131399168221438553694148074045532139400795243396017144003745659834103860476725698737054429516865027368764208848381)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [170821376151596830095161259775902403653,769324239944003158618990282128347876942156940530994429,769333375801140108368163574744694969703750259042471185,310730538016849450333949205,310731128745005373267168534,769330085950585150003556398145294808880832732776942871,11463628500450355053695746521107054371221589272,11463628500450355053695746521107054372295331099,9367382056858295949102267291761711000802608648493393562908,6302196416374757917083744821333097109265403608210619551011,21614096177856997771661570564418352833851365881438242927218539986159115300908974624037,170821376151596830095269346166959295983,1904777181465477873582606558938199576635440628911868954820765637132606023337823743]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 72903434786480273917492027332053398157752908504969431562622937738948624080493083922734701742744633246125055142736382659719867309810589139453759726932359422223805399978596779007807939449933310306321023253308117436307282846166940550368099131481426408106816648560581795785337968307710106811392712441025447721653171071298094003610789645626589885925999117640981794200670321491497044640946873609063273246685621062929396867073405517165297275370121352269963434392702552777727254974906136722778139384319099557131651896070170572504800912818038900285854074564159912537431933671040343148486455116879658769214969344303287403505491842926125469388073206815184223065479217650985429274965652705399603974680880594611009758549304061002961109502134661914777306350771799140676259672172507089777243505686047034465955200802460214026818050449756965909919709454022181490878237696369243399395644899589954546785737723686807910782960777625934705334508674722940415891944077525672465609361226567230220788554250060865666033781153675631466308354121879954968397324375579943041765744484502776751562446913811894217443513095578387017458608025833458266794415305139407510877632795357328878690591386547115134020411051990504870025371180017718812885643442089920946369692538786092002557265070412737808356960641785314602861492643195086349608033649644123722281578167335705612373289954753610139160040118145853287482434043866792560812434555818428042083213834287424277095381732423289996757056861585399156501652381496332506709955754667983021264553704221685801090331123960706349437150089155869237804383429101218431359394588892492719350375865079897112362024798977067121010743678667025756569438528791065667139156857231601583923945035794698828545605402251624901469696087959466597004135556015666815466165987323910118833994887649017497099412180397208880993395600627611120752247582212194018255234037754566518069307678095536764471414259655934735569165807689771727240745675530052095658790358870416455513858694295610882081691628905380022964427157700018592888185470104435774989636459184635415638459534204940453453775199945599893014051503840421275063753387213575460790209624371931087919534946639111625937398451005965306545754886533958395285819276300575355753285273603064744421213539644732192689983391055342616970852711510740256087215537303456183973763329639367568664501035253297610952132697704627243256841967584717705746098817927742348401288452227484182712658332198647487361421191189998306045026966717734842884232162797184316339497994741929030629544569744086587592620965478875062636694747936673900548127539233377842667809842067146980529152646238802550875786517238520262393121352158160324331045288949802043248333474879265451830761311127089466554287145397703103501451545634777684523300289947285294074515049119490902457082464356288303644696307627237846928818307098609547644175677515004769326932670643795142790256098685931457479959347672416340548624336228)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [20852218768505472423710333401878102]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 87 s31 19968 (Replay.Compact.unpack 87 19968 13535882383310823466990965389351398796564867300891048654589693566265011768165573127354277870570580386615482408877235446197537446712183492153135323162550028444621041651804680834730399013749496808845395620119232520934204624657603919313833439768010031740630980898011451262684379294063894452547773552636878323813650068394522337989065679760457207402646506584487871828755740992783015731173418280316431264266671517690883798864827118308675907868847097455267747137216263496486636868428897789)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853428266726190379508192282086020874023882475079745778221056 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20054
  rw [show get s32 20054 = 231584178474632390853428266726190379508192282086020874023882475079745778221056 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853428266726190379508192282086020874023882475079745778221056 : Nat).testBit i → i=41 ∨ i=64 ∨ i=113 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853428266726190379508192282086020874023882475079745778221056 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853428266726190379508192282086020874023882475079745778221056 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853428266726190379508192282086020874023882475079745778221056 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=113 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
