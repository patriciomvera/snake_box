import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 84122371432581) (leaf 6198790635083801870468))) (.fork (.fork (leaf 7379454313395251101828) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 44533509398543) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 114910844690577)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 101715631349909) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 88521223397517))) (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 88521223348365)) (.fork (leaf 121506840682645) (leaf 121506840682637))) (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014166282395) (leaf 122608365609119)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213)))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 106113677910173) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (leaf 23641983311875))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528894275619) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 8412526037914533249156) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695749628042) (leaf 97318390292621)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577771) (leaf 130303739125925)) (.fork (leaf 130304812884139) (leaf 130303739125901))) (.fork (.fork (leaf 130304007577765) (leaf 130304007577741)) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221927) (leaf 131403384971431))) (.fork (.fork (leaf 131403384971407) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 62125695688721) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))))) (.fork (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136901614280857) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 105015911276699))) (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738222026805))) (.fork (.fork (leaf 68723839311931) (leaf 68723570860085)) (.fork (leaf 68723839311925) (leaf 106115557187765)))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 139101174472891) (leaf 103916399665325))) (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 103916399599773) (.fork (leaf 139100906021037) (leaf 139100906021021)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117023))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866543)))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 1581121)) (.fork (leaf 35737953509409) (leaf 96718788228421268288241712)))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 141300197744817) (leaf 141300197744801)) (.fork (leaf 141300197695665) (.fork (leaf 141300197695649) (leaf 141300197630113)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 125908377215173) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711)))))) (.fork (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (.fork (leaf 48933703852103) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 119310502125765) (leaf 128106595147973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 100344827939109294114897932)) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056))) (.fork (.fork (leaf 1794139) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733373595)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 139103053766869) (leaf 121510733455517))))) (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202699612375)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 53332555800657) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571)))))) (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 55531981545509) (leaf 57731139018789))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 131407277777095) (leaf 128108608413863)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 136904835916005)) (.fork (leaf 136904835899593) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 59930564976683))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 110621361574202983892762670) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856716849)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 141303419314385) (leaf 141303419117745)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))) (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956283577)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 9187586568371679461560)))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 141304224719085)))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 141304358887647) (leaf 141304358887615)) (.fork (leaf 141304358756543) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751857) (leaf 141304224751809))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171700928) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3293455) (leaf 3326223)) (.fork (leaf 3408145) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3178773) (leaf 3277077)) (.fork (leaf 3326229) (leaf 3227927))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3277083)))))) (.fork (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3522847) (leaf 3359011))) (.fork (.fork (leaf 3178789) (leaf 3309861)) (.fork (leaf 3244331) (leaf 3309867)))) (.fork (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3506485) (leaf 3522869)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3457357) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3391829)))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3178845))) (.fork (.fork (leaf 3277149) (leaf 3277151)) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3424613))) (.fork (.fork (leaf 3359083) (leaf 3457387)) (.fork (leaf 3285391) (leaf 3342703)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138695))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 14228185172)))))) (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16644104312) (leaf 16912539772)) (.fork (leaf 17046757502) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12483387450) (.fork (leaf 12886040640) (leaf 1138767)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 102264245534736))) (.fork (.fork (leaf 105562780467216) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 105563317338136) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 98966650126366)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105563719991326) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 102265856147496)) (.fork (leaf 105564391079976) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 98967589650476) (leaf 105564659515436))) (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 139649654702126) (leaf 105565196386356)) (.fork (leaf 12080242740) (.fork (leaf 116560312827956) (leaf 123157382692916)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 139650057355316) (leaf 105565599039546))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 136351925076026)))) (.fork (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 15033172047)))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 16643981391)) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 63] (by decide)),⟨(m.upC 31 1 [27, 15, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 37 3 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81367350284301,81369497767950,151742536912911,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,362878838411285,433247582588950,433251877556247,50583172648985,59379265671194,59379802542107,332092513292316,340888606314525,393665164447774,464033908625439,340889143185440,464034445496353,464035519238178,94567933251619,367281180872740,376077273894949,499222576205862,376077810765863,499223113076776,499224186818601,19596021802,23354118187,27649085484,57720213550,62015180847,53959954480,62015639601,57718050866,62013018163,195732667797557,195734815412278,178140479787063,230921334984760,477242008440889,512426380529722,477244156055612,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,398961164933269543421546563,58794086468,63089053765,55033827398,63089512519,63086891080,34536232497912903700554,178141555494987,239718501879884,204529832726605,486040249208910,521224621297743,486039175204944,521223547293777,450852653797458,521227842523219,486039173369940,21745864790,25503961176,29798928474,21206896732,32174977212080062009437,208931102888030,195736424386655,490439906529376,472846644777057,490439904563298,543216462696547,204533591281764,208931637792869,490441517404262,486042931925095,490440980271208,490440978436201,481642737930346,552013629591659,34536448719079703908460,525629111111789,512434432610414,525628574109807,508035312357488,543222907768945,525628572143730,543220758188147,239722258862196,521231601340533,521231599505526,525629647851639,525629646016632,516831405510777,31947657338,33021399163,31410196604,31409672317,33021464703,31947067520,31946543233,31945494658,33020809347,33020285060,33019236485,26577834118,26576785543,22281818248,66311590025,67385331850,65774129291,65773605004,65772556429,67385397390,66311000207,66310475920,66309427345,67384742034,67384217747,67383169172,60941766805,60940718230,56645750935,302267762492004626020765848,274910391472281,266113224183962,266113223659675,266113222611100,274909317206173,274909316681886,274909315633311,257312835670176,257312834621601,257308539654306,556419732115619,547622564827300,547622564303013,547622563254438,556418657849511,556418657325224,556418656276649,538822176313514,538822175264939,538817880297644,279308438048941,266113761120430,266113760596143,279307900653744,279307900129457,560817778692274,547623101239475,547623100190900,560817239724213,543220758712502,543216463745207,279309511921848,274910927491257,274910926442682,279308974526651,279308974002364,279308972953789,270508584964286,560818852565183,556420268658880,556420268134593,556420267086018,560818315169987,560818314645700,560818313597125,552017925607622,552013630640327,4107749085576597705,379611858025047785011482827,3723878398533908715133967536333,275659881476161254932615374,275657520292919820109484239,295012731564574974149791953,2505885644570463920013420826835,2525699939344351588941450088661,25962752021863400147132925538177238,2476109802223759500190707257559,2476109802223759511185823535321,295005647204103767823323356,3367337155829698736959615799517,30506011840789485172599468301488350,25962752021863695240977312612389087,311907879299243541086212321,23909610725211147210978,4026765540,6174249189,36780085479,38390698217,40538181867,44833149165,4026896623,7248122097,11543089395,37853958389,38390829303,41612054777,45907022075,129756600832252,116561923903741,116561923379454,129756063437055,129756062912768,402469848453377,411265941475586,398071264547075,398071264022788,411266478346501,402469311058182,402469310533895,411265404080392,411265403556105,31289353326164871090442,33650536567599693697291,33650680682787769553164,33650680691583862575373,394124871286943072905269518,33945864629959086248207,191337842970896,200133935993105,186939257491730,472847183614227,481643276636436,468448598135061,481643813507350,481642737668375,226526510551320,235322603573529,222127925072154,508035851194651,516831944216860,503637265715485,516832481087774,516831405248799,25962752060549764190503219527389473,2525699939344351588937154498850,2525699939344351588937154597155,25962752060549764262585005237047589,25962752079897299832976133247766823,2337514919485463383937099796778,101210296620,2476167837747515523381427867949,110874169646,86178107695,305892768649057683332469041,257527913381994995692802355,276870726549865660946780469,111947714870,111947911481,110876397882,461828554846805744978694460,461828554846755158853521726,473913975381508598435877183,494455678061052546466844993,2525699944067294602927847412035,2367220645020199975997378335045,2060145022143449308805405741382,2198811231504886504403895882055,113021456712,1911609144309572047243131523401,2337464144601039569515252420938,116243075403,301056917940763964056211789,3050464403865959057973161627982,461828554846805749273661778,295010370147117758516138324,85080409585223917500413821525277938005,278084965896596592349352279,291386101679666085457367385,3060342529211794655077981491546,85080896343200216257398988732896514398,110339330399,102823137632,85080896402689045516132031130746425701,27894593875670921646439,102286266729,113023684970,102284235115,2436495720376259463441191375214,297423793991242605182685551,28042366043830084112754,229723062631056051436032371,102284431732,3773395991840173693419877044597,696981374102783336584288512231770890441078,110337495415,696979375635865440794415236090395668844921,478750269027835068952154490,484784271504135513069195644,102285480318,3819501137640591744,112486027649,101211738498,27894305440766279160197,308304126367774272855937415,113022505352,27747218134252147839370,3783299521305122794240196153739,308303240906006947791933836,2466236504464184582819367489934,470287788290532664729211280,105505984913,470277161668759962972721554,67797605706495997883648211980384342422,301055294375075096216506777,229719520423821929511358878,233350725533615477018628512,3723877189608053071708579172770,70456386216624327301416111297609929123,3763492480381354750471275680164,111948763559,94768894376,301056475002715806500065707,3050424501049752422387882791340,3773395998924588214412358717871,111950074288,4129922732009881355041239863729,102284038578,3773381483992414502928971338163,2416724951802412891149093212597,3525797111177821447951515521462,37634727005355653271991,301050276302176920407773626,114095002043,37339687195366940021181,102820712895,112487010752,284125610047548079492993474,295012731672674566863458755,3723878399419406515654096589252,10385831768338971542009828030419398,1881880445346907620353327534535,46773449806549502104435078530350984275945695023564,2079960525695456527984223687117,696982703330274003277621201394617241899472,302259054529800367040696785,34536232493505190302163,3050428136091370625695795515860,2466237713242430244858865783253,2436495720376259463441191571926,2466273982050450724810612576727,36749283289814641971674,302259202175839138057359836,308303240906033336071000541,37634654943360616010207,23762234963962502844897,696981374102783336584288512231770889916899,37192671561568915329509,3763492480381408740881655828966,302266581756288516842918375,37488324078818037895660,37193104116044647141873,36602664210315653419507,101212262900,28558900509164714133691707377095157,2357267558304590876233798455798,308312391481982579375968759,301058836456188620449812985,24989077542822864908519858592584186,70456386216624323759461067773664432638,3050356800613450095404656497151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 52890372503367793071395916768183618385049945431719809572917217443875360338032231000040922506482730919189724817332308287597584300389679302986694960699457520811138687568739603268994104271455819208632640734579755305579052061302426692760515542687299367100450221909050502958935595381877332615235002054569995056047482355585080006428341562326976405240570603083977623648705326985803599004712012280175784792325900837552081326994424479921363278577807398104601931464987732654085847407461320401622665582091569106286060836505870678385295543424769597756768166921789316978381813679558281566034193967135615842543583477117192170940116541898082005907815396072735830856114827527129458113411682198650147004360918415346774903132702689869177807237972320896310982072633227794401024680416094568105493405954866664350767352819605854354898344149214813280962443365898207904904623912518871911383659694110493005793226911978343955353930903674538278612816716642706939532508037650043122620424466841659247686739661373206241830274370748474753831613002894245336259380879711240619834629046860480214237439358549499278994499904894453006337874820311006214545482192140193436183313010328351765007527919001641337628845832841514191306094720060616628376471210632000277778292164162395972085488742158113817850846986666357332005920705597290328540506110463669460952124680232082532405480721129159086952894714372843798217408365913233818600294791649433549347193909325592720856714284021191601556872352367984415121631596862208594666853223913436826381953461356570706761073006777877728929603508731011328266018809805294466630397981309508426419663309065271617311734514861416346071025126252236143670964045590354177601851169867202854988617978869569446794283574023374090551087281547311711839055055563733613209030091968716250609565109909953184681718863813654354861518425883636089708990905725715715695833464481602930796142881648779080542559426992932347333951290325480739833663371681822008007161215686358771443237976946955137014385566226819421200972027770066186778513953506084388231115040568287714791114306897570131854916807317848553744649870844101646736132017603902500345618356562769436306069139365383968249495246663482882874551327054358751236097465791945234167627626417522348992924391942244468886022874049595543576302628463414077653671116697705479281809974467997800570123329928728783892438785973435348726050588141815311689276664244327518086283138862933880594383127901836479231415007921644335624994587447827550375909074548452225902122076378013013716614195242360804257854069660508271896109480636026992919760648877635672928018230817139490879463246147598428969246401850994750866463827564549084938193439749258968981868003856035780503644749354725835207556242693820378709585015694718329971954587535173249997822077965791169789943032554685963329661363127879261389078141999274748713657561665771875765219447491328681778584748537759117463780956288632313717710219899503467987747065409519714535407190885147797275728905774245277643097333393221368372175115344567044758043094016891219097048909238172961870890943398951461336835361968728763581468241603767016233157965810051318475607936545674024216765465919930540091660784261520153675512263732668961203499384456916071897879219044544395628813860730326066419981632842140511389449760170953194439990619758817841728785413028397947687619885204101546019638452603972698325760941407607463960518098066480669587497704808022376423182032233148377885900202931367562068979461129904285774534812047882430854233762807633920809628550124903422522651745223357188587016219191921025608397592919866217207186733517022414932226763725668693704965022723481338986133400130580304438605573588562787859390743879829928192483464329147582032928107468080685611739843771396939365547198066946557415042243221913382052399724310309625355805715442476372064315949271075771320335639116295830784480483305086776539903474320022265500341468013154212917587853597584844727513216603174583306894673392524304122400193620499686155257261717178197115674679486228811315784683555481579345553893000663210050085191587996817203974551386974301464725629233285112994078268662594533524911748905678952181716564057980633051618973086716579167864913792248207416809534422420239316826390344305013656875388396464529070979955109989839594815843840351217431508709918482854330808492599263148323042666862892520294838506072133683966498647407986259560048841839429550082)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [372358007887384040822149632,115170382337,461828554846790351815905795,3367340786149004507199608328708,59818018515166774244110451217749119496,30992789678531565930422283925426697,3783298311641415349487571767818,30992789678531565876414272769593867,30830530399284500837729454481379852,479948568225676996370371090,3050483751550022149209778098709,70452816175774495827795735522111001112,101210690073,479958604479581744309408283,70457359891139638563532955323616924190,110873776671,696975387951878086046353748768250269405728,116242682405,3773381483992360453135567295014,1911609144309554032844085170729,3119763659362643182769737044522,23204007592447390939370032240038443,1911609144309572047243131654701,461828407164757958756635186,302259497341767518455140915,4248764971648702732978275488308,3773395996563116707417011786293,3783299521304960605267365433911,455783925748717205942374969,2416735828444972180940004954682,19797899912666431536179420566295099,114097164861,4209150892753042071183292895806,3733780710070000138491606798911,37635771961429442105921,2436488466673677722497690833481,3723877189608053071699988222542,3723878398533908688737902826065,116242879058,257528946796050270118875731,1911606725867618993227567108692,1911609144309554043844301951573,3733780710070000138483015848534,1862074615562820714623477650007,13470989573612521290281505942024016437256327771,28558900509164714133691705498047069,2436495720376259463445486867040,115169989217,3773381488715303467134850044515,28558900509164714133691707108659816,1911609144309572047242594390634,84566577771,85080734083956028483959120700346536557,25962752021863695313052498836361839,25962752060549764298615999131783792,3783299521305122734857977959025,102821302898,3763492480381300654491941311094,30506011840789780536712618435154551,162184964378319173067663356096038965880,3763492480381408776077034001017,36749337333016075899516,257527913670278155382723200,27747218134218052375170,3050424501787622185336264856195,33650104151658132509317,305885979580639835958940294,305885979562621034839184007,114094019208,20528274693986792055417306857509513,305894981663805400258056842,113020539531,110873252492,86177190541,295005647186089369313841806,20528274693986792055417305246896783,302259497341767517918794384,305885979634683029876970131,302259202175810550217937557,28558900526089675536221329599468182,461828554846790343225610903,2416716485041508486718147039896,1822468994867658184605565194905,372366714822651027402134178,3733781910583041515824864039587,116241765028,30506011840787714231125196656087717,5397335743342004957008384139956039195459457702,305895129976429694563029673,34831632655246777520811,270827720819276809080410797,3050424501049698372594478256815,696981373615926283982748220930853237166769,2466271563903663596975080739506,696981374102783355927101626065837685215935,83086648750900355681845256572353123009,691534197289090753966468613826046449029834,23204334447303388507430738125689547,3733733552221550857218802979532,84415795448678549124482310457865507534,70456386216624325530816945786311742162,9317956058027188911068416241286539404453251273538647954134,32470161148251430589144,99063206617,3179184780067605682467221541594,84415795448678549124518348053125010140,454574999821002989960434398,379620269776376397172642527,1747775316915505365225059051482657567085286,3783299521304906568672933286633,85080896283817780883480220993607144170,116241961707,101209576172,2436495720376259463439580762861,19959772940113096557003625862894319,2436495720228595412469614744304,23909826915584906826482,297423793991242611088888563,28337117550869238256373,33649779844097590301433,36601258895891119215355,20284846164662158320711406885868286,23909718829193849737984,2476109802223759500190170059521,33059484033738884518661,8631784219168137876691099319027480942946681844670342861586,16772098722737419833344466591986353492928369427,4540129834176254741,23909772878986988360470,32321614270791040504600,3783299521305050712447506158366,25962752021863695313034906650055455,37191554706249824998177,102822351651,3793203037191682791817545257764,3773395996563116707419159270181,37486702611429177889575,459410703171527897864082217,33060384698677232177965,276872497779647279658537776,1911606726310358863196350616372,15659872394787220599591808007344952,5709671416650001142840272022768066078206071609,2466254643221563339705142219578,2515764992124333273787344884540,2515784337298990773601278628669,2377115705658083145160282346302,2515784337298990650455976317759,2515784337298918592861938389824,2515783127635229215284381619009,2377133843235266624495679705922,278084522940468074709783363,2377115705658155273129506902852,2218658173032152630233998299973,2466258271770738309985568297798,2515764992124405432539136922439,2218641246004390487587191788360,2377115705658155202754320274249,2278072040624234737382498505546,2466254643222374020623417742156,3763492480381408751883483222862,32174472690159508329296,34535655966782998516561,33945143970446965805906,34535439789602838221651,31583672463447323906900,24795162540335207420757,29517817253581004346198,31436639013189729227607,2505894111330611594360492659544,308303831273912288226480987,302259202175839138057458524,360275537912893099765470045,340930363831955191593767774,340930363327552033328272223,442485446296811935570006880,336094070185633119124132705,308303831273901293110203235,308308554216915279507526500,308303831273901288814711653,305885389230775280165753702,406213243949297436000260967,257528946796054668970464104,297422908529495076428682089,297423793973223807016080235,1267801729533547841065361478508,3763491271455336935668464653165,3723878398533908715125376586606,3763491271455481050856539722607,3723878398533908730530352501616,8600633083084024328786146398638961,30911660032861337989466484223644530,35049271596843900279592537636475763,696981374102595161235098419262847787504500,454574852247050402700890998,493256788495342665231176567,493257378863210619048629112,4090272371908672979719595070330,4090301394983969988251246465916,4209126711137056274081923863422,4209143638755366494641562391424,113023030145,475123491568991181428036483,106578023300,484794898125908214825685894,108725244807,489619974782594029768020873,109798986634,109799183243,109799904140,282920816586794549789332365,282920816586794547641848718,282920816586794543883752335,282920816586794551936816016,282920816586794546031235985,282920816586794546568106898,282920816586801150348759955,282920816586794518918173588,282920816586794544420623253,282920816586794529388237718,2317687329479129066854140875671,2317699420803900981371137692568,2317687330660261119537037185945,2515777080644479513137025127322,2317687329479020927684914451355,2317687329479345239639475884956,2317687329479237153246808380317,2317694585100622522853365126046,2317687329479453326032143389599,2317687329479020945277100757920,30255578934535570723745,34682797512225863111586,4863988760683451301,4863953572553266088,4863988756925354923,25680894517037350785966,24795270626727871910833,25680894486251025208244,32470161148247404024758,37339633152164432024504,20284796639806441709928712057918396,1198451700629332496592531133376,19797969280834683930549271726265282,522736861222880464553241431856947595973572,1723415658132555312354313901000,24795342688717003559885,2505892906980809614469024879569,285340734711818994744169426,2099749430075310915933848212436,388084079742198385351594965,302264220284781501363098582,2416735833167861145145346495449,2525695107773648276458404778970,2317670402008789161868189242331,308312981777792936201655260,2525699947904559670223688405981,5709671416650001251793502589716905819424723934,30831778316589461103425851427263457,270825064199759061132022755,249913038346299138246847887147439756262,25962752021863400147115333083206631,460619628919076135833965544,696981374102832883205835612903788915725291,302267467019816075650634733,2179007819572222628763344966638,2416735833167915194939288753135,85080896313483610685307660605618066417,147559723886840094999486426362498257906,156867889997223168094090578797234754548,2476164203885642158507327034357,2179039251643550627919248626678,308312391481982578569745399,308312981921943310526551032,2773168248785530329362929947641,2476167837747515523384649094138,2436525944407211570107343934459,3733781919438559667073521161212,264782796933714012697236478,455783778066684812883104767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3474889639919754794824566169997907966161842776017344508316062192510667895347169059561240199549807364246828482093038932516414957632663314928070182054589993278448717533550042965379725679048132335523287496542200941289106019018483895182827417507770369329612198549543099854496571494245980030382434584444726619501197777165187411613836553968949881071865612752163770853824857953788602785191031029968975251679814918431436917943748549079078777428091454732752936112343812275797375529389733970647428277922256363179664686235273353382495534235468630353951803942845687825986636265644379977315945349722626033971987736564888942952652082927089867174503938049806245472019419887406996640226542770875629404714263911975827982485479524743843845864605444624689319160079851021180330767995520513635214275866874078583330749223925985818214601337841682696892844763282963474488072845337975687747362303666897286026496222176643917210747711567243626528546198627682354166845415999396653280490512038114622965351118376291687429333173058825511399676182375486916381985697078049637899444806684897343256192137357472423260155009242014602903042510054451315308767370710804551384476222635399912884984954978458757372337892867200331425664233563907496146858601443229774260230830146837885812475584146218823482062118780233087269502041656985891261233401811847048862494057540045340067283667426226507252081272238390994767677381726204513100833198978642952513925283252413456154167817940739287419515288109532628842261843543550397079610009659663520144970317705645079934249777695697553112401607360168643055306645283270046207032712755984346294233288598903003950825341003094123563588193646618109635427536892569976696001960104148339363941297937735084920865826632867640350719594729442640825167527433957578282536857140480359619101074815964148931963442404132140652232860170734070062404273409597100295507617959751571428436577537703862825113597783747943584930011523195272071552157122200245440285024366188971922881564549150574588665386591076974558472356234299937822658559489571849580083488788922748836988260521514506128190095108029588137838197241508177462519725520462555675796047752677079999197084998372341178340894403093957163934625695534450347970603862837263562432593555814785881168991077280143769843542496194723812771881320099835608462173591893813176204776731656871498758532233769659946986317056382962204547468404896843784013051024565231703668875599013636798734165930313326043807746217031331092037105525161563686834321030956716425236222796115502321260618893954339117179444622789728344592874813493404712946160044858102845760500389879210355661078196263142467918373396641196374484142264390610737295730428142310591401219536730419817864980764701274479440820309160780186781043032916695753342986000531929999030459639814822070102513799175543087802515119125394959259315840793547269174378038203803036844267613904332911920621477793370144791173805850119523742319218939571449008556647308030870069512552532912116833612032704915007024042424022381861516588241519682477652990347600714452412002189505870914141815380009941741578393457890183658040255840071169956246104538458481181099504369265342633700764779369435941955036292910113518746951486061927918059955760897695830652524129760240390128976592922675920065742518836671341031598549074082001320530406358676886947507740748297095246220312102677014007185925549739481323295665950218486853350513688574772340570957818705592819757104085783158716085392181461473917346344502855335759178870737763881469747283912986415436590813169114925772393939733614864614175860702438262553867273402549500406742681049480456813742291109500866154481372028961069623135597158511022419017874083319147684285970040438382961557806257256923451798089376838648603254346244757148816218487167461109595094746911032813054470284462151039605158456322450485495386113680120963164158754251497070816892902488071379339384741993370308982779549199809665942898709539757385174111485412790382929703478952273984355523863041664304149101236113254381142131501031591401270596892950941147951008393)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308303831273901288814613504,2179001772729533281170834887681,411048357058066173695497219,696981374102783355927101626065837685740548,218840368692951995351569414,373576969906822835255120907,277153449070441320806481346283101099024,85080409565402373451361176314947867676,2179022327420179975438831588382,227301668748550679466710048,3723878398533656513547049145377,31583672470044662273061,2416745504574418062178744144934,203121971115918910366684200,29856974723800044570495395517994025,279289906678997778231399467,17363723546047939949305240491398188,1852175931837223747287237530674,1812561850580091578490465555509,17769470778161000238398614088029240,30992789678531565876379088396981305,36306615475246240863291,286549955535124646797251645,10304672454428764718536550725424190,32026574447605503366207,3723985993964926174641591161920,2337458098201018016701543388225,307100218566825491315856451,91354468772952370909614726412030001044355974173764,3109858921414632362678089487429,1285051119897362037172151371831228910277704,1285053114875170652350454271282865402811467,26043881727984345999176293940335697,19148892559436573398894741836928082,2832520458062155433599218324564,26043881727981984815934859117728858,4040787420632753455921579234399,1125473186273193690495435806302118689965776031868654691,9612937585880030404177053209725538007038655396531092526186,117291216067217618419757989511375169434893341103230,155537525879453838332747405843781391487,3733781917667456045622029194368,287759176754973586400646273,2218658173031323945910450525316,45677323562231731524274072920384882694458347558021,37045314008291889779847,28337495925805704811657,295012731672674566862410890,29856974723800044570495395249558667,32911838036754411623564,25475914766627096899847911732515981,2337507670653596706381431477391,1388516896887678726222996641882120607732883,299849025210844260129281172,1350402617231220314772453588674158735266965,20365995605281247586097345128961176,276876482852898336196400281,307094757591989314265683099,152879800381494265451073908781067015326,2317670399204721928679705547935,298634195532335740548813985,34831632655242214118563,10304662541236600580203819610641574,286547741313379242513241262,2476109802076023400422259463345,696981374102832883207163850541287111136442,3109856503562993133419739550907,308303683537808117436683452,10225193418219527299371861103900852836386578946086748230864,308303683537812519241290961,28042438110221288936659,214004663324583528757728470,27156489905753658496217,227305653569584767202825435,25962752079892577412441265270199517,1862070986719092325309359887583,2218658172441028135552818615520,4209150892753006033583738459361,1285060426603059688532028642188305506768098,2357323175976059072650696004838,285334978570979689565918440,31731534681601819612393,85080734133492979066594167933251491058,19230042004891512724051655501550835,249908494492307686162947882391715452148,264782796933714014039348470,85080896402689043596751803175309972727,2357271185524969736273956115704,259947093583189105867265274,2476177510334664067738701993211,2436561009897618968197820126460,30992789678531565876414268742538493,291386101481408735602808064,34481304692310739782954165007095042,29856964820279730287453196325000452,301058541308287839143499014,2515764992124459475734665368840,11329998275099413043622835685104440811803907339,36602375944750834128141,34093618750726335108367,268414002169590742817281299,1782836780018253565551082476820,4143813095423579415,461828407020607583086941464,2218658173032098587038469854489,3050424501049698372587767829788,18243686561005654557808087485114705637470836001,308303831273907890179970338,37634727000958949561635,3423140386208716069,37193104124854432077096,20528116209849976061403708368622890,1911609144161998110052523808062,17525824341162468728607610947966273,261155133526676654541411651,222466703393909317098968389,304676020545159103629890887,2515784337298990637261568349512,23909772878988867474761,27599482034482358162762,696982703330798934589699265315005591983435,32617663014660034663756,257528946742000473762338126,3723877189608053051911195858260,10142413177601617588666006243120472,85080409446566169586263853060223276380,299847253152285948957168989,85080895838114635599865756829499790687,270826097397773511752160609,28485195987994196284770,369472147035493,37634781048553328579942,2386996251510862224852137547111,3050435381382074904257051628904,36749337333015270102377,3050464403865959064571037160810,2505892906980809517703680071020,28558900518836120726619945607927149,170823972517887828830719740351494755699,1663987281658921707677504771445,305885979526585640750290294,44214974365898902536844484252674918008472383722872,44214974365894249751705042562472903095274088568187,4120019202840080170391631828348,1355848464654430051047490749235955831674237,93912587309125650587803057245096777431146466383231,3050387024349290319090063021440,203121970107112593835693441,36306507388855183971715,28558890586300848794977315641628036,297423794045288006176937349,2466271568626570575564973413766,302264220284781517201020295,90989450219105611911955673713073059672983361295754,31584627239762734585227,34979170576848733148556,302266286590355729001452941,37487819605291029796242,25680714304861597832596,35049241881443712377145271124759957,615300976753017211059428764651775691265431,84415795567531677508404396564602951065,305893063778893483495560603,20609305291146395414755876084651421,218841106670827709916255646,209168962189961583211582879,2505799807147490068256904484256,30830500685096632955841576960923041,36159653829664943248803,36159095574643086366119,295005647204103770776638888,17687925161664587275744380991051178,696981373615926269470767868599715203159469,36749301299813494134191,1187040492330027617438443118701383926420913,2337449635720280714297320445362,257528356446190115056555443,33797732162838648165816,3723878398533872664338930374074,67797524626382444011397843746247808444,124297260395041990661473296509381645758,459410703171492704633394624,264782501767774641478079938,305889374159862760184124870,291385954213784485354706376,27585225986602111447124855753577930,33507541039267740267925912943695309,307104349142302925967627728,2525695103493445145635467236817,1355847134777367443422545482879348780570066,226094366260204621716723156,90989450219101622767189114682154341345686369605079,1260165177169609706096111527340017896493736958324053465,13630789516704225927292148277974491,1388518230496991906639430156033233550906845,10385851600772502340019491095221729,2505894110002662237794240566754,10705577402895226992357234130283889680272594403,2377133843234203761789212300773,36601078573765005841895,30506011840789780536712614140745194,475123491568997776618755564,3723878398533818590357076350446,3723878398533872664346716018160,37634835091749663348212,10883814573794600609773286360042929405946893819,10324015458384235351360493923475030360154237236125947827711]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 301114441061250958113923970802652270292686064261672094578978974629273264442625009550244879802613740207774341070477811417293853142665642029311352937822722677051357790965151934695628572780433715542804398361516563088064309557854356680023951801468452327865390185534417431089914544344435240024952839033253591880921808556816767847363355299185302796998662476532932700332952717414485934155607653736216166369027328899965179620273948537735598788667093787297230068384875143063328475230894449319928317669554701089291442960690955958673933564738655047516633868576583594869868150532548689424724335771752789694646105632475540168065132418733147258520362918139830873230957186577999531639741577314406430973759425174297193994901723508198414994780665428081617246117772048142422163721832439634066563955210296905810035317383398170215496452401720724630680409431742101880775964588168972386694270791422771811185518038055946017244076193885776599540406277881839604488671898411212103313011467770890502471494814508453957885081575062255897668378601133032019018819601063244271502282957554424983189043704930938696893134856392647497460175412128762482166348144913323876072299593729825304782060057294607217462203237757335364134874249918302987733254465791848113604689090213728992582175134531317899981796668660098331035166264847128142170020022584685124419026815868178693748445648047520499640508818738930131100404353367450774003388006715814508754074737503266664229302536256366186451118284053271072780442578436447986998417337128035165116377890894203356605961389013185028554221898494868725585458340028859504951407238666673115497058662679404543583117019087979911946511523695326569867800553693645682349608796545562100612112891951324842411993956913351490798628926892606025008560056875735836368291297669538650455914021187137351955066860450982387429100219781768189568476159985601445501138532282267531044270363569508652342370362094119872477282997891610329032080927481196903765598976402388945742333221561390506907309445127465706343613479236849748350694263944492786769676804591227168995906907268212754115799685516037700789134222805352402715097651407243803773300647216813559427239094952416872539990552826066531320133206729095281627850957687313292758629161855531401904500347871968836157175977343765834074794653633619896717090886406993165217446844049349904145172079904782444553105776875145654705317058106081594012382694034997058020843558676726074202462909354557385013531771110400152605268493283063999421094624990207207680966536654949631356401566262211060528847263099652283265668728413139758321613024158344001670964068900606827104172616696319491136495160274579403546193216387153133861811277150650239226735354260117292679151945452920177829092279046093751255279164067439486989617626170959327685037486351398440635882911728028827002511543380705708123238598983777260477399531075537452906722206946928429799711888109962147009854003667341248371191076301515204659054794729211096374541612666002423276825696315812070245403515256073318691137426517454982838917400162866478568075762839132464367598680268777087889989617713525113792164631010111331055170782274352944016713405904867411876002522706787144076839706496064680282609154746280987739975600488040743101864098766280581062379553403402388283471797772999673671762673923616260326673448983426257859865317854485783642464219140220226911622094923323479457904771033705635197587300536056404071067714558202420682847377179618288488207409666180254791026187279002196107796239797617903258452303795856856140711236545891037992860643455175387673139056632405199649036129483176789123808733765488600902603613586675235681365891221356006261636098573467707597878849499449027192237162325163693566072618047056343238067338)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5575845161403293275908102450942037030537991703,33797822254624552359449,295005647150023189973276187,10142403264407387631154403240318495,37634727000954654070308,20284826335851861729320266833139237,85080734083975374691255843334925358630,307093871986212386994329128,308303831273912283930990123,20528145916784141541782600226706993,19148456740462739556785849406527028,5709682301696517132684382637595283649372755514,2317652268121603055211787490877,2525680596383591735890014737988,36602375751210209678918,290177469963011560450561607,33945143977044304172616,138253992101407879100215898347505194569,37193104116061560673869,37488324131611509560917,232138551969911445382239830,226095547032158442370635351,221259843753699925671810648,2545486433547042891812146779738,31436639006588096058973,37340461887071689807454,37340011494119845041759,35569556421802632582752,1663987280330666062377869645409,27156868263103848158818,37634745028553745962595,233350725605710460357809764,287752830210208947914610277,276872497851709278186280551,459410703171527889005483626,243019918301084286475343473,454574999820965605759784562,411053227052551430178739829,2436495720228649453464509322870,2169124850849731419436969727607,4209143639198070324804252407416,4090276000014495575089557378681,2505894113692605527712733599359,3723878398533908750318340183681,3763488853161210071018967537282,10304672454429650288379272804374147,10304553583165017636569135665092228,8600633083084024112648552952436357,10385792154261403704605976006792838,33831970449157917228006705197618823,10304672454427730908151317367920264,84415795379343029543531424819310106249,83086648750910034172654521025814075018,85080734143412215417198796830121137803,169496691514600756586147933799960254092,11463938880508502269018927886364352713759921805,11107110617132178985172921622065027387179144846,59819560017913150879960194246011721361,169496854308714830139764693340192052882,1328590646215161207247715620122427906004627,1023691663359497750948041213714282748483220,14317775398827192630992840816747663542198670997,128617809089700860333219428829049656055407378110106,1137445807864647083870656279453923267145172274601891483,1248192555934793988723529972610682611881254232887858844,1017711189074136231503312633237279306549221937459173025,60664682252001687756168255950697324383790985523155014730847915,696981374102595161235098419262841076455089,226095842306254599969642162,305886274782577213576648372,2337514925536680037839022495415,1383067065512405376094352912977562283808441,28042347963452552648379,1911609143571648241102979339964,279289906552890390252820157,1743228743095197694121862141631,1274163412085565954763347884287455269230276,37488251812312495724229,461847149182795861154797255,146890079366030557442249367263327885000,2169074072275526449099242215114,305895277099907959672280780,2505874764828293120124231489230,430393531643407235837728464,305894244640800547561445074,19797890041790804217986280237176533,25962752021863695295038106232690390,232141208715512371920541400,299839283726515924628969178,379621450422038109479048927,307088411101351443051353824,80390975988276670066457851955124010836098901415656,308312981921837736203884265,28337333719248204764908,35130401162714250326662263813969645,137752239000742619627779823237392694635347325785856,691534197289219505776512079511221784286977,2505892903733876423708277282562,2169074072275490420302223251204,156867889997223168094144632988953220872,296213834703536110908839690,155537363630074483623923312809081050892,2525695107773648283055474546445,308304569071606643158718222,268410017024282097609381649,3783299521305050719057461843731,203120790380200595991828244,2505855422014891020492617422613,85080896392779479686604555134277326616,1842265156787323341012868405017,36601583168240442185500,159525534553725716498185918089920780064,2505855422014873001692840204065,2505873560772323853564369966883,299849025319003227543574308,2377115707429132776198171268901,1306833179064121069555352740368888683042600,308308849382854663074551593,276871169560024181851690794,305892916078840100493891372,305885389230764286928852782,165508034357877941549331317120837097263,295005647258153567937763120,263573280728146656814143282,19554590263066253201888247389886260,383169560621908991149091840032848311675872798493054774,37634727007558166058807,25962752096817538851017276697384760,270826097595949486737200954,3050424501787622185336264333116,2505877187107096868479346939710,305886717504445977722165056,155536227815159650196889953791322101570,203123447468136687799113608,203123447468130090729346953,1399409258295316364008009462473724395788191,696978715322273227605948756215245447370656,670544266209352282795980644680839685217867098177410985,769333376514938179957702084086768407045553939165747146,769333376514938179957702084086768407045553933260167137,36601799402618561009636,6302379020410373744440726603667064730016716105154261424126,32322569069099636365311]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17976981749662181378793265634946090113077952848442394768884216158896448718770066070478052379201773914509244299916341587166762718453737061422318557580228851481003161486473478998346934598018444225736167568105791301128645925832184056331722157566169648455393137143554753661872959532785290067448511446631562077231789091297261312618806279735935070670854262715624516701521149975023146892739989830743517484181709257080169386053825541957316167581123978357059424061644259349522101824147016801878658718493131638408256821823381428958388587585863407161784897176003497086882029667695252228252659991675575569175788502433180398743034622853290593821205310976346452258833874306908551149042449822906618405872726930858138434175753352919684719582633334296650085980513613861838162160068002150014709353765470591957037116142784154702132021726591579430684400822372284179588832479770239097278955665249161948196400277692907244008305350673363938161860926912598112295669110450965309837773588903785427651199574822409083456109576464896427623134403728249468104096575823050837146710409231052979782372880430664934491941275134368963653478805672412414639442956548241526367568576239644518411129946452192150501154967320822033673600321700599112673317236685686720313619669153308756001280354801546600765472076647679164312646984209852331927317985111826249812592613142626358750021446056150255408626621106567032019771442608909661294792289813321586030847286804072334175376705887967468826580316883359709384934395682692445971153033813423708120373054290459917149492603263565000015017679580570370756051844510838756317516956711158946363504409884809231611845921639849201603705199792595022340444623710998702417774543747604363697815921499147887904744065465465085189036870392448380568090335897781577913902371683665050381770536411923213622796872691206348004135011219342945959224198039483163201561139460755838537307141589996043050682995341373153434209423278857753222559307711680117927490942206025568514064917432576271884297389755267712421547768617358508132200062915880221962917553370867529316272299775803060472372767850894293276412667114727214255175715306364792776831591556617455782199324780664032833857800174972188844858156314338118058374947142554411104326338741727667185650472924833719893484607896157333475829590766396081390809694550958134752481347288294191597561548981628353269746366604188971808318232443178541815014145392354947736825847381301533611861717527329556104177952256409312185365546401531657714340969328020482617284949147960639665924390160174768058413056872354934214621440567851118959028495310545627932119913815513553781584516546224681015000203455428911147089835712411999719875553461733514993546576450213350565074516899796960523431183572400247253484758658659440193378977986846023443853573570373680507660934098634268872036783413263251491050827357915059168673145635241287660155026371131881702319997134848650564606422267542327076122292954256281035720162332371628262419448728723056105245048151924074862742042769421126265785208216710900466248023125846892787724401552512725082368421790688659334759219047321126664163813639053769703772991473940952980723360269122320266769195938177374962649086537766378363111415370670211097415987145320279605422357004407253826749024370825107249310353850156531510844810134301915280261386808529162400112933198362875126848991267277317376107138282744653570137744278701480)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [299841940489869561345349707,299841940706286436114241612,33059411971728812841082,232139438260495027335862414,28558900518836120726630953609337031,22433835080338885351767,11463960655256184636916251243399679722864777614,20528135976995314944658188500900242,20528145879304637138533734583376323,6302379014197341334627748775704349311483229872328652626377,1852161422218433069928047450571,228896807270750104035260581094833052114948074700821319370325343442211676887526,170825919985804215274309583064884648423,6302379014197341334627748775704349311040508014559623387647]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 243024301207650479712201033683102304418726851799956361535806557909790583385766247101883895873544802894113148142210206327677169624151728277778052362368825485445455181218969156399992474633284241960206154917012613470026153577651653649270712889037092987527465902498940426010945516482471684029506295116506070303990417326642012144600555748462651251814809710304904699247710843396883442262278613793484648657106921802931232566781155895213521223902060727844928015194337300817336928007592986046138169421345021083766541772595480573757997166861044158111445196834150685854512988564378298248027888451082767191734738458868500154132886332330421441643766683178942791050467050944712580827783871795557685827325640659433840754341058551858282359360112425237998577182946487146811518872565442873467765275930703910390157148461534770140718447116075808319156983067954538113674909499222603115819783204299842806167393226834102286805605160844376493110828851617654982827416076654053387070065078153445345357460882699760446928046653484207946348296013142998709702816021291586825829078848676097748863425099856512373296796189896177892258264180743827691258521776027558495579956926109352161667338266028884163617764995203489072236024051321166519169262979769549768749596892251347752770343728902702543363385980723710299308693421966028459413097939058961014763261319756970479621781880618752329971637508013677570534589607755234588872980424102207585114861570895934975437063643674927800681672851468435089692485876876734374375452073329977367408083601388068797388888659662154307451286337131440990099226672305917177101563779907921093337778611613143631860769887392721090460489362363783595717397179384088851638245024479101008494370956295071680134588006836268998794481887182499383999769191746836956517076713028685662283744423811650608901278558465995218133146827876537754443438259915607698830050500711202798657630571413772129039786489483652156520132063836502592668995409571501369324002922796778674420837851789956518667839953279825088123228375641479569443243196420187381826031668169717490431601690133555431857702123147394310344918129223704455292251295491377613102352778537131934750822900292494412436589592749552963746887290187379421059218369087213775715737428625225913121667618254328231290869936640978886587233844538514652774142665231277290451135167432936762956641188556202720901656149586658528015922976256302738341587150737019652309817591987219690448111118910995861732308395903161017776903229783795158815565534934666338630374496726913304918935535063562439035791129642993360349931187804686512492932692080404069933787765604255907175879606487174245094965083337825615096830160698694725577631150841385115776179024581664563251070434065594798752931155563335201126272406690255529625128810975335662438818804528867673290327903827741439968646816395221928212916815030172498567975711494638034)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [302259202175839141010152079,1852161422218433069928047450768,93912765595277269700583052272421143672642742786839,769333376291930727972395852670202298427301314073729913,769333376291930727972395852667782823420550373755329431,307103760629918017554520985,37487243104964090764192,769333376291930727972395852667782822681850083703790579,1399409258295256938048944656139909007154164,210377887072750523273976821,11374741344232656110176526387218658803794058230,23319422911065019685880,3464769506390290300118845327409499874316229098970887510769733517483007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 414405022019929532882188823231555072835800987645361594859563701780141194434536778415668077887614209355792825935897853677522657394779101279260901343308201301873875970994095184387955478970594525476305346379768320305951976898835119810960798094170810316379732308926724881187568383065061809409381691985951820451311122684522010215642719232796098849425113115765037900861644433579203493352684687940995701530576802784423790601819596823912199230192043700398013011036904630268118941419614580630095535097568782927883218520819302332458310260758377004816775007695073749725682787908225119463443820499654591602161988279733840979963195450718538547903942423445947922653569476729135786287184566405060807111510184978545957096344480230320569415991223897140102981175670460977832825094463393919898671662936820735777407949728009373947504041781328994607907954595400022298433904269676933215660524029034179958501085813508884618902221770199521993070991960468817383511044551052082821419376563946654823022655322697333682445064079343918719132076847957267687558269149705701886707678895706510662794383560544031007836728796136962223495653363178642133330600064800350943640522026466127205800880368243655312092289170942280935706696960467960525574816843301120344217483359429822771389809325557376851461922396928396901438376861205805425647522960519679079384100105148474816493563499493607482973780495717323301106339447167773987032934003690523041410073346075037243992806802265787945407466118414179612268263288735987366817925543291641849651461566419662015261871622278929534937737475635829046285408859917482441637843168583429859115381708515103994226141485687701246105816541902288652755362306487616148523106408190963861919171818878024160480560240710863458809402880206316525776666882203813455620854149774542384309953135274214545097703415094394171955822359124711113627972521751600272099709837671300681297219401869141753326980230823917920882769387163514690145193320922406284136745105037323601358600640834254481789490025778959358454056058943424635302046358570437213110291228341414051475131345803069288934044121104395174049993809224424310987518193717832094308476219543911805039379208094545477447308487427136680833377523064827108342587062603404942770669634918123546244217021604072397591439265454819203590625790576763929374379283605117458173683974675592840836664524168801016199303365407482105613015000722654386727784965105115239286959470429028828988667181370888515792246679753153260395251595290637623014840590065955455599630624318429703184845517927056733702574923096157346879448954796114971264089225578464821038471162751040276172284896652705563822236126412820287502977253354347857932576519200181107859429497334081727756093507265886777740124724361687431353954080478147976650640824864610881249241039193665882312463959565405645383683433324855404456006245527659317656457321797318)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11463960643954744836496954623098242339762871471,270825949499464973626776753,20203696714369596246749858442812596,308312981777786339131890870,19148783571140220876688954304928951,305885241656822690489343160,233349692479933945427303611,276871759909884336914472124,301050276284162521898818749,1388511583788788598091681290216613275245760,85080734143383198392956350007671037121,11374741344232656110176522845047457892239940802,6032620893468080045755205312399306941917209204108198943949,10304702164988673757277914946903246,92815345738944633527722115046566898127059174038738,6228732414307814963951045440704759280011762237049478061267,11106805688902250942440939296285006051182648535,1023691663359497749737934586297354733591768,30830500685095895032000235791359193,10385851610444942238925406371912922,3763492480380958365525756189915,85080895838114635599865763428180499677,4278471909355921905637561998561,302264220266753909519621346,763342315169715361360469437279402281310011587632045283,1399409258295256938048206588121814628834545,473913089847716669783809266,2179001770811017847712174939383,265991427082939928335195385,2347411190672011276258861391098,2337458098053444077306006510844,305885979634683029877071101,3367314186239072009213235207422,10304583293725960377582953639681281,41292283394237314729307074441634782280913281817861,2337458099824367543776212196615,1399389981162814683444638798941521685257480,2179039251643928925887216885001,2505855422015125207673240853770,14686178065182070543226130614459660,30587141411496276097637285905603853,299838398426794626219515151,203120790091970217423969568,422945496728860393080507351677969888919790890353336655296119184740,5149955419768897306565936656694865632169223111099943736785201308835182,11463960643954420218902046800336731078802021743,2505894105427653510566792928636,301050571432061099081244029,2337458097758242122335665921424,17850679645947489401656219202362771,422945496532688986843577245097098545262214919164610780397380574702,203120790380200595991829999,6228768340210313008096611150063288360805371089996978855415,8631829091648983442524884845243420764749620955455173303803,10527138774198784011760921447475761842079669759]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 149166599033095672063596299278397097141631431310040526234996515336295760940469425845053076706433502601571328315825583755553080968253046296166734336843210379804310191034506862667859886652746835782176582733213136920311310432745443609942957801770061820805628831624549452426311593026865004015678068856812829787358936683445140401401425980716094423511511072446016634354927485555092774534265659745431090739087255234885183166764724255440127145651443349262297005779713700415102137185414412069678259625987748568097571990979961462121680837532297242078417229862307720834469653521500806917814122968690725114934175486416024394210646345073373421288841241034565425264218575750357563656882928149444805742235222841839960895717953207216589976398147075604588236249471555778057588131277325435821991586811288976890685725758253346281454584322515541988401338155774250397130473744198333598851526369602285090877430570778780900656053723731234106822673185720197015957276706429900626370641940007852963630126385771407251869611844951477445320438308723953526134451500521660224914480267590947107908841776463322259471953421329467535545593564999473197377904832347765903319533354326479030698536335429162546569323041730083375549493435623258187839227927177035801456255224836228484408344261720092283488265563500656486251801216145552074728315425926837512720072952300151669136578364915741177913545180877376355056559439450421012139368253447856338045360293554584740800018534723715109605234503551461311857732777595250557671948944410857469426308709324911561777553193766519735126835192318602834309838702832602655217723240485232104007910036794075112027005607666973589268514607628752760650728909206390183495168772029588049900524615797088270334296504811281993548454553610516135940963363584385280397661478161790707541199798619466798132999732465631316354999433756929009680301676616031904262206145791520613125673114977166689731055021612313749813880591221933849909716860044196107352243926663676468921308562549935207118380491334798537168315708824277091621961619369641634732303254214366969560244605515661873013825082383337874806527823200544979322942726177507875008760829805329987745692723780927494157792799005914363415272381499898541665002955030754215040588208200122279297037451919260833058701691262121408367914372610686720995689761136665143103938239519768733455679887094183849506471829979974448251048153087317720189104612807489030346226870297569133980857701256019568252633824169734934765951673678988006631643160184076552722686635586332595648949728618398306093313990200979695882649001852494994301583730942645981891692892428322073963238036594692038169242058282544848246498427301934171708053005804131698412632217127742514542449319284322848751390334192109337613088949029410189871568676320683605948454739853454196562860999363185198148334629826474689864801441770971862116876054316696787322801119198362038583472444282632632954683213121824491063027278836032676766640265219640028147211761901792053543624237154950923369537609600839872809904)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [301049538324314381729177265,29856974723799454220641849069543095,3723878398533872686337485446841,914749455099658364286264472475621459631802,221259843753730733472227003,10972968550603923992478006673278454491239423683,3050387024349236269293706845893,285341177433676756256202438,345601030388458674752467485912773995643829879003419234110099950449977834282704,165508034338052766885897060695154106066,1812555803146926324958976581331,3783299521305122741461758975701,2466271568626570575566047321820,19148912316906225125729595191336672,139588571568818932842907852239720156177231732580066,11330085400677624840964939063112227640493481699,37339579100177643249380,4209143639198070324807473798885,9219996070721983798225603072662782355120187185826428493542,769333376291930731295465911460760958126958246649667308,305892768648958714129424251,10705577402893279851324724840953579966085472125,30505942506474107692912768907485054,51629088956158253915131921201344499037071225713910131369189288,1274163412491412232960030810222459547295659,233349692191672781339008942,3783299521305104727055732285360,305892915718549933965877169,1911606725719900918852208074677,3464769506792270118222628029455252863381617366421329273073174259703775,51629088956157888539924044277706690882902857458560089462153198,310731275328113268093100015,190490160520013770902669481234129733689837316150557128096855394928483591900731126888800255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8124512670565122328223939020128414431173266874694716560439127252309438421877674355895698847133653642649155169987354442065715929575908348481754702403199875590346577934443552430153549210370739922965606222186492086760344798326731424366649483969569061619536800083826108196699586651107447450451104596096556585941304405191274744752715095571150023341182239313292252449303254901162236357514453243591948816386633064720760167871359723242181576271762235602901220444410221155185386890958224598686090481683535507611378803209438836663615961607385661822163873783600422302491426437408836169356794224533233365267883268896737843140507560355496242139570981519103738873978984804788879088400421582017788438153586870807031303301709415565660841139106101486671072068069238387453011612837493912930249882855154779598286513122950931829090184367176521612084248149147369246739182738098596400586425070508745139602713025848447208295137756272712569755015110630207288337397652955112446278807757805657464212292146699499032888215164912466443778442270721555828240333757790078152879475921890283602892495521064739462179531060690176269417231630793695125847223966988799734807486189653330586686764756741420208079958041984095161286559568310777926235305557274532199718541235980695851545550991968513179674974157521220543388859782151142913020518010631789881810131843070163527276672247148807164436361133870670730495689392677409932805841117628613794015404669540247673060171824435173395498046891242595756824487810865286028987595416800952660629037231728062860957563224682997125109283985120115210247220797765339573901860948548870496797253861046702943084310691571995398235033605065234179994811064363040379838366466661649455632391302382762654642591170330734874788516272354272959270977753578291648465716843619465228799948488260586157163669874926882939077629716063903646952470770012897312644835104662959364157824207141046825943191968916138538544018158218748369429695394603195324551423960483292672929671347235759620220387762198223809167129607293071316405531241312019701913983879443222846135891251126653121826669719377701210934606873950287528516023171697224507037052260770550938980546815191609980284940905443458912496179022786580345037041047353651547525147829887674186793413997023484754172512497888720715543107829015732889142763353430775296432932635958699519089377935041104731547568007334603078502931685466891346845663526577403356224609329807396500169557729983512462729524023247364102108850835440375953052381731086668122365885350309039240781485281257358784456571077263380374224866207968469487451448713155432387557703073415849474229459692577191035678353674238035376644590348970826004660045406162090808872379691917892824287427636874748926764667513028439219851752697551626007569097961270357363875989062297347879770949802761967411681708510534475558711472014558021775005908685026984722289955331457819624066186616714164603814140332044663452724928894277577349615838700392038)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2436495720228649482054496198683,284124281611710407660216349,1350402613336522241442871705946624800071714,914746799889189085788320324952079732973603,3971514751468765812298149404709,4011128832725897981094921379878,3921997159638240410497545674791,3971514761209655621493510643752,3852672517438259115103194718249,3892286598695391283899966693418,4050742913983030149891693355051,3931900670211633643501377429548,117293000143173036007795390736507029612106801684525,10225313145530185088350671089631660221757669095337778946094,61388644613059327805219347211500925995791365120048,33102556415704730955210029360488497,1260179792498220670494075963246922185181702298794139699,914749458669699214114196137807873013063732,18243686595566799798841288312948624033281417270,3892286598695391290495157411898,914749459643373729428114477731924622385211,7493731031867593488504720590343246193558233150,4119731183408131160258385900820063933878846633236068769855,37340209683285479628873,232140471368281353145557067,165508845783010271029999256279255359565,11107110622448441762810362592906628391737499726,86236982668292640392076921983504943678522333077683,1911609143571648234502419423412,2337464143567985852795798986933,299840317266700586930938039,295005647258153567938289848,218841106670827722264289473,305886717522460378378936514,2505873560772269786176901357771,168167463518815840860728007307545551078,11463960651933114607827790307743828894635270419,7493709252464691983089050121912372868430307604,308312980876996044913451287,85080896392745624008163101531878465820,7493709241166497477164406695743588637710950685,25962752079892577376419072032874782,25962752096824622490822376517247264,32765309057824266592546,2139382853850607218198875578659,3723877189608089100496201883940,7493741915586260765646334495643692962712592678,1257883702847407272653900194087,2466273990020326920764349260072,46773717399172954964106929887760680449160205869366,1822468994720084232015351914809,4040782583748739252703300100413,213351479115639299944514897552012353859,18012919148377662056769283984924996,25962682755250377395123677681918277,2831217933946340855178222841619302567144210748788075286751941397787135720875565398,513810151120622790387409239,27156904261108635738457,29856974723800339790458168908751194,1017734208349350511941552503373588402169571861363630429,155537525938874960218427644640429875550,1911609143719132115099280384364,4248764971648702724182182469997,93181167163172025679492794002769789605712487522674,6253318209186709590708856657225413833557812332972075131253,7493731031867593726221853705652942959599100278,93911471928817892448380319935836441850052045185399,2179031998088632935745348804984,233350430349677102063460730,2456330566888990515666221801854,11062498240358156778966792609004022008005108097,498096329399196022596084098,28558900509164714169720502517014916,28558900509164714169729298610037126,9456430728260001748857281529240279076936917385,30911660023188307902869586647228810,90989450219105611668418170603328744805164268134796,914734833104827846384630898353179348574606,85080734054256348316244412332999451026,222469064811362123680358804,17850233959724215872836854306415001,2337464144601003520923533877658,11463868087150617723639984762641788967731863964,90624074787994814455689503248164587532471642136993,61388644613059327155904885710241736028193162469817,2337507670653596706383847399866,2525698734403443036390077276603,308312833789489389597860284,11374735893067915120509757498900452996803731901,1285058431381456079921341849630519538655697,6253318209188538453274261492215476203381922886893574562261,28162468523260730854505197275999627625198456926781232063975287331708740078,36602375751213432480240,89527145450019997063893385914856695398487108100595,90623093299278510098319969441139055574569777373691,3437801333405850934384187041217958685837667973902373597437435098964479]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 500067292093317115142935612376155096078494366190704956517381930406231102392594280246856618053577663005494145827750713113627529862946678013296602943502387279784089403666901305397703128484940477789393144207228315182209463408483074670621721211325826039181320128695428902943496730678383653232211699437871749845339844676770108799180080040524836524899638150876658010682006705596109982959301162525997067381836648243861506989376312242826063935738039903872668079621618780911437554582943293790972865208793138600304883372751026666634762145508079318984194223654061268495096413391103894847464992964144675243642882959382267728384684044708215068703375139626248072302649862151237639996504899089294419652434470164589730587403470860088041530533340087620895509925677200715419456082187271432664335374204554966959904153095811448213054931601666140936626969526061536807171345210467341371580878088680881701652247332142431505638168858468036571189366953816459678769894926456730236377227587806473009965728063862717127091748230518894174605255170550976768952791907589267091656109884037220494589121763161650686088864166775853635869976876914528284564988699682339042763996270433567729041555194961549398648072512925097008159630070063129886913718517656191659245110034314198863315999498255628032801301634606529202106950342998363070872902429194184947319241248888538998497491981718643643500718595727858683876912178524687763726173468518249070446652894821458633551229570268408506088783414403227696833745381708012358053254964553244269269577021643172540291309844927599113755366971282556044771642722251734838675589714484560167261321081303426088928863611478203975658455426929760684381491237982930908992940748454431553664103342010177794804807566272603921827150760924621774342850512728455571862959303153480474209163057718387714913266901388826198643027417966862735057749638571268701305497101279292173269650883972287358043029905941576036719849746487257476909251858852928592952132888655555311596758670131339773099678969193237854087226451982478455599713169578884409701258647259403511507283715286610918414330491524538435576337451507640840148925492803649067822484984627124663535900791841254983940893603495999570748773766752924923218715260975862696416814151818008155584630822858729561096672343301350530166068928395611932685748733790179328935329227377646943370848234570853595169224501911439269202963866829117386705397095502337240991491299983632109651839101254712861709660349631243406097150210282546885825172960945029985265786229788418429519355424170740770064534543447305051125937786671572531434032014576966111421419212732573060610751843771570856684767500680139709028378593780492148236366752535547771116554204463338345185489407802794961202362661567621779379579198258515605576079554435733827192194561025214263879569630837092635763779475160454204218389874467036144625176342934487335106397778613323425854883003737804205709142923432079798914867675996562761330874951226723790928200100758564479347096939783612661278079780273875972049177195151611626148415351788626838482289292251307071833309791406226435273168185368060185149816027086991140741637736694951096550158772073568959568693077353475062207736924941515977384817865939145361591211650364978586033868638939980409882825)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [90623271874010179231394401588936138572236996780554,37635645818847963882007,224370586222855978234609918861397741703199968074354847276101968661933707633288,33797912324418076844734,2525695111019770718121760629458,51629137972070318797545870603896472976780103544457578862093099,28162482003232457491750900411944971729980520429487300890662144893986808691,745385575838063110063635502578074215646398613531403129,9456430726265186041019086081669417181077349262,3464772798604902822621149364118489598311095679921453789566849376330655,11374735893067914823386013592729072038000731046,419654286746914538769589410215662503677277230371463999547176657902,270820635972375050818724849,526612685599079457285093002613025026254404824560835776841655002107,1881890116605854540605524747260,28162522443152458217710592412467634927865579439510610472201252307595437054,1355833838764990607223109604908187910185983]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1075911281023209158440221860258078070544060348285467584314003533917707639802837273593518655497251209962053789203956128126533873739683931441398570313769444997600733546065601545316667253590144995068177745437152053447904260175206892372925332951221431718753142864450479164692614988480885719300445410262881267659845266180208556472231905521321817106502745374801199884668484071216003251472530945942204318676594776063085318975373191240640238096261584058806533805094936353443496628313907064242072691872605299620781419310320274548858291538343422627054787836762436665861877540689917477326499492684951454759176734347742380544316237653735135161460083451869819750059028937807371823601339347495977423240059630558656574207178236546432885440102169774553688827066297634610428325505730317773276508650677807632792610134198508261873661325693225139118322378115287586381220335572003374670500795357949583589893049842227078810224317531785159813112848574994210321505772958922352814102612735711479165903063091827825334374605895960207125318479624979917339492698409733815098674573068332502419972882660992525486288115784963012218454633928661241320834260595453408271138640537318901976066905201113079834973846386330377692802068242192622114897040273765897602821139443227868419554759228294255559536170619870783036497858541854347919433990241970173092708725493751990050461573201680324905392907458412928143334998898643985250132667435663150321461896252615044935403461464125186187338058436401662817145491229709754322356395613266918617817431634347764407716198811914867615239378717339429098360705247671892574018377354400336180388802452797438451107016423738537135973670014947039208101879806737104345243744824838342685676670997716805052257768317640282195063131337646109025574175296504676750767221254594776233028345184468423199072625935282590442656730812489054340162243262871116503131384749794766111629204011603182033288838696313148714547938746125716226617906824352410645354080990814537741624282179433846608980759927891798637591375880115172501140673030515472820961787709501924124316729825703041352988538097469180190543839356705891774888539770055732154552253086775435087505132529701990367447267727929547436728680693005785081720899427677860682569418310885674958864762353177880087462483538513719127798261204420199817667392654367156809247991501521550529499144215309417534823344249633958820961469327067971317396100929207233022858670508724204611629727132401715373981675152794000316938337287685216572487987019484253029593665803294689422007820758818503939860771886401959746498145216666720985818926954106738247065075465644943463988364168019979641946247320738619312866817852038380789466333942698734351099878123164648532236446967661818808205314371827785659183319055374453577845326257984961216744824867463524648752956201532124466454477797356297133119915181603240978272737977383150962626159938980493396866688355455678484296905825181846101458409867590670824077275478787697)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3763492480381408787072150283298,158853131288477099052987134554372842552,299840169602647393511416896,1034570063735885040519894489866705799750725,2456305178265898500045543842887,3073802551848052508815121406744365184574806824829490124798447412585559,217631442692999842339497097,1742361375101885261485782379924036588151947,169496042437884194769226539557216068816,14037091436634949591913541152285908,233349839945800144047219985,18499667235662476670417514005669138,221260138991747494505653527,914738820788815203550691652900368301565209,36749301304219057399146,301051014153925468938708332,1911601890016640474734555735407,15416453767772203485967539201746323,93912185841260913071123578272658298137900360148382,4119731184140443101868460583931339021494842136562680145335,301049243086313020036261304,301050276284162521898296761,310731423965073725810845114,121638560965033267565212135390021166540,31436548934595548849614,299844891680750355571582416,30992789678531565876379096182629841,745385576194847825272360970181831409308952672137323986,6228816243121226863909629223116287410403103902066188363225,270824178611928333387081178,4107749086650344924,1355806588373983868078873846835461120861666,4107678717906167268,33059159596418252711397,2436488466673497512512098412007,301050128710209930880230888,2337507670653596726175056700905,308303683627880109984097770,1248207171085227671917806529496052273163764770525095403,1862084288445315304944275400175,252573441568105699873661650736127026673,3486222926243858164775181657589,7552640919702045787658964781530517482934796002523858806262,297423793973223808626894330,72450228210301701258760147431847208444,10437935793404823728946753104966368243311977982,9220415127086767925684013318102978579678056257451813185023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 50078336925475996337945854114977094961525378244477131328025819791456930027051829384057033678678459016016503682858374151880379933516913710200496056430342537888044398966226738758397415707589501275397906301554917405180971474405316421705244474802509191703213690241890806512966486142752592768581429448218143784235490341904417300177121145658867329264165049869344282192242673704970767185927077027590372377746514545033987883406969093299654566441424608935390743916948802652258490086586901370994617531159161850388757541133982247806083988060104949949265938974971346833154134957657921998726495207746407065462332671769338417053964641937534270129002916308190273084513480272889584071509096533488636239220354501085476994630026540663305250655587277428385022499785720887349359096529695297434487416594028915577357541466313422449879348192856247675111491138725702641170620003899221349825674555451800956799683811673327890428156866179741959806102256418044570863791652212164869555602245318696128896900833532015882923020879852382288708759535073373336868364053328049495012849366201775396314754774941517734344199643021600166234844157870991500336729232759046301954845422723660490492654832124343514478963571309650854817380879750139191502278658298131172699431071846003920177235823589373242898574756376189666388332694260235253975735017054892599504502872507990824221486780441485396173667988753287553439607864841904251169024239148540449441716304337117598068002321390709183089438551776968827017022282196110163601571762425375430190980151923622327726090636816832727829505196873358890495922025177046004160198046251451871785801622353162897075947223461301095376541218878108569732166737155860554437711458256779637417801175288753821338310420992720863639063593021779552164401040690980099377639003021393140505644624771639493513619530625238707258460226486652459306589508807376298855442924374296676585692397164877823001465940681678746517111422820833102228771348600647496328716508271500844362124974754959606120163112722302676360510538411981179213378359579375579475613646211665322985484862470701650543223292132068364184909230902223985069255842440329951180851536562271771900270796382680451781748894284297087620255523742037298997874661151825025148533944913861183351053026462079214958333721454173725671017037313319162984449364911297553513201353030011210504262370868326585490588568589309251333309746922373681259899375524144442496742820187224043818167951962407430703720333053797576437752878668458802099524295457163060234042884882890051544150856884007193865300039290865779763894407943526273629239087869586148710318389816557510540761768623985814522958163488689967391122813762780393172582278907456531191917789053073791939079087559994049647614563491804127159269869124751800922846358174743801678591443083069325195470040052458168874790316271205439804469438412565380005851246925126514277076655231073819029541849116925056026147149120169646898143840016799552281872352854354394072019610913585698747383324483895192289198433107067153299731707059399428180739560595493519548961382483783962276069000220)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [233350430385732287898363395,11463868087150617723639985058384169297897596420,37635303532075701675527,1862055270683437321935680579080,152369039439114706044654116160754972966050112677385,11463960643956205169988417543368766541855467018,11463960655256184597290079990003346545336133131,11463960647280816622580584752580504183654065676,11463960651268500609935332371291925364495099405,93911472124833165570765766123986959738276028884494,28485141944798668760591,232140323704228159727871504,769333375756680179423506476640722782435495807536080401,37339507038180726318610,37339525052583531095571,299840169602456078488184340,37339687186570310460949,299841940706286436114245142,28485033816619727234583,299841940490078469628372505,305890997725591199973975578,301054999191141112865400347,461828407164722774384027164,285334092911086967051560477,305890554174958949322237470,233349692371847553833805343,20528254824074199179693123840517664,454574852247034997724980769,425564321925098646422988322,1257880076069948437562737534499,1257883702847082958498436785700,169496042942964940166221211500536931877,3723869934872273547237672101414,3169263123504034425896656479783,1881891329073755308344841184809,26043881727983312981501561618966060,20203696703488673520364641367893549,7493731031867593646961045618871921380646135342,502896872974625385773728737751551676124745500197070383,736403917659438176521336197250978241394789821671810608,1125538955943208975303224281994992502348034689881810481,11463802725685777886765175773417523407991612978,1257893375286981864413713475123,1257893372925798622978890540597,19797543378680824523145540501349945,164844069010805937675897599639363528250,1339473700024883159549133969806997539006011,295005499630151183516182078,3763488853160777663870545045061,165503571653287208247139286923911374412,2545513032424336043826134099541,10705648194917798234735869345264355773775095432,155536227834943719758981676160710354748,61871234506986974374121004826231847528206841445464474116106052,29856974740725743986920746115442545,61388109313499483281547761814523914308360536794994,1023686345798903406122145866152624929384311,28337441763843861489531,20852783340498275064686309718927229,7493540449811145614820207828497853678904092543,310731423748865750737004416,10884005153190320713434165346983912170620528515,6302382007352516127906834909977873761950548840866003560326,10705648194920556672152526915038904631705216903,4468072241212073865,310730538305150212678526864,6302292197711080692460566736196466713938628606335416281078,19229883489322478116226542666524664,6302292197711080692460566736196466713938718684925033457657,169496691514600754814918196137550948346,6302364048420396605771776023098649344264803308766915471357,51628377683651730883531525163050048944988138292698137006188543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 433624207312152862027863263699747147790973029392702182710408425249760740972060642709847142927485774357374009890211220550957279028182040966504377918590421539610464866091701070809851466335167262615279032638871767362041006094703541654255853915903052948988338332344060941454616170491500163132664984658952954514506862648382144207543163826928484048262617427714262048890371362197410975305978045648695795236408692140646923229578067065239497335142393449868107145858055589398936106421851714495259170010490534796852878837134956656751168754114016692253650267575162822499752321988220864137154466774365047669969433540816548504810785279995949436809691419003798745921543195463315559649932898816241569709389630443265563438296828087115751989972378521467707867106305044357554817501096024971656546425116488030262461658933231385268542487691778763528216548418998857564360427399638674655763997828277926308900713552795169696783746107468900308173892517200439122176347925866205477789559307440268359696122199362166037690027393467185301687896263614050753028147747618353687663969741362161786141390780516526349793587965034732770565043085961124895407579022994857827479140400475699039280805933933444371577351293815866361801791992578391714492370982105002303925956972775416346175111385339905778198590695309286345945556588335992698291171939125800268137733913198466778317857943944716896063621229161412906763859781632710165027170499180536406668307447542442077837635436022911370591473856402877244553660344827104284888067342837892199167383524925971521345735197608975606741400118391278218095841490811260560154460654003729931512710929597998969731922729909096253981353568694167103718516565486178574972210815599113568966250361848759667826249026008477764844106625371156605702708454624076086759588607120852197208637590502723848251844869817008189105062424683268623804706323859483101655530860706847444931752456046116016959952985870340729528213066222283420845802975465869489165920850034030593366227569679498633214205512792641247654638439487307971000749938096682214640493892508704278816074744392880207433461017288970587266468691963575327869933586312638577801197896246475263065805610255137656468898989214177675490619697487088875817011939652072720427570047969947056172640345907821545387951170081430019642873963604940534061732017410401984447324023892715124323353151606391076580306736698075149851123484637880322417178749002512413204215747301728820578773892518237701453098159102493356504366318940318510811378756504246616010420574410934671211554231042450899467982764718438595709843520956741820600079711638652460557714151615798539888758780549322778574150126076605328109297070812170701462950926285682622014017455899054757102559124418945485425681792290861414018394585217862183305918394766095637322520631081530265383564715898105425227831606653060056470594238042315376905759623304148398331539470453424312590747969140919638005049054781817502290431865618246537997763973141431241204278546661804906810961019092467495498540977863954046589628276905269869931070594616342937596666203892237434306939232844895954135911342512521554981357253235244767799463817037208996523330442784584251163738951295784376826011052336129835353527269550835387561232288655982091925784401342)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [224372795253541970067352412960925354952212989632991992969089241333823310145592,20447046011898444968406301624445015,1267801731894731082500184090713,19797979183146072394007623774644634,93911471928821216411251477951270348279280204786076,93911471928825869114974051335261689466386312866263,7493665687683042392767060768374501249753754072,1328613910220363751044945446242529485597145,93911471945161416569172774955313026333701607533018,20203072711582911054890079804991963,769333742202557942803593021503388524096133737957566951,93912230377389845698290172955466057696507883432431,51628990852494009517048331467580878237595319520373255414491641,754366138202501693501884237165490169254047529300765183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19249879720002543672299849422138007533307923943015203691663207716232766380586800835858454761824470807101203532655547119675961295508016516986687444136717648132019001940070999000406378959494298969900149903446987187484922266552789556232014557681604808501543657747751626430923289146464792919625142411001922925007979262835498996272658080282128226085016634511731123812676421701848067528886505958060656206666299404453178254422623543577094004849508127650305889976575611115848517945348713554129732255467708019039207637256988480409732539355207189395768019823315587630494062024136147607111930343343630826268065723638482590923575472907660398838501427455045524801941083619217470811353691520024041696823485768026542877475601417580204156353861938286984061999618237096983478703991406914344346190063620200157570972963265024711569817728899877072580157488442421241533341955407567802856797474973583861132145555309073927072484233567931384639085027292490061384863754043584052617487077808993299840615020002545440958170585272679801090065457841330762187290846249386293422967058612860081489246676055893275466939097120762939113680514772269335701677678560334265027066525544845189397468723489533735818145415931364248478636611330650970210714988578696273916610104377339874041507581761390685388659100564327974244731103955285452577756651525508651673842056045471914541589846381632200824703730864551972608079550698966302435560134500340703931072721834960509369447369193162450292310000259237579372897004252317112332684330110564661540102357267768892116520728611280059960845523301081248640397444813730850477605682008855415326260699483175285521635798938945846995900717900071611310111489933688795341318311402417835107710716451041561282427240841395461568210907770926060914481161329027321522046594579533132911722239222638310380187351415682293897300396731215928307277631935862563817213661220410926805822395370495961251508640824208966300900329754672688777747727589710197313903479999372628051131899832543895649695805877859764931956923299668758649436343437898446456402953953178202550207230046457617304612997309346775610691975937003528715620147651217330791169298559978149415678986014483688956982765691748073886999307193042405787555434990854302406838208871244364280393917863981392415257640555294765526838754562533553949716790719306626123543382856789884256760627820392651601692536683707755981681386549657644341102341016091419369434336092384593045653078591561048887828587976922827414626279295273964836151723673445214325852818906544679153390848549535442902228896053962488237667946728165109481353782538050777258607335532340192502119862513360939597621661581298065905068088690841269825355904839905523759370459356486495845002504652590469708675706034807127920068189758040071708691793020603520956291593883785399438954493388326330996425304314557318692445609533743311728426384043783914858550530710740616218338052530702211511346968167813473030867717248276272554)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11463802725686183643951596429598431182408919566,307091951777225333433183065,93911471945161416569172774955313512722461363547082,11463955199436549483886631682283671830559730635,769333375756544060494400774310588034637374472919985109,93911471945161416569172774955312810053167354227672,232516745784439085449763851431204885471832385908848666201069085360449872210943]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9432849514613117290619297470862258440237190581002996834102077292460293891235819662509492849967020590337571712702014919295434455232120526778348917212210692191411368028128310009251869458317737431543293914589386563193950630285472195997204347565858616519469813001790607922009400127371665484250909227296572698409077368496268430916097274354914263966617335506912181658750550609378117758271751091203342541417057012813593979958960990547335947563447791992678223433090042472998322529481660632221926810589790782578153965989732284640133679151756514506747412461436844102375609060502364635824111995134976622661451609898836033671896206401479885915402232766549658919804438056354643513075649372382387274988116264462795895358809326080429726844631645376675894081479528318261641791969952250995503183530572513219871507064882040354181204257779738423756542301421924659056498113241365603179005372753059008100209234640619364543132034860040182300919413016866280797727272748770261476295145076946600143007304140357715506897961906537572145584364009864290868856173041659281151474818996681646375402544350933478838572905859704168107369416252073707461012026076724457129115954054290054127082002520420498293393188342982593393864975166900951340563096477455893231808538032770216326898369257079265966701949493272281026572544873364840361061590024902541430511558946916941733250069877131247585686443940865553299553972248076290629350093913049462550628738701020216285465263485340725287609447841105757189828966678264921820948419783397249382239931983747399289104378952363537296330849183679919408542087446270358353683934245999431157524113937863643277493482469752037051246955308364997484676244926827500696586853661639356466833418402653436861021431252738684834268469206077803043164774296293698544764682090964686881052333871129506941968948934099109135136586837779593155196447728400907176687035655464286858284874753764025446490222983160581083328356327539368530451277324847624432270676808428756471019859836737726689672287122864069287586759535861415705593991060432653303546819679132098576985655719399211910395202230919846638412520628653999910416481642647887742053521537657406665581045473775185300489034003887308398600555405957630097976470305540086432124799452712001769495316030768433454464961182049092814501418959006380341664972760818963279218163175297315824952469337296446338749968937465736250432138796012039027902003082900212436822087062347009284409482473163046708848051695778984408370072753648643782186783499528166220606704388465944848700051083726445089884559858555691901495108547983570717925423792408421425180451806414014392484995066590888807861358133057307119328941342391881975949067567006579241012106832741189717691117587533178187081066076715739529010642575581946085056134029205395382995296042513980924180042942244655739391108441839898472)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399389981162864214349560111008557942713471,3723878398533872721526152506497,1306841820668686439800660249030560608169090,299841940598164860685462661,308304569143664237196782727,229721881895328937477123211,73923269767097693118195486167753230225847151550302683478043791,3783299521305122776650426035345,2525627403647438611418224438418,2377115707429276911177456430227,84416119897888222538150001747999337622,297423793991242609478184087,93912854798255405204844578794963503243999015349701,170826487982393919426866406170543664596,769334106507482505339665152934982885731409959742352866,15603949491956151255845216479165878075839209888148727276183111427902982563391939554815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 112068353174071225903001782785440696102810652058357706434444034748394105637176647313530026986418797630018318459078654958934479248808153695098975609147939935060288099119420660091141792396100753011088066284615075791017176607231864994034867908304991580097313901747327986607817275616534583751472014222185297313173508500692989233764100081039126785067929268810006814322795843449434968521985151050264127146583518056479510832047500062602804397308292424469816717051792009890794502170847325185449491841521629281479872842419166857660920613831211157925089696731409069792714985593362624590533569263276653432584039643091991059494654108985862516181596376050551900518234566789481244984337234985444551536969932060925210880466112639280565567032066475250053293646972720430658564335257698913203742744068576602404680895328077284752378895044330615401364486121845616552573155177815209698647475673763410368793424797655420470521178188751783621866329178520637111220461329596831194650192014972889438058593692714674422479028675077736715621228574328054218071694560255216390752738221471541959597470376513333402746762157525979262723663419376568398713078248294533185968595621490361029862497655070341281621357947363327971903836766787686357479543663455985319959327740674449883114741838434258064008203948617569023976997984525151400493647459200844052029415131743581905069602728377309702052498467614645676515209806908456314308226201114071138048869186161521055274413483368866046114395989034743459078464039736057245861686501334012278793257027778053376726248562678745133968331556474854385510895328279816835827242624921258195155008793402938572027156443776675166947024587302678862485648264360414811629394590195530482127594351301223063195504295717502885890474317259803220067657540486061469300359786833515929064552246953945070801362226459396817473914052509414937408925020445971359939429122785134948442184221804433263384743357422419683250028769642391565971304380759203864950363664821271648031071161468187064793076647879608716546875130997998635074352156473361161689933294910977611981557707089648269183233847019889445139183555365935434083856516180875334311406707739551057185124922699756007500099635749651150915188958120548247432459527646348413951217554221094987244452696403110987196328965343235528553908764148138887956713243730646448430214550447325825924514626328869230119696409758335669308742086514263142922670051401092213738897043403099282799842035388228818159227776321201385089150597907368387914296082078826272860079578794129941482451287409377154738907982655114175233791366241446891497182246373528893965636858874209434683966049935050773907857167742864436330873316527117325817003392720993706781378997101528175947254261510353971595490553356220871346975393142440357985412061401926181981261630823763076083620456286442415617236830692034627669515840858730027537438670427646768047743774264827093658780961650975804489616420544824663998665087236506817778962574791647753465592849405996)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11463971532990161768169504247432041860288491083,1388500948666985787409017577980732267310674,279289906697023172663291476,3109856503562993133414639054422,3763488853013203726672420580969,31436729082983253716601,1399409258701271560372868469162129795329658,37634745028553745444475,1399409258295256938048206588121814628839036,170823972309913902083418014962823736958,228514579263063391565262470,3119722547176363657377157164679,1399409259269179029275115241032652831338120,1399409258295217305831438055612763285499529,20689919883639926498508397926952586,286549217377131292467146379,276870726603950612681076364,19148456740462296942981457896550030,19067346923597937600145199618862735,233348806801969623220891282,233348806928120990322142867,286550103253192394753191573,305886127100516207978360470,305886127208602599035252376,228513693819347853506784921,305886126866304838099283610,233350577689427087616913051,233350578031724848552881820,203122709346136952289898141,226094956790470441883152030,284123396131972642269048480,203122709418212138513870497,1399409259188049390860508559336863826194082,146231713023798284198149815903959920293,166172810664572085596493051637617929900,19310765548192003607112299222150829,203123889198989209928740528,2268127411224274621349735182001,146230333572347556178152107916022525618,1822466578196682600645664190131,2505813108578330964297600216756,2505816735651063825149159812789,19148446835732761494272061688000183,111663751843220015171663143612746706616,15659832769823417049201929880874681,20528254824074199089377036222082748,14848516570173650633046878514851517,20689909969238099121188839928114881,13630789516704225927292148277980869,111663752279013596839953944164252069574,111663752279013595069138603671012060871,479968344648700631291539145,478759418901152393321524938,484804047999225539195055819,475132641442308505797406412,2270475617633979093232008626146389154606798,9612937585881814501907884798376034389366322904086359191248,111665294049197341892448867941690388177,4040839406213956415430910553810,13630829150130953333196330930286294,111665294049197338349845262081811328728,7493747368075767234672960195606130459246079706,111665294049197340711028503516633935582,111664320344970261942849468713617600225,914764083017061426386568851604257792569059,15879045343442654701397004835046213583249157860,111665293811454818530733936573678595814,1257883702847407281449993219822,137388647656470295760506162023930515139329158950643,111663752140343758044618678271417134837,2139382857244862179753859854072,148888627304638136134987141152580579065,270824178864266266725854971,37634672962161467305729,3763492480380958365525487562504,30505942512520507894598563736071945,3763488853161065929439658782474,10304662544862787635142154567593756,3801447146244124451,3783299521305122719464814522149,17850550900183403722107629693611815,1143446733721359469023861845152952735046583772647796529,36454369571818324635443,34536232493505190309686,218840368746979769531510586,93912765595277934314660172894052901894446575267651,213351479175094277213506707967919959876,41525139010389254001548705459561130247310268813508828511861121748067037009,124961712103944639999705558238522257238,3109849254287756101743765598039,1399409258295563947177949362429989611646809,2264846170137124079298686043624953422098126683170362453605593209876319,17282435451309190182627788065091424,3644650234838872595242509938530,7493747368075767204958772032486221415399272291,914762087633971090495356992094604950253412,1125487801601826444264051550917427077841342075304685413,253228319048638126180440218127293558637,2268139501810870539154642710386,301056475002632243613282165,270832296386511996796022647,162181475358154523714864031138149838714,769322778263981645528538058874416500160860506742337403,297423793991242603572080508,142243623358560248810873879190975033213,85080734004695224972547160525899837320,27009258270715322576780,92448364626950307265896610951514881633497807859600,10214901094901950101826106956627067516956716948,30830530399284500495442688662482838,166169159345508062112373721164206583706,769322779379029796485869703467416771250618612277587868,68697714047903646891481162340115259156244784033695,25680714168521618993057,37193104124863022018467,76534544089014533186448514584782549412085209761008377706065842,3763492480381408793662777601972,93912854798262051912849832656743016787798176051132,282921259470781905940787133,2109704938332592719011907383231,139580900112470638308626411458699450967888460263360,914754112265996385836560789522497703751617,18661797760680613730648160872968131,696981373615975814883241521659121436209092,85080734083962077393206224299293126599,93911471983275036317607941964645364110111139966922,1355837829613103192037472309521716237053900,162184396282660407584032445704707518416,20284826335856732030056890752544721,257525994920628925035196370,1792740300332662745948470128595,310731423965091317998464982,310731423965038532850397143,2515783127635229202075478142936,2367224277700580879266473062361,310731128745075759459643354,288958509060575424232566747,736403550098517699391115895621224468506566339419451356,169495961308245780162544843755862896605,1219707598580693860304878230722588162928606,1290499623180206909863989187138998754357215,2218655755032849376381345476576,310731128745075759459643361,169491823686779487982192268678192705506,1742361375101885261485782379882252998782948,81852700790979158189610370176252973570542972186597,1399409924938080157815483147394946203955174,20203142048316287855844989022253033,2466197818395379167677514002410,1355841817297387687451154293408890480766964,2367219441554580562980744998901,170823972309913901787477324515375001590,585862698844299737564455262205368443316425963563810687899782426619,90622558026938596715809878971242337694153073504253,17282425545369105600594378799460350,7699760491625304906179727914442282325410773838730933448703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 331177319371332997609566218064773122783454918986632470650536019734577902996968737100322428041068693447212235720418865280227801600311913208448197119596677031375768633471093377303336033646123334215792535905765772165683130555696762434396143101294575398394363899781640800736475596001701983716110163031167234269355772467664756789911857543513469523410633998180555403312043885256326694363846386818581043402217645556788482584966550204656178434079363929280304805945836959431700900064762194263819440710604698936245716006236632062297854607913689299285775779207628822030650570966952814072900278698431637169844309957917288721524037168035603358421154334411574666724429041904483086344619209309611385980917097061690474736945261687932638685659393386624079349910971213199425368779544520503738172344714439385688363720588205368038807459329158925299250547297839646930049162451720155734379573107949262370743393379319360626006445719558759781624266140795926807188621679764908281245551109332096202272089454042033722059665215347647066618799954995876534169701914818246331086703344992125242783345892170520530666151308971047353356481379179958362022831067571596881065466526037569094511964206025442121114498917825722428986298312809922229673590194115503033551403827696466131877627639570313502816751981844179798098959748227356834988219802967580226809576107178225381258129011587111900320009911513002601471325263752087287425959896764830794215222087180543775213998577660573736767750418882966023515294240366472253078565240555383713347348245616475703751134293113210013432913550623529729816472153554313613909795823056169121013128536978716806047850125690396440919540487960622023540422805365956660001018562513013645759752827143551802488139138649073857449146180743529654196506954517433561072509655724366880396914100031330079984765932536308677574543574923679604127959518257414246881735330427318772827801676271324698022352808795717955048487162228440181546252197516005014969891655255398438599360507653840977531305533277717282982662382742871426632695009203069761904024177569166661718429132593041649244721411628669619562234248540257275704603304666426864573684420057457153180756989035037629590415047695508921508328147550707458553516108394607000730191193688686092517370850023092917780278275301490847309797990582552842066819736512578236164547072601760523320800469163737503304222919113548965880465070272883279601002648670019276209644462123458129338807039022045786195309912443287136400704655479875359588194333569692546971867525878156196982779456150999322019172954630421789703292029136109765067342793326200501987592632653893871145957062123830797181034359241772872756298208575316053048048267091580378911996770663829042865901135372930569264469194587255876598911811622920658744765200772269443987156824702971979280194692987074208650607239721176845832975368070241048836154490350605501836692657060683562430596119053884605354709290851770482488699206455282173506246241478956612470656911595757997840899898650366911471026141654629132669018770552427553669961034315688512040471136085905578834411270510309835578004239025555730921743687945643718769156776629887955833777827197992437377950652704898920225877374508564595996823951809218855473869152341291762100233466976888060643449974377967006008258600444956928124324372381184821261806553924999810367621614282590356928705511482397852878832418628940162597198747293620078877185881091652302891095826383291548964731724363168772559829780962448429531879124238280903668116571003164392538151139586523296292921206442601081597785703776528796620558022176118359749706489670200469812227747819720993394454922626349058615575101111589686618738645677265759183358544054062140489928686763555800785308902197669519290334592470510995219857645454815781203916564)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51629064364375600983612221608421628063045809240243082966085769,22828686593468883221335252353395399712844802116891025319948276406632611303590931345547,769322778040876174938105691235350187412080602188624079,502905641984688963877002289896702949987432577534767317,93911471928817892448499220208637493689997031911641,9735465327653249700852064837136139367741614593255865626846,145066526837150091832153033484987160419278565028066,132938216032259360084288597902396502246,218840368692951995351576808,2079954714274128687559286910703878406123755,276470479753039963986030634020666809352537817435477036876952482039,128285918086627443236013220946269974776,1001912926208221162966688514966840410255610,3723869935610359491758892265723,11463971549608838090086744824934327691559317916,1399410587523252722964079491928874909184475,1399389981487481803210833961862172746461660,11463802725685777886765175773453532412727243231,170823972309913901787477324515375002080,3464761276857825761816018974761930303428123133533133154621996250477055]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1581092977446239894513941747138598502776249191026335411215779080959993439681874660945892796668432510697856725744622486122343343606654950120126797526383402289847150426072497555947720517472679900882582170946062963414283979187441953123415616294335271546677915498182502406723858648880513127474089986340821620227387345037483454109181377355917328550839500209798774074743427127270806388317245241611775125687139224452520062411057258792864336923026546651239290539981665582765557748839119570491334568502495514093938034865800288307868632387981048907779186495385638387914327829389425348550089719153574135774820796609667637478656883570928027504513595426672069128950978672802864680259212823106712687687337459891862902595305774140699196739302290730389573023470632066985822447783515143006581551319277457275265263182488443323504116274093019790174598225460980421166131348655581132183464460044886134509228905475562722691475508285178090467323022924530053377399615869585645824284938587939317039874723888187466796844638403963052653059069681348227891832984113836828236292217299267001747362901653315995892248927462818713198006674851746679738044706564816731565028423940073094791595462277212833417746486371901044645410727940116644457743379334991420741677666828873403415449111326276305617973070212478031750221616564089900382304049813792379580793966507477402097187342140546852560891803643648790567986191442349844539109153567840309971694323284546026787658162783689940667636694416127790662788485390812710839152581250478642201204471417688604403892470704401947841302556386888404287754600633723789901143451406039345441340882318823887728904692026724994486733208149565212709046925457792902923536646972105886725827963716107162994809848148274853212566253861578214774742040523454206919432178614958433812162101770660350277525154434662002312704868150136146833338633106614605297005599829991690467958125487584254240707322182268811115238370032719539054193686773194278798569555603722045075723149001864096799577778447272063329921311767296557673755180907240596874547978164012076004550787675653470256107960707681352628194489841250866301065119382973618499830049886886977471925344660723143951897038828046829236601693111338003654296332692262026095438426554568524747270013187515049521689931284128002700789375355610641023509212519100647168142458463703002033046823300582835170042935546099585940322564771135728582277289940647490836903783263079985574738718851691551633408891163022731145528068611325423845637032908969257171315481719920611978894098494826426075592199794593716810108199245792663488792428066013660072422770990302648858843574331703773910248132912206720742338801669596172828810820776053469543225171858057033400552892258690265481475860585756535061314407276230061877754647778743698515915998654412766803793879164327854663376971876033410874943379225344845813282662592047483303989141696730732579304749812978274838404915687614346263046968699273428)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [18553619822472311416547175723394608267955275089990287944237386699664601665,89890558366548670679558674615342541302249541907015,1399389981162814683443014620760911673308109,1399389981162933538991464151659685407372238,1812547340222764378915024942032,85080896392756507735118851717140034513,156867970829722121430780281730354131926,51628377794412729264002370902293057509275137906641688954418137,144237221963322378800130459210530173915,152211535163593545553418728330107302876,1399389981162874117869578993943998650135517,1399389981162814683447590818546216777036766,1399389981162814683445081520880654574957535,93911471983275036317607941964645580282893253751776,11463802744296430418803493584276371889152340961,6302292211231398194369105559335855078331476241828350800866,769322779379155023055433878592693766740287005517951971,170823972309913901787477324515375002596,93911471928821881025229510166986833179422213026789,93911471928817892448499220208637493689997031912424,2505811899652511327678192956393,6302292197711169895436705720730613702676018278512897012735]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 43395624200374934074251586859030602617042780346492860843279749897066029179863976773443999666906608805522890854577979132657334637379081546822597062342117628485280648563348547544297929487762140540989320584512090533586853152098491900233289018977655687462265960158833145177159807004896508590256967902424995100985037693019246910100149441640493614824564370950644686298550851731735664957788920074956958945678200974223831221647049786207395232825874550695760165406495104426593126674289469456530789777652068389600346260981310522574099665520919213183793013855884023530185166743403768013999026791603277798602579381711972488547488927608175806006795108982013539171790697110703261612798908991189715175078857880272113791494486094436142760875318996862629224427332969698425543651682898028555019452112546828179542882295993733207083925832189924194034949536599488054566383377812809870917064419513044763412776595254428453621002355928505377398047200195371768371364922717235474688183141015211076199788223532511262668263384047747819295321848880967477796551918077955861372741429210592404625610891753956000781940666577910237852291083542471466736648561589950493237094537842742202538246922258417243079026029136329482956097720156061533201431400120012472770174918153386785274983245527668597616744689364228229159823261213204462534989983482614188338373199512358870255615440978368830750244193908365789321784095265398489449977657277261098283098846125993496639288732317103630380116455702036378126573481515609666194385294977112946733921367046413283931151318618037234595910476487452584439714283084337838419316685282344409394435663608800446038793658766119405571675964943451273238188268080385097502456704638253655224298282078577693978605929522641846390341161296174463575397335404378447045097213089372457880358159348074501968998410360417094775666888237586513601954383348330786171281951912736398212237842711623443616796088483576599008675433716971046066792443140840988962209259458836162347167478580340845210295554690011018097587641507041827594939915847206148190157121602150509571284842865962982490268500096897063400733344852516538403816182814980402350340970715907034289217250572529095797732662649050015721513890432584922513054623710127325502326234243152042284083169646892473444960824823511333003147621229982336903639906716199906793581535945038260132221739622161158598202172925086084055831820618629835418111996211311286580975355091799359484824665265416931793981463423477505889670156818876854492009746760267856401506611306828843982411552344857167671107942922466969956529243131685736851787267554566301953429289255335850782069010498906813184866414745122905293859570509612314312342192204598957657218111184128654786818483886080361693158525983573680932626158246308042580295635805487238639807169345650747310665092851190910517184507814768695182473116211329217496754987379295307706434497639498645188883559486812745046023755676)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20852535682362536839291665590269418]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 491 s18 13312 (Replay.Compact.unpack 491 13312 12507761701814744386047673591877114477666057814959415438279297061426475934211038162986748757199062340315192805031266956538788822225295664362620480631477764160511106805994703541309835744085945869751885147962758267379189430896415154045727231505181696788578979485155396447599191366266282758421623266023710197011934205505514417490101543504073852712458944139156344234591975534713421401729644911925862871756114350500074649785827390803231793918019672653807415480958615793848008512510387634729175754430260892071395190886751426056526259180488786814155776315065475277792266293697925228043534968205386426400823204311563744750411402074312943281651294898471504029583338951886810303184990275413268058280024285133178136927406093073584983967171719045564987037761591249093502011495137623681820061960861392298154610075760400489510788750160576041871069982053447338799176818238095079451573209732211364995487062191566487307242208915675396381017102607813057051296930864419952129131706182265256230148111378251658625288921634056110530433684448958791577173124684884229924046774507333525716239716457536585825717896298733684275497820703790489989025769763076110996359395194294075261339641656528391517471906480579058750367729322135573489054176647171948290029974160429130953893120770392423197539087117921333975919899578519216249044051672765207690948639945037243681119056882663957521217201209463190652298644524358343987344556847725297007817535831646363570975982086733638537366790548430313561322444618293619858256673240385676972089449827118673417615859278772094976551360167765700136515544042951074473531984218911631933485229910181090651557294955395055736371122720992141198087717625844501517604928130562914810955094386346133412538956838108481271228193732765259871181334811026486158927557542854618355007772386541664787486471277443424966910432599538038342831674168119903961088647893872178151332043398282559807604873592429903288127655195912778067270512677733006425917775921897011883246189027991926176428209130212154424164776556659861573070863682664989596959950849240632024904440040615464217707266083858989942127415347064957701731082087787925686453565327166689483075868257917950416829008795279535399812290596626890171367910103966658796315640177134816853826216498560856028986872398818263604481875914323214557043539828623208346314391014505029011199393838691817703154241795879046412394156711168298660913518258642195589873033972549882704411069844304074041495128866557394031279518631166523390368647840876051710013142807824587673731827667513537562052582058809183435644180420503988698037023851044378693383768023366893826298960179046551050706485297227181600001138045079022662204259355155859880209474902744103725203008834994689767164841633103041496087456262871627342000602182083440488223923067139115154351566280028307042508812067318990106022132090849679243426863397529273824358627011309954361148853061870447553804887309018224360869792)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337514304870150696864765803987090647969824037935898967417028608 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13802
  rw [show get s19 13802 = 231584178501592337514304870150696864765803987090647969824037935898967417028608 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337514304870150696864765803987090647969824037935898967417028608 : Nat).testBit i → i=40 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337514304870150696864765803987090647969824037935898967417028608 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337514304870150696864765803987090647969824037935898967417028608 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337514304870150696864765803987090647969824037935898967417028608 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
