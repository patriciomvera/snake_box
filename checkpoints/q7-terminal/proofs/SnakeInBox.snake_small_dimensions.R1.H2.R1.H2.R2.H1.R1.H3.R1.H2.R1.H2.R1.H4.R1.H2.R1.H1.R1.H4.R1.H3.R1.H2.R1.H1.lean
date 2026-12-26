import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 39033669476355) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 84122371432581) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759))) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 18143082831885)))) (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 14844816416771) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 29138736029715) (.fork (leaf 46732801122323) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 7822230218758660702340))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (leaf 119307280507017)))) (.fork (.fork (leaf 101715631349909) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755))))) (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 1286173))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 103914386137229)))) (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851))) (.fork (leaf 52228882915351) (.fork (leaf 105014166282395) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 35736342749209) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 23641983311875))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (leaf 98417499201667) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (leaf 99517413499043))))) (.fork (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)))) (.fork (.fork (leaf 8412526037914533249156) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (leaf 127005875364007))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 26941055131685)))) (.fork (.fork (leaf 59926672416811) (.fork (leaf 59926403964965) (leaf 33538393350181))) (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 95119232770189) (.fork (leaf 130304812884139) (leaf 97318390243469)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026184060971) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 97318524510351) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 131403384971407) (leaf 8781505959783715651726)) (.fork (leaf 1450033) (leaf 35737416622125))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 91882494582086001678942224))) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030849681)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916265447589) (.fork (leaf 101716973625493) (leaf 103915996881045))) (.fork (leaf 134702322458773) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 136901614297241))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 94902964506261946789871642))) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026797))) (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 68723570860085) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 103916399599773))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139100906021021) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (leaf 139100905971869) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (leaf 105015911243935) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 9371810785588751483038) (leaf 35738356162593))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 55531042054213))) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912925767) (leaf 807167736395659413314345648134)) (.fork (leaf 15503794375) (leaf 15503909063)))) (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 57729259987013) (leaf 57730333745223)) (.fork (leaf 119310502125765) (leaf 128106595147973))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 7181279307))) (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132458688581) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 121509793849541) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 123709085556937) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361344659) (.fork (leaf 1744981) (leaf 51133264076821))) (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 121510733455517) (.fork (leaf 123709890928845) (leaf 123709890928797))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 141302345490653))) (.fork (leaf 123710025179345) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 141302345441441) (leaf 8302034753247350751392))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (leaf 133606166782115) (.fork (leaf 1876069) (leaf 59930430971941))) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 128108608413863)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 132506789388489))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 59930565189677))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 132507057873125) (.fork (leaf 132507057873069) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 132507057627309) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 8855513644349823500462) (leaf 141303419363565))) (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 141303419347177)))) (.fork (.fork (leaf 132507057856689) (.fork (leaf 141303419347153) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148440629)))) (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260759))) (.fork (leaf 136905775538359) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068411) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358887615) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841345))) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926620958785))) (.fork (.fork (leaf 141304358969585) (leaf 141304358904033)) (.fork (leaf 141304224751841) (leaf 141304224686305))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3244303) (leaf 3424537))) (.fork (leaf 3195163) (.fork (leaf 3326247) (leaf 3326251)))) (.fork (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3457325))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3309873))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))) (.fork (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3391829))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3178841))) (.fork (leaf 3227993) (.fork (leaf 3178845) (leaf 3195229)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3178857) (.fork (leaf 3228009) (leaf 3309929))) (.fork (.fork (leaf 3244397) (leaf 3309933)) (.fork (leaf 3244399) (leaf 3285391)))) (.fork (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (leaf 1138695) (.fork (leaf 9663807495) (leaf 10200743943)))) (.fork (.fork (leaf 10201653272) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 12886007872) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 10604339230))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 12483387450))) (.fork (leaf 12886040640) (.fork (leaf 15301959780) (leaf 16644137080)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 9664323600) (leaf 125353990062096))))) (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 105563317338136)))) (.fork (.fork (leaf 10201194520) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 102265856147496) (.fork (leaf 105564391079976) (leaf 11274936360)))) (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))))) (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 105564659515436) (leaf 138550008840236))) (.fork (leaf 98967723868206) (.fork (leaf 102266258800686) (leaf 125356003328046)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 116560312827956) (leaf 125356405981236))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (leaf 139650057355316) (.fork (leaf 105565599039546) (leaf 131953878499386)))) (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 116561118134336))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))))) (.fork (.fork (.fork (leaf 139650862661696) (.fork (leaf 17046683727) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 6 (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨(m.bitC 12 1 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 23 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 51 2 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩,⟨(m.pairC 19 0 28 0 (by decide)),⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,46182978195468,151736094461965,81369497767950,151738241945615,310099059052560,327691245096977,362875617185810,327692318838803,362876690927636,362878838411285,433247582588950,433251877556247,59379265671193,340889143185435,94567933251612,367281180872733,376077273894942,376077810765855,393669996810272,27651706913,62015180835,62015639588,230917039886375,230921334984744,477242008440873,512426380529706,442056560644139,459649820430380,512430675628077,477242006474798,512426378563631,28725121072,28725579825,398961164933269543421546547,63089053748,55033827381,63089512502,63086891063,34536232497912903700537,204529834561594,169343313154107,239718501879868,486039175204925,450852653797438,521227842523199,486039173369920,521223545458753,25503961155,29798928453,21206896711,208931102888008,208932176760905,204533591281738,208931637792843,244119770468428,230925091967053,244119231500366,512434432610383,508035312357456,543222907768913,525628572143698,244120844341331,244120305373269,525630184984662,521231599505495,525629646016600,31947657305,33021399130,31410196571,31408623708,33021464669,31947067486,31946543199,31945494624,33020809313,33019236450,26576785508,22281818213,66311589990,67385331815,65774129256,65773604969,65772556394,67385397355,66311000172,66310475885,66309427310,67384217711,67383169136,60941766769,302267762492004626020765810,274910391472243,266113224183924,266113222611062,274909317206135,274909316681848,274909315633273,257312835670138,257308539654267,547622563254396,556418656276605,538822176313470,538822175264895,538817880297600,279308438048897,266113761120386,266113760596099,279307900129412,547623100190853,560817239724166,543220758712455,543216463745160,279309511921801,274910926442634,279308972953739,270508584964236,556420268134541,556420267085966,560818314645647,560818313597072,552017925607569,552013630640274,379611858025047785011482772,295012731564574974149791894,2416686261896018120986900336791,2505885644570463920013420826776,2476109802223759511185823535261,295005647204103767823323296,23909610725211147210915,4026765477,10469216422,36780085416,38390698154,40538181804,44833149102,4026896560,7248122034,37853958324,38390829238,41612054712,45907022010,129756600832187,116561923903676,116561923379389,129756063436990,129756062912703,402469848453312,411265941475521,398071264022723,411266478346436,402469311058117,402469310533830,411265404080327,411265403556040,391704363136410020340699337,31289353326164871090378,394124871286943072905269451,33945864629959086248140,200133935993037,472847183614158,481643276636367,468448598134992,481642737668305,516831944216787,503637265715412,508035312226518,2525699939344351588937154597080,110874169562,3050428136091370625695794991324,26714110299565811962078,379619974628471217820340448,379620269776376397173166306,257527913381994995692802276,2079954478262363281442927644901,2079965361398734984301899256038,276870726549865660946780392,111947714793,111947911404,110876397805,114094936302,4209126706414113260082641113327,3783414369405650210799482769648,473913975381508598435877105,494455678061052546466844915,2060145022143449308805405741301,2476152119350389026210031046903,113021456632,116243075321,228513546299462681098326269,2228553225847193157073919119615,3268312835528038054057002471681,102823137539,113023684870,102284235015,297423793991242605182685449,28042366043830084112651,229723062631056051436032268,102284431629,3773395991840173693419877044494,696981374102783336584288512231770890440975,478750269027835068952154387,272040926283578101590135060,232141651671449569433620759,113022505240,27747218134252147839258,3783299521305122794240196153627,2466236504464184582819367489823,470287788290532664729211169,3367337156862788469287586763043,1938474340153056681989179226570437772316964,67797605706495997883648211980384342312,1992894264339822927009259099388007521128748,2416744297419774144189433155885,302266581756288517379789102,102823268657,461828407236833154376339763,10304702164991478401066422056653111,111948763448,301056475002715806500065595,10304702166201142054406405964435775,3050424501049752422387882791232,111950074177,102284038468,3773381483992414502928971338053,114095001928,284125610047548079492993354,3723878399419406515654096589131,1881880445346907620353327534412,46773449806549502104435078530350984275945695023441,2079960525695456527984223686994,302259054529800367040696661,34536232493505190302039,3773381483992360453135567819098,3169281252668854067275066937691,2436495720376259463441191571804,2466273982050450724810612576605,36749283289814641971552,302259202175839138057359714,37634654943360616010085,696981374102783336584288512231770889916775,3763492480381408740881655828840,2476152119350389026202514788713,4120019211105230444888229417322,24989077542822864908519858592584043,70456386216624323759461067773664432496,372358007887384040822149490,461828554846790351815905652,3783298311641415349487571767669,3773371812585659403319759999352,479948568225676996370370938,30506011848043778176238361639555451,479958604479581744309408126,400169500385016218778800511,70457359891139638563532955323616924034,110873776515,3733781910583005487027845075332,116242682245,3773381483992360453135567294854,308312981777792938081489290,302259497341767518455140747,696981374102783355927101626065835537731981,2436488466673677722497690833294,195868859424670205243167119,303466651661380148934578576,3723877189608053071699988222353,3723878398533908688737902825875,116242878868,3109858930269051490465220039061,3763492480676610742045980365206,696982703574088768684406086027454928884128,115169989025,84567298467,85080734083956028483959120700346536357,25962752021863695313052498836361638,2436488466673677724694029636007,253892933046530587658666959617190629800,102821302697,696979375635865440794415236090395400507819,25962752089563983969367094224261549,3109780340941191465814249509294,25962752096817538850997489246409136,111947452849,67798417171261757632956485501488140725,2079965361398698948907810525622,3050424501787622185336264855991,305885979580639835958940088,113020539321,302259497341767517918794170,2476107384224474260752938897851,302259202175810550217937341,109799772606,1822468994867658184605565194687,2436488466673677744486849548736,372366714822651027402133953,163514598081719703039442570109407990212,34831632655246777520582,25475944477188039748974511996178887,3050424501049698372594478256585,111949287882,2466271563903663596975080739275,2297893588806078745407587094988,696981374102783355927101626065837685215694,83086648750900355681845256572353122768,2347400303698572666690706477522,287123632921345234632269049637967237589,30830530401702795198825277953577430,489630011036498777707057624,3723878399124258614864468775387,9317956058027188911068416241286539404453251273538647953891,32470161148251430588901,2228553225847625515833628430823,30992789678531565876407676504609256,30992789678531565876407674893996521,454574999821002989960434155,30992789678531565930450872033055212,769333011451831871378782991529857584668602794890990076,5709682307680071592390374242083761383137513981,769333011451831871378782991546783138294718718532653567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 143349833772359442382112919020403572383624384170526500237644907099171700959485391483178857034417686354433702655355033098569075514356859710846096804493561551060653340871915059619778440016428050130345654764765042403523380261615372716649631429858798825215327077550465255449520715164055986744560690057204997443450836661443467138984857744424052360760714647986202909239336159523906453768497317851045917711204508643696955018757571830690210631990417344786348864652135318072048704645238231362478319699444168447641447189633655732380678705235947564413364302285298029814907250524941289776110739490049974961226634814425655822352511864938564178759755538555243781160114564789362245003718378794132809199634221233965664537686736020272898548448562213006517993690960190600236396899343800063932473805057093664548989720463993245954707743777728677777820668392998531987903626310194864606629744518994208691800682354780163325715808275493323181442195625388059807083688616490916465443544151597061193066575724497146116540443633153760702257776925293343206931714575553519865603641450044797748689178834607305659988894078921450816464498278105258557794728095606798903792521732165325852062535208449649692391728833998581578043028583753069306414638255311894707698296707404266172272249065487887902351841207691082887666464290779804794768446940556004543546012865113502975374110532678144073993034266710339986579343625170503599083633822848456499869776497156882646916805963341608748539235484190971959916636841343639950801607769985574205708972710012355898697331585479613747394256988501652490915574625217602759907944267798235402436089931301362299091004873867082232012558935723744017192151803040735343217841372467718398666688206234619258040913711955350242559617525567294039842752140182589822893029573284734169694323499887596680032854231893375559693843599078665102681744175607188322005716004177613981548938220591178899474434478122907332742556110785442505655116646884314357369883409524818214787766309560494952145306597316584965950932154763384162425386553300744626121969129701056725177502499818088827526645256859108815313434776467033515564767680098260640272653341779116118665578886943183327045657856314824403025664745855256117002613563537015104190475671923199069414419506055501025103049930797546147995603651483647501288188745856279473270364425745515806980358376923901028886040940130195474627848886290164273077969308959901229254193828423171211811280971891023947788875409878157333820336450762534416314793277247310419056340798763003921168844851824172763258155975660118137170537586698618409846658263816562915995014903297252157215749789173422898146177747111740628196562025018743240243275278823764284952851332296160976995679521470894402890300630471848002305278132998171150809127786568706163230108843334514220279418764387367338998531989061450785492122138760034303828739552669704893111595085746063982179705545941267186087554752051928280378899322711897588753824939326820283789305819872064617756555406128678687186572779688765606469973240450293957045762851129247266534207496541264742978261984102416053141992916882511302196990182311938688645179593785276762281530026861176806270314934292775726598150059342266503564761511769859368222145503296763640741917999120480086808110924121526622592213486317154563583656345734333874017200399433355546420125970398362795905376204555515642406340036182641438482635255286565580275301210255545973982127363220351251998355536018996735141633170939895187720659895273534473207984596460284908743486778025385438760610576287257484455696822301617664231181015562760984796650973016674435889637679894979116223210254014286180574839407901303058392120077150510198174661675078522354399046833665544214745731416203484982651351175883674005365619899989709930509583009089089941197916231414684883490216850407123660752601426238634238962745404029056524367264430550349287482380641684585409897905125783823326577751371049063521090930429738658654165883803454704300906087837857496020954258821445409183100201367300358049385815421091819358465241964586204369856580647885872759992852150267181519931204833088340695702067919183377828962821480821521354417276755727873204607190095201527933123708436462684924431066403412087869332823036686670980199024470181930632795724299264994722604352748389378)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436495720376259463439580762662,297423793991242611088888359,2545476756236518946122540257835,696981373615926245292694270235690526577226,383168100815253521239532163320635263188547134939370060,272041074722333990310548066,3773371812585659403318149386851,4540129834176254565,23909772878986988360294,32321614270791040504424,3783299521305050712447506158188,696982703574187872805471228394173193687711,3763492480676610709047746138860,470287197922664710911759086,769328260545409448214026609795900106215645563925566194,2505892906980809658449489990387,295012731564574974148907765,680637185043761743939122031412482794525430,5709671416650001142840272022768066078206071545,2466254643221563339705142219514,2515763782460643896209788113660,2377133843235266624495679705853,278084522940468074709783294,34535655966782998516480,33945143970446965805825,34535439789602838221570,29517817271173190390531,29517817253581004346116,30108185121534821667589,302259202175839138057458438,340930363327552033328272135,442483380261475680100225800,355439244482730615270085385,423138205676134613663027978,272040779628476411782599435,253902021312832249476518669,305885389230775280165753614,379621450313938522672108303,297422908529495076428682001,297423793973223807016080147,1257898213499540007081870234388,1257898213499503969488221246229,3783298311641415378067088446230,3109856503562975099229216084759,35049271596843900279592537636475672,236630168396478300677392952305434891033,493256788495342665231176474,493257378863210619048629019,113023030044,105504412445,105506575134,475123491568991181428036384,106580185889,106580710178,484794307758040261008233252,108727866149,489630601404366731524510503,282920816586794549789332264,282920816586794547641848617,282920816586794543883752234,282920816586794551936815915,282920816586794546031235884,282920816586794546568106797,282920816586801150348759854,282920816586794518918173487,2317687329479020958471240487728,2515777080644479513137025127218,2317687329479020927684914451251,2317687329479345239639475884852,2456355958758781259940256551733,2495970040015913428738102268726,2317687329479020945277100757816,30255578934535570723641,34682797512225863111482,4863953572553265981,25680894517037350785856,25680894486251025208131,32470161148247404024645,1198451700629332496592531133257,4169536812676645655879899419466,24795342688717003559759,98525483856,278084522940468083568153425,2060145022143449308805405610834,25962752096817538851023880478266195,2416739461273719756116578145108,4576066273292424022,2317670402008789161868189242199,20447046011897116604632826269274969,308312981777792936201655130,30831778316589461103425851427263325,2387034944959824488506250761055,286545674791597047582167905,28337549850234917917540,2416735833167915194939288752997,478748793378407555699512166,1881891329073773311748234580840,2476164203885642158507327034217,155536227646776834082517557187716584298,2436525944407211570107343934315,264782796933714012697236333,2060145019929785945975989375854,164842121859851768576711426947410301808,696981374102783355927101626065837685740401,10081102089497421340724027717861088962437976947,218840368692951995351569269,277154422952952319775224271699651990393,1743228743095269751715900167034,3050424506805154587783772377979,3763492480381300674281539539838,2387020430027524740010880668543,279289906678997778231399297,28337567983399742739331,17769470778161000238398614088029061,3921925832277013384419533460359,2079965362136568718453262357384,36306615475246240863114,275660472618516384740184972,2337458098201018016701543388045,3109858921414632362678089487246,37191734672094974874512,9612937585880030404177053209725538007038655396531092525976,380168002392596665094567311982422365111180523290694559,160191203444945893321610542861142725539,18662045389796671148174191923303332,295011108088942715088802725,2228552016921805903403476980647,5397357526731373475494443725714463767805498280,19554590255808861361433132164977578,295012731672674566862410669,2416724951802412882353000190895,85080409585200949090504828480282989496,160191203375586191533116934112832295868,1350403942564537833399225782042702287705023,302259054529806964110562240,1361255759516408360197053730528824851633090,144902403650779691568502618205111718851,15172906370813698856760166757700550,298634195532335740548813768,27451889966313866499018,277154422952952319775224271699652514765,297428959638095568348845008,25962752021863400093072131648689105,2179001774795568621825156584402,24989077512599129068293971209982935,302259054529800367040795608,286547741313379242513241050,2476109802076023400422259463131,628608254103506612568437919512816461300472569293975172124856488928,3109856503562993133419739550695,308303683537808117436683240,10225193418219527299371861103900852836386578946086748230652,2228552017806835285577062618109,28042438110221288936447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11396202820537785358188287147049191801586540532839019544255082149103768946399329267650546136175865444238878511733295353832434589640001536506814438801599330507840432822502952134902858353211592164671116239077372035566413226194040561840968788690777929055966323817375525890328419448769476341278227672558971582292130436565875209716944476556079397653628910725248604462048077142241424319566702052835075197956880359904894374790104857891232668835099992765202234488756088554482366894168584488016172758884625700873947904556733466833302014831648972976634432155419650534680630246752917976591596944811628484793095055248911689029392436961659083143373999721079728761699495566467804268440480895202220187599334078752727340408446391801265196507407877350985130417388558042916516900607107127173145736279544137111105876640215121883687793967178198325164320735290137676609262719739206688786642537818240401090540248624952089704134881382712462269684556880292395132126601826411702525326597453985859037879690543556949839917595816147237755867237140167440514475496911807335188452695484373562265743123992989476717391379116851553217241231598523613532019665520678229971698398141200270054666396375580427487514166443747740368049830749632406751143582095224174974445584713837049228881106271634773788426409590867672482957082079765380342834906115859763661310710775196587543285196771439466507522645784501440179693643512322255852760552211900588498018297792519598584959375313820602622054842989012829867877035280866195913211150532976756027356069551610813634557859283013041700331190136474046600477364643581925396596373302235887766450666157751568065630815425114367208130765945659874572509797172352827278291853967399441378094569627461474766729065542742909248241123663254317865282543342263063606872235138204424742337145764237130717230699386613207597816366572986945846661919007121222725916880770107890056309179692049201215869686582484746857227697144977790849173424611721931216692963225047284364820607512449267409488580844165641225477271504268606595374662923008814486464994366639888317212210146766566333353923649610249051702942023304841543184305553127847767519192396099578391161819479706344122886700774455638373230405166212608001258153885481601879315736813952498426681742343772939912775280564516879321974341055691100684244678974457236247843717393052037303426969913139336468681363059661325009969524050467734204544255576655110054264892356244571033340774928419170511615855711966444473776498757473102951030707379133304921588297820341696451256166520492696566577065328470283695738205943502506682875737780661143757785182081366918596668534573168967421812757554983940501260628937784465306343987122904799432147205384555732465811496786155332658195947590404462944609486905075879289299110411205329251313616467575739511039511807777104387536827696787421652757845557320117221444712353449068929963578138031368639734797770604181640487092090951062464420895695567213075377665831908277198834613278336954162107749046491171957488493736835942173123521622004719640298741469405630689611880261695137799682714690101826726192507925084353903929191306567971682822873500717572342742222471469451161253885863096236403344005300229292423158317176322780228519789987005736052841530170670059651629275427617217472979442927109920726401405376613797809829173964010488813058754751623569406520915040506607572639154961686531541697019364979926377392452575983373938550948636048664064775356724349022041156345670134450530373212939246469409902057058848916882493993632942587487623205478907300110984841398845516)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [27156489905753658496002,31879811277092125316104,33208084954392925541388,259947093583189105867265044,2436561009897618968197820126230,276876482852898333780481047,461828554846816746537980953,2357324384901914691888170341402,3109856503120091105275994412060,291386101481408735602807847,207960034568794951560467497,3050356800613450082206221505578,3050424501049698372593137062956,3050424501049698372587767829551,3423140386208715830,37193104124854432076857,17525824341162468728607610947966017,261155133526676654541411395,222466703393909317098968133,27599482034482358162502,257528946742000473762337864,303470489178662211870266443,135596509794256877749766121605765010508,3723877189608053051911195858000,85080896432393560500852723380489983058,3109856504005751019983640269907,3050435381382074904257051628628,36749337333015270102101,369472147035224,291376655703572692219434076,1663987281658921707677504771166,2416735833167915194939288622177,203121970107112593835693155,2436557382677474330519436203108,297423794045288006176937061,2476164203737996141722784830567,2228552017807249618943145874536,85080490189924980418096507144166085737,295010370201167567222084716,74445774203715786664649797383481398387,284125314881608709078586484,2337449635720280714297320445047,291385954159734693022897272,3723878398533872664338930373754,20609315192253432851092488552977532,3179184781248305345582339822722,149555675508627120747522684244203803783,90989450219101622767189114682154341345686369604747,275662981718212695444558988,2317695794468569520117130728592,295005647150023189973275796,37634727000954654069913,85080734083975374691255843334925358235,299849023337181873363260572,924931777783629687219590047155542843048823326352020655,25475914764209097524518883861435570,247857539806734889492550836,2386996253282290156061313078455,37192960029470452225211,3050406367162404153155515978940,2297888753102746234897924625597,290177469963011560450561214,37488324131611509560518,307104349556640688754136265,1663987280330666062377869645003,27156868263103848158412,19960278086147424687330798748308685,459410703171512495842432206,459410555597559907776632015,459410703171527889005483218,302264662988605082016060627,243019918301084286475343065,411053227052551430178739420,2169124850849731419436969727197,1881896165367509749794790806750,1267792054142494204109090362593,33832327020622881016240913838642402,10385792185693475230774514389128419,1197918894166263069152842245457553657173221,85080896432395979681468193672747455718,277154422972770233947747054236986676455,2476109802076023411418449384681,2228535088418015971499210839275,2387032521352242677289356563692,2416735833167915199338140570861,2505892904176598281485359748335,15172975706337559452264304295023857,308312981777799533271422217,1274166735317814692673022323490898125788432,696982703574088819461061451322748981089555,272040189134397693611644180,16552139941676952772131134916269333,253902993706008952314042989545632240919,149552997982952086728743307423253271833,430393531643407235837728028,379621450422038109479048479,4169562199379942833079845459232,296213834703536110908839206,155537363630074483623923312809081050408,1822466577016127052733388952875,253901135869125508853241134,475121129304775871720658223,36601583168240442185010,285340734711847580704871731,28337441867215134430520,2436525943521749829174854391097,276871169560024181851690298,17201464286141474253042658635289915,302259054493771569484633404,25962752096817538851017276697384253,1197934844983480790348695737090046016689475,155536227815159650196889953791322101061,36601799402618561008968,299841940706286436114240842,91354602577423562093195103583209363889705773700431,232139438260495027335861586,2047303563141056075351601885639641086563670,253902021745186611139286359,1230603282409353191006351039777964958160216,2416750342639168027689717208410,291385954105731089848112476,2971186667866800910915966473567,1274166735155585137285527123814519420491104,225993748123297664182642430146966754663,304684285785520993186747752,305885241656822690489341289,74445774203719413442108641271005517162,301050276284162521898816875,3842681952546502449131768649069,2079960525695456534581293454703,443690829314598545023636848,2228539928253725423486414689651,91354602577429544268510364347250232792319018669428,2387020430027470696815352223093,291384329783294536016401783,17039707665120274088873382851348301961787217274,302259202175839142352950651,149553322580739953627034129837921146236,17850382531872038398223483368838527,291385953727318742602651011,299838398426794626219513221,1274162084155862289734718131013654040810891,301049538324314381729174925,3723878398533872686337485444495,2198811232685460106325825197457,19148912316906225125729595191334292,295010370147117773816501654,28883300214535330769677722660803991,18986593655225557055714709187335577,2436495720228649482054496195994,284124281611710407660213660,1350402613336522241442871705946624800069025,914746799889189085788320324952079732970914,4040839403409636916887861597603,4011128842466787790290282616228,3852672517438259115103194715557,3892286598695391283899966690726,4050742913983030149891693352359,3931900670211633643501377426856,32129000735384866431295449568908713,10225313145530185088350671089631660221757669095337778943402,502896506573474346670940203944431533044548187401164204,18243686595566799392792119281109381603924317613,914749458669699214114196137807873013061038,33183686025096262285889276093863343,18243686595566799798841288312948624033281414577,914749459643373729428114477731924622382514,75530207811355952999785152493060537860115417718559742342927798,7493731023891333137299940461641261956857009591,7493741914255329007830958923515170754182452666,56377825827973983311291,86236982668292640392076921983504943678522333074879,218841106670827722264286657,168167463518815840860728007307545548230,2109703727635435256167126373833,310731275904574016638424523,3179183572322215534766731335117,2139382853850607218198875575758,2228553225847157128277437027791,2416724952245188803124070225360,4040782583748739252703300097490,139587679539010991618061380283449617961378372228570,1682441102953482770619957652218176937104860,1225138159476343494481865300512080325514717,5575817906910601542046142820508365289637418462,8386082106245224822100275649173363821840176613,1862080660191720613992047613414,1733325223961614385396864783848,222469064811362123680355817,297428959638095574791591402,37635645818847963878891,1881890116753464543982989546989,20284291498607521620078488072295919,3297028567968912880,2228560480287986919146734949874,2228560484125450226187356771828,89162127103056275792948871686193329300291007550972,696981374021653717518250292483452143015422,1274162084155862271599650281453016891790847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 603061003004162153462582047699669743178489072217856470044921934116262018673768570100689888437520650137122731484465030067945847947241197324063856780503028368181636088509174453107189688461794975096416063049733773124501026945142226401847860802845843982380991272093017225181607006891620785047931616288862554662708196647085853564992218352298766594394409430981280602337694136551992571576409636536016737070309389192005122207803086976935775536447694348537311888387002176184683303818683413588657118870041813110805380694870291676021994352156356716051036406512640896856473650308624480733154158388037116550112657250004353359655278476201558185660344085847921718816907273029486935648968333306451030239860739295126727867700686509716028120750837924015071446200707813675382411709089893384214478870762193872052290049297962292042905243861089023490825282697159562782695336767020016770782690258282606585560376410761645343940989242361778151037797628916525953741796472602809543974128333980764739112280207530996220418529810116154628430438884720320409720911842128427961393739740695563324512039856096505811538710679752011520447402856499421907355388502063310120490299489965130846944626807004112593825358042551857538819057119924038116682862918486812263212454660247247452565841456261621468943544466424243623834044854497899985478856355616282668794039996521110940312009102268452117595852571704066302269579514856467214990276097605976362623690435622364047119894719869540269877794079032216460541400512684178703814618162386731632298758755453738571565251253047247221939930206647553506900291449131752808245966064048835325746644313786624100829511880453264097501251617522392277726193983521113747551463697604526656732204316094721669348944256987422980081063913654385478855066620047291068047877255527420968167200977766386342025873332146645005563682809083221078927286198992032592278100558874204292038486417815688140830886478136005869553730473158756141589391585708393106663957004028394954212270112274920457128474682147174012056776480024598894849791218048325393278678618326651357594674239488194531928763621557049776020003640338260873437792301893639448304068075396085182799586952781433462078231155576212155250464468922515574967893171184387460841964540760260630404888907188281481773687828180466762676402468048044122278936738874595268731046264651813968944931231706212014174227168175135898386870232938080592815676040832573553329956620391256021433638634652739048714329061132795328478348945699528089056479899624769347010174371107276902432443858860438025795222963440206867279505867129035308976323419222845347006239618364402929859380127901706998446959194638970242207223792384098704563263118547976786782441773392274475659991354127850388046672444428578208834087398546210973702705896815649008540059104746211702450298560394494354830938305492624072604655019884984628832226219479380781594916602499359155693075158652339025183327630786012967614938941120428446756535440035084023991810618266181255368796259910738933413037355920119496249865732046821783529749318552064871807205039957012987276222984554968644224387381513438552759987669244638557059212815621649843863938278863167960124037116468609444656223158327424182719067938337302969719035175528800146036121594104582621450156025294216814447097584611872412486284329327337968813881609568401601371150132809979415280345262116183549764138136983339387626461877468769493689781239990364854859386159438098212748987138296837217350435741278659008639888994411175376717487446492394992733238903265668908053084842738705025055650589819872613209913225425074578260336293072160092708662166083508958995761180971239979502056519256346277428538382601662103041143381407260572997855650586978525921235433452754044579674794986466691514761097444167142562847728488670221025388039838805253398937737094024558313210270)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1034570063735885040519894489866705799747075,1274166735155585137285379549861929744078341,1034583358044182896129036898903944974308870,221260138991747494505649673,36749301304219057395210,69428821705722841103953421721856345960000026580496,297422908529473087269967391,2228535091960331296396007839273,4107678717906163293,307094609675629017053271647,18256020822844232620487564674209384,31436548886215157978732,308303683627880109984093805,3783299521305122723869572929148,139218781199998666204364634943507388860629687998083,22716853391916786698027702912456399,696982703574217560394166525173456816281303,502895776268746819076542077066179230188908804988671711,297423793973223808626890467,1350403942564537838235371818387781276341993,33748837860482896358188916876279030563435303153070324069635844,502896873064084296795560364007159652676395892986550055,2228552017807249618943146268613,11463868087815961987319423555101528946271066054,1862055270683437321935680575431,152369039439114706044654116160754972966050112673736,93911516726326886026619106392632621529822949283785,232140323704228159727867850,37339507038180726314955,33208012896797813872588,299841940490078469628368845,264782354121709476276443086,272037974534283957713115087,305891440447448977056438224,259946208121448173377918929,20528254824074199179693123840514002,146230252492236415730088210694038362067,10385802025136883935279261779662804,10385851615280202633383372511418325,10385831787685474004658636735682518,30994017786378045936772819428775895,85080896432375420562882314982115383256,112908495231180330741956881441878861021045688834011,1125538955943208975303224281994992502348034689881806812,1257893376467573485131124578301,164844069010805937675897599639363524606,2684057110611970326403060209663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 86786021001438883565708675880452792064182558727864075401474239961053799536827146734366199861957546381145363733459543827623941191785263298976092331061790691712370920700959178088856321787056066784219950173157594055623350803190306988165808974993017568538133874361563203548699909636848673664754267399313811522110016580929083948789728918459021381773502054260555543194902505892397636863088460460057109413405963776447477509266806902778404576952278167198125008485019977040748822050471507353651052816193507621250879586871705359333483520858690695755034357839034359336747566440162482649518842392752580277272817221629852840935630160276272048125738653326452501613313380607673890415943986491149753151400474312893614429686584049627870411192385815540265621397174067905321695345823781571157262735419525601793517177780684323428343412238315588448238633902280812787923158587465323698092476128273722655004090771244645844476592089361890297252177526217712192409590184336223427614675148685552501482803743746897220835630381679313086801717836379779689067355623450097024321120040367371663890166709896532108465204012580691668674684720149972560231656308211760199146258747443468479394228593968415510653551276862713752316653680140310978155629229905040293382933934299380889463279274412033131361688372284649053249244238975798911934073941791512872939402801424711345213110235500736938867866723250334231877682178819592007179669655117296639480208282950817310746983861607682801943412343896691331270730655292460154789040334073123301880753474860619223222004659628431928779640681644128647434745729430579936933783818720457449946248001924589656559664548837083429803472412185087146190791969229628760989996836593805054923428285290795057610980104293207027748335698634476753730198937148654566558488723946536894365639722765680129913401419097194984899067541335988661056316470702487700634281527576569377490901738254983599125400418034965036703339572720904293948814347922653470654618684144550532596310138536880610761527616191148026465071473842426726966163351033803754961993041264255582173575460602518255911396095503690514828754076899055861362990385092085947224044590939074329145797331878129930159510598372168868291976844741263630774154088271600303325024705003926497707161692983843506138490325438491159092791403561804285389443492101991627471877321039724206418693000316110569523093928113844637765635061963716513782170870470409206112605429205384703107476096871399264881314675782947674508259812975778181112402879722116653283600492868096061025872424105273100196837537495906493169613876687980154039130793147724775047693606607688243715633582702527466864523891051705330751038754702591201193478096589760530452414393140521458296427103429189084026767266104540947924770552154213163118657395855876802542412439565983310843452392299608657298857882684224169105134289339879977029740887739079123243361613662608410280591453669351079468627379649829203347332851423062225458778620813232967499145726858237070050995375513502724286127838615243064848115147891600916535970051814841064319103174206220081376429553730906866377135044383646141085578185120)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [307095495623888467509516511,2466273990020326973540907391205,4468072241212070130,301058835699517911549024503,286550102550648480237820152,264781763735840319162915082,1267801731894731082500184086834,18986355933256738845934364793248126,1399390646507127893788056828368206316181901,111658397168225478708018908248844409230,86239034614556544972368269259655990789195521333656,286547594045645037872880025,6302331124077287692382312312936323115881215717364653627859,251482546468226288100481495,310730685608763657932773848,1350392644126504334552483339501163435530716,28337297648655785630174,57422931008650407574702542622062380518264472623768569127381185534715306451282981107596870532517328779569485584881,12750452029453109264849431455388230428129821088748296247698252815735753355774367094987252793874943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 962765065919355692738190684963946044243779363473055968140356536981011493957395001177146376354050626736999375590295637109022672277959998739676929953874802773516049309797446480027741819877089275984639619485876342468689080266573116491834892828081079496871532147336961444439089855157261463176298269781576238092752173910500786168831209646841375114440941572541444038334523995670077056692477330052956432967127121259094311491057379707488664707163634417456520007169894443028322670409608296007551020083570858707777900968685655368814266697553051476145368293181613392420699954893747189685151392831718632396106281658554990707477655340562780248272920622780136513059668607099592644464261768018770991567199799740658869065615709173442490749283817003354816303657104538795463205761434578576783564037101252944887918336403075647501830843096848240038198066160447809374453272230272959111401116899510030730094835502884884822703892873614912152334106311851682290531150579131695263917901399428433142420923741798994989209877634813402308361609350241566609402552297180722144118956674644313154707604715335171713708200878225486404942473000293650891817553951201722883129660411382116108523624623224984954167264154025472029958577068094575346157647227901608302009099536226304482080721882716025591401469517047389755167752735810624206272343265103525486082018856457626983495809595004044460795856499427535249066587407053116161327375571846124199033058735983709405673701213420038167287623810266856312517179856020048302112718114778992693512524603772517103457065497394950502575741730512821184579613352989949051320856410519482601004969987451911254307660584033502585625983623754790627669023725514325724632143654754493000386005793499375136667220607536807802759961897151176076419863727914149757439863663100290838396145998756741535920559708446973639080923011680610009912496253642609564507026701672715465780127729562287206546860410469665812012173427713317411918840304858427347040562523190103538464665458421093108479732519766105575087280953547774972555661006935302245172346623711133790395970020235193442837543669867030873583949065260470028037499187631815861945313364476096166390713388167685873232274482179290746025587596597447552841856485222534877949478966083253807945193469605741248643467790501557627439333501077341045041658696135167116095082143210056752995743632389263745523714633974370416156495737080033360684398944145648890191698446431114637323167297262459243252074963845672009610424623245276706857973105398560535314469249589340364731182908076200429800000693785747402373541711645136454587715609168331078295206702622468055487349141359922273565099390013281456108703140737783180022421583363063362044815964659043370113483659471212699789311062500232705358225030595038933752992456461258491454023183922110946829597443084740720080627503082924986429927417224372364263582614743783027487142057772868347510161349841987881483031391117920839331436401797856732371671744247632887684508051064650)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [276870726603950640061487683,30911660040108546434440618560199277,295005499630151179220851311,151546921076557315087465407751392008846,268409131580566560356211437,166168672528053819742415013560416148206,7493540445160713799436724301084631473301101301,24339961226687048228242968230927094,301050276302181319259101945,2416730996874286876269943757568,222469359995293901565762314,1399390646507127887742099528593985525521165,28041933645486076697359,2525627403647438611418224433936,232513653047103410783572652519530980923147767815738489144892949001497212099348,2228553225847589487036609436437,25475964284228668315058909844970262,304677643984753751054261016,2297888753102746234886381804313,618743462390627966974150782576576597837231607112241242645133990683,232516856212355948315763906059569995674647274407606648576869450015515916639018,93912676397744316843432552696509461874024935332701,1350403942564537838235371818387785034734430,276877220794718876200475487,310731571052479195991251808,2476164204180808097878546815841,20446986576275353113463674966907747,2387034944959824495108957674340,33832327020621847998572786104048487,19960278077684647973476277436029800,18256278320419099347183525222587242,3723878399419406447471489751915,2505885652245102110209297259372,2228539928253491229706305444718,227305653713693358209014640,253901431413351854534925170,83086648750900355681845256570205641588,742392420663269828983902723344829608189412058087037813,46408252830416905764208795625849718115499338046343,769323143817802384360951316647645779106329142544833419,37339579100173347756941,4119731184140978553876134229282448890531299539390975646622,137757279540889691803220888449577798779914090847142,1312278360413147986811328336872159623519146,3464723423825255197041819282161675636307192644637456024379179496905654,2060145019929785963570591341495,33832327020622881016240913838119864,379621450331966111025306556,696982703574049205384822085774369082186691,257528799168047884085926852,30830530401702795198710924717497286,46773449806549502104435078530350984275945426688967,61388778450205602554492563067688520138807860730824,1361286998889377628683178810733422567496649,212686865177167964631703080961911331786,252563705030938630862013134181615639499,1399390646507127887742099528593982035860428,228514579263063391565257677,160187227716283866765544491098374937557,3109852876785516261938224765911,304684285785520988619185112,228514579497274761444334553,218840368746951182229183450,19148456733208446805330909457554395,275659882268902548737268700,34535439787401395215325,30107680711777067637726,218840368747017152926850015,284125167019403718385998816,291386101247210526577269729,291386101787642481861729250,228513693819347853506780131,247854588273604686532320228,203122709346136952289893349,226094366440605892532771814,111663427720848277073769570917001862119,4040839402819269048934044277736,3882383077790740373746956377065,3931900679362155584742921346026,3852672516847891247149377395691,4011128841876419922336465296364,494475453367069110094142445,479968343531693559997668334,61388733712582317708855005364310489873602073664495,2227012523872900316502944248182297559079920,111663752279016017347924333228500065265,4050742922985383579820468280306,203109130884984923456019443,275659880251032605258062836,146230252442715186200460403279880526837,19067327115347054868698093550050294,914762087877360002111809138383943109975031,91354602577423562093195103582766605978920136481784,28337441763843861027833,149554782963742972308994135752835341306,19554471353113633391394306200443899,1361289658724949386543664060542956726393854,20528254824074199089377036222077951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 343566596453967964406931635329933226016359159871797897845235369506870838742656404655693542085150057121538027427332439632958592580329231047817342720566099002065016279230717700446793214428894132931267405780951965297557381670270680718430369270529702869792923498551680466631341634623319820468864859893078683570847980401282362025242782386689967551786748622933247561280400055128756101078811129840833336622508279870931320709162074637777953215350631649002824045573638387600250012632313472143624304671850872327909367596627408982599477664151002987332458193526748073611247308619463056253392954262811901869928578644593007239357755495821639234382966200713017971541205625374054141668169498038931081548785224419628811057533383325100827547084389038807816249991573879165237407913556127399839262183937941111138845737898634963282467199342681039269667872817744886276688539969702185260950434527659699289225118694014460185868363344170429383276413975103140554258687177802406356677619296624749518975745203360962398272245620250399732746171993800054688884455116924401382701166398781033867565658041598954721899711213321079315713559589177323681802702775519690550482225597393041711035022613472218172816990652774571223072442545763104614966130611878579817965734828614189084166926680291694681372510535711951773305376122640720125276309842319973736110692492255302566949163111049757592192780772901680901260614249654554517796332829677243820168846309467841816791846879516323170816522606371009010365040343535839048720055844638637259030765532709173481446464134103782436636812474790184394012604438690215432653727899864236788556173725713456544085176916877410971735017589359390613987029941590091032216163222931450396137114606197709194328699305804151564077239271247047168588214693152673452308858587918354878435500166364257956319057564892049068992942207137097203681908311286163995014339916704185200533935424514192053446167428534177770383912739508569203345534068012829319495545009437113155972570503865008008243923501073486544269916090489934458165444292864049767859846518195597895787307737650671512418332939519598709034280337079272484077087993354454460386779597053253077700114047885699416706819043502693503931105291937663144444663356168083784404802677853526182320890164032475153657286478770951383642247453168999366331727561707183189604593198655199237572331287160117945515909854120845025980151843500146813566498896980032687642574731710482413345381773469698577391147510985052913939825032815467947196918764118294126946372623383179337792338714651322206590083124085729678979811385196903155599811788588002349562050670888185008499410954840682540222132365983832512845335714443972920202855524885019648150353921623153986700125418206136736728431834201128211208951551192926854688007141575373004206420428769857775044157112729820109071092042048166813916186358307817810881609892718740771482538942589910294128520208714957614601032489981556422201547794562043969954013760728032765223249616923275639012170749041416627881152469116652128585267238222266796146575004677799154774854539907005586310339663518481294953253502995875670328703963066055708300519102926155780732931009869168104411110507183211934772416738291635362978730894709638501510226578928373831257746419458490545346873749375419649261395132824)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [14929646208588257314742667519990784,14848516570173650633046878514846721,151546921036939606610116493107076176898,86239034614556544972368269259655918724972201384963,18986355933256000886086199391034373,304684285785520993182587911,160187227716283866765454394886238510088,3109777922941762106782305295371,13630888574881387629948059094621198,13630789516704225927292148277976079,493266528664461552213302288,473923715550627485418003473,470296938091783597893884947,489639751205617664689183764,470296938163849989098576921,475132641442308505797401626,2270475617633979093232008626146389154602013,9612937585881814501907884798376034389366322904086359186463,1125487801601826444265025146202155021728800568138538018,1682467687594597499697757530473957790882852,111665293930341797132789188261496232997,111665456209411159274407334344532433959,7493731025885743187018365816268010958565415977,16771837412464752425301436811286670034275703851,111664239264854285348659116995899563052,9219996070722162231417757013091096249777441489636035927086,111662454066129125075743457971095608368,61388733837823510565617931183775929344444240272434,61388778450205602554492560649246440999398040116276,34535439787402737392693,210377886208024209373010998,28383014287976490574166583559513059194720186500944637869643453615503055927,30830530399284500837718460707806264,302259054529776177244970041,287758586387105632583097429,11463808176186716323516340471406242548812094562,914762087877241142937025050585854122269795,111663752338455275187744868016048708708,111664239264854285791380974764928801916,3109834742898240070094595464320,10385792149422749001145461331369093,111664239245047244425017193807754828935,160191203236930862505839924330187988106,6302376026889689535907238944439793988243020792891666865301,33102556415704140317095303790730390,3050356800613450082207563685016,238186281184089206045187225,295012731564574978445974682,25962752021863400093065534578924700,111663752140343758044618678271417130142,2139382857244862179753859849375,91354602522973064039843905517924478998229560859810,297431321127621364546641060,85080734083975371739830841334800850085,2278068411928746888359966940329,33945864616756353703082,304677643984518454491651243,2387027691404276312182170590380,276876482852898336198139053,284125610047548080298368174,276871169560024179972152496,20122418465112980639959982414240945,422939871072418847295143955342001420447650514211131486988219456690,7493741923562439789122951066445182179172359347,6302364056460528977148881563701113219738933627041040571572,502896507599455649055453876620739255039610147170098358,13381971624003563297959823989270695592199363771,1339493639824112930109103887056658922478782,10304662511008142319449672326225087,139215524697692065399155568721473355945211847482588,61388778450205602311549302610643403261761012341982,3783299521305122719464814517472,30505942512520507678364206554193122,2109652950389792153916683853027,218840368692960791444593893,33945864616756353703146,36454819997761696734448,203120789515474282090863864,64283824065553766280323528615809890745336631784463520347725051,276870726603950640061488381,1377627199209766174018984690427463388634381,36454369571818324630799,164177913460643454689437355695272107281,92450996376235877147147045519553081901062577986840,769323143817780596318960225032452790683217725739506991,111663833527518439195489443837044006275,934078011260223729058410439761773319343934843838439696783586423392501504940048184990866136335837175553517,51628941767727679318213239803098970427959821667148479012806126,422944290961225148974802860466984737445454490088849682005157486066,14005559519539540218243088836666597364840439284,341072271142684550121282346567990993595881007557905302654825322548772709080575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 671033138203409138389943908436062817253693316406802684875099951827024701779691503082154400004446159165013869286802835601151775709797451448539302607779294697587655163610817679338028574574056313038531663492547445969123955976216340868651422167346546692219404007769682531275560343606932914916076657272418612486416973476213831976866769031021233433939357415147187782492910047941256265907016187565076710629017569205944132143535013807159092392581358406125311696330364316276727876885577003212405592692120621245167186270304367959394120537101324198173436028570792205627756965740661293243075117051919423706903957087054033644312625660875999333720809701570306197888484195077260759303670786110861857407651672827625236369871351355109914183721744897918583389638523606638176860582283347271699244106657055992827200886641325280083539884075280612356672335059929491325797861847553607396991553256106063959839197450498797253067852525058909359817414978570609507726111590361940943650483829066201134132837442762039713763718173994020413536287953407767507225062952118051497821820096469433861632360949529170275611115916769951173468116929461766281662330864079932866964944178465551735170384576867113237159760142387189886172099057211088310958944600723849139340675019574651776836330493573126924690090966003649619590613516290769675315197346560045844134710228729398614253344028650267898637056468829939556825823969382317828804169041997706875848886625346095358740932299203162376348305303758852888793402328428715977864976090596546141068803114781966253288940131424309257568458420000048200720109872747680331832524755446607893974911171865621258143272785663702184848418498006514490172580006054035647036350776548655370226950306221218170646669620452284716532181723455901448520062724364758650792802026980261550390477077716307288606975229984559943047157174793597337616635045908899428364293876529390499527426515070152483844134521692615746214679171528325343948875360225472894062719105543780791794664912844471393387894724733556381575064616119490769269949300908556680813205776392470378095200705974849201726325630342324728658237889781990165133094674480550930365629537898372700858056147728869802304844683967440393326754387752557071633274312492910112288651265219255324564235839008862430607326425996232982080547994382335945346345788257381196401847408399900348183255820977958491999689017734545815601598495610432428753620722416440876246325081378618754237897394092050698695374964486620159500462359512176481425747277168191363932793928309599939046551661521601019418164015552568544766041519358535559433237377579954067008775487999576495227425742135283654105661159616280223199136433288363958990759969596516453523812589366069915253804548992125913131262959455009382684929697457837516834686746492566003536032581464472046656276129099378331584051211972979268327273342346543638267907859810170678955835088209698093626560805776477035540113034467835423165029372600788078564892839700542428880151261166637578632469855204492594503136115421245931564619741052426506045006451412265177082749345946871089957041936656779627322557861081819882291123310796592025732886427909174094593048693892615076919405664633615077710247020681202849234294542867997860428223639142278182243885977143231900412416757989438)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2990990087325772395229620805209,110348994016129655678080628776676897047343280889437,442483380261466877296320098,3464723423825255197041819282167120154177947467091727606664022467583791,11463927977512540072482947151732662718833106820,1399405270692448739316766009732991053733765,34536232493505190305670,218840368746979769531506575,310731275958742556494405521,10884075910652395870692887861917500216744091543,2317690958323325808568800911256,422939871072418847295143955342666196744444765164064771400860442521,25962128094038380723412692691296154,111662453996804482875762162576744947613,1312278360169719449022294646732482439028640,31436620992189586907041,7871399994760269260824600548079128756849839707895677034415,3397343309841642305502853647362965335739012724869302672213799813259188,6302295194155392531196510453552265076504047394537881214905,272037975092747905303879613,2387020429880040892399905578943,10036337252265800079804288876321112313277194180,1938474340558704874062212580944608443408328,1938474340558784110688535874320283033804747,162185370066125327062785783724791570383,307104350277328781467852752,138255939232536870584416698647663910866,149554782963742971866218232589254402003,37192095212952838643669,10750244246118282125810377986682897910501482469,291386101679666075253612519,282921849910707452722290665,297423793991242603572076522,142243623358560248810873879190975029227,19148892559436278196847410905620462,10036337252264988634854039911206729518101438449,3050424504739119251528302043123,27009258270715322572789,284125167235591924536385527,276877220668591686543384569,203123447504174285474504698,7871399994760269260824600548079115458222993978625413324795,84046380483779182785346731921097516390731067170813,162184477570773288781391454091856846847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1179406287011791450136418577833128652870582269454382928389200292128752996244308901460620234723531709910754900013296672853814777017094470290642742599930828359299250315515422461757581511120244262931903973237210632577470547869204816273861224096943575046156871951734809874892615297095884536988862037902877840234716625161060524712397940132100118351352534632069008040471477978755199981296976830407485707512647095561998950351523246545302242729395518857611716617196677759991657259750865655955871202877997542990685202166679361605019821293474242409281321826319319229537331701092543740590353363747131478108694902633593956093267835611724014508266453336764967466201457532658822447580501290745764143486694876961135858772458993148002970649612487476784023264261710723681621359666043455112281373041396701749163467285653892308826621574568332812944081435239070431818266899344656129656326419630104608008373594812732637400176516645471779807212049890168298475865536706958617869040328400550964966747589934167359346294437747603067905566454240502641396720600699205691071610973844124606944925356420657717024688631528638337844615302227375827276610025783808035982507155216724072028590800185469520052121427588577255569535538417215307482389418838035144115876088012442491106179205996136860458303845982878124790271648576640563288279472735601811219732890365571454476823242053412979390563399528518140456856416037543378568956868865820078148418486657441111133210822142709645866960253247100343512753989821403267143772471604226296251641591333294632860414979157514632516503149951465365919779970566240138916799890807953914078466372132930037439483430097819294570370903751938012069323071448494945899315583012628057801049176304906156670025162642777604012585981114928159316817374910306889390742280790934649959536786798968238632382552787210155226687859948720960594161721866994052879169587602279054410493441438017331563661991017413606103553163265139362401530850802008807105903697962444680383162755968119612995811895030707952660506313640778559560851696744600715331148541565362922385294930693132564200321220109576833050777758620538339580665827681088145996910578056825411659675585458539723422020438818013657698861728156478823234978309380376350780880894575296023262510110395810586005523657201797097813697218401045251536334604507425802068178679083761554553808642416890488120791355407322846556779967488281769054887392266286466334345556395757516131184894119196967601123467249094065271856506577898851807852295750163376943577728038369726447485319276694859309198092180811866305172234661392068501405125295454959105657433135606687309641429289271328236529273156072869023834668854835221950568629655557670347881713857786269508774903414634061220934928009551150981290349115189958772798756950540900934872596966926711832603806339402483660844960128663481933194554818058323476302089108357568176616470694611960275079740218406001726561461279883758657320759450899665695178244535412842795095973719883158264023004117475391798312019668694033945870892)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [310731275904574016638427136,2476164203737996115334505766916,51628402230519878820208002361165287407903194626035124838113291,17038814790774114700637637948553578400021717007,16876945707096785960011804034146324,84416120086082913803378940003683934230,25962128094038380723412692422664215,3763492480381408793662777597978,10385851615280202795499763614621725,14848516570172617543277176276918302,18986445064940747984921650468757538,257525994920628925035192358,236630168525242201011784164345737682983,272039156062703967096021032,288967954928450468375175209,19311191453972049745193017638395946,310731571052479195991253036,310730685608763657932775470,272039155396120644710309935,214005698540230395326373936,157531205663365931605185906700083961905,18255832624522057393555164852658227,149552430006145242031668817376044130356,9342799277787762269479050733913822589010511758230201573429,2287990063621260711210505216054,1225142812747953738185528240221409256939577,19960188945993850162414261219106874,91353933457041025680597942974037526602861004464187,310731275904574016638427196,310731275904574016638427198,162184964348595311136028570479129534527,149552348876516501045207355267948486722,1328618560003072688061276355232602759897155,310731571052479195991253060,18824344281917985924757045023875141,281713514260802380607266887,1350403942564537833399225727999505953955913,769333010425730773647455997330857293843962635203387467,162184396351992309980552005928030052432,297422760919493896913395794,628659079673799080498073293021325624758970891102920375375108218987,7493741923562440254592032615207009428498325614,1339502943121999288230386997679191204733039,310727586555662517706825840,7493741903619801051709977291762749159953047665,3109858921414632362676747083890,15173054939335776958937035896529011,163511271291118902777154615176695390324,18662085013552287126992737654808694,310727142806988431681658999,422939871072418847295054589024341623301094826816131064720753172621,4119728190254696048359928081370518987953263759293242679442,6302316158300521445724471898295288770832033674332015436007,736402455979623584355827448235529371289354569455509737,11463808176186716323500622811590848644198703530,3464761277058913741607627098553849714454467858253773611616071236985343]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 46219080288335951463758360380552098288593591260990262033442370824132065679813598280078497989071493364479407882701085396661379249820642230677781499311300645147412803541758219023133277074794170444816571838957457369337572754760148309480391557056708054011823250618456292364404184577271899279478474371040435059582489958045120222162681253327386290585741827795127073909203780820032586316424471369578337268090198977524872069342522521509987557776722303252824192607172811103330349088717724247482364453123797959456793334833587104179908148124107591021703148740926184251272918792889487477404038321823185445867030983864642756940779447380311863742692287587322957600333341475203334167656220421984310334127479381644322011274142846892533707343343812175157812904034089369147674683137828165956208455228565705027088896378995316915907121825978182567089842109412317400940071176300928094149183936395658528440330089771417914842383738192664495550543336652691120112692717120205048411672090255422657858990170220833832887943855219631600689213443952191768019622076383013226449378924041544288554759494083118444868623712603567733633708606452925163747397198782889824326438427578319106892405351059623015925089438264833863428283166804956644341963366833439911621094286371918315362713489827287472424491405914170000488816889891655111219067850555728172576714447816517346151101488774660387794069441707284706998457936791720147975503999831000384423063573070899853818227305978290986595131717705555461680228541470827146260846710482583559450682792389151487119748852717645435268277698150139604638252247115225473467982856206524636563959953757319059534882732976967637666999576286923041441403601833982122910779347417145973178754890961829363700084049836233515537230449599970125297014602476730926754409193187608924756809162141821236723553089499263016254917406461369628318424956276341267795930921629033521780339943968044823289221043414108026609434643782556097143905695219479415796676942685739083263536706403237382120687640811476867862912848816939197453663957655607417491770943513855730886973418046587934962081071793282988931061594161673308259800363198425797379179096610654165966113886486774807431027858419982874253581621018609378475987940182508436269545195243078060404240445214689475022981451352740185868633976426020396677414749456900009194398130954488718559403192108849803160608276513303123861141864402563435604555227117921873970881229035863937409879602017946599746180147706682297994094679182300523279727932202605342316052995698609302494818297042720770648266401813696842755629975324277245883405845855203477809200007194125132183896911676026967147883509466420003882844129491352749723594477864739926139334638551563967171747445696107847326256903937775583681050989558271389150545533479404581123059327454797059287498667022630250956923845208258547500358258972770349886678321861710599173004971052114582070483470116771653854972659525364287579024285752617031312839732374947059153940481544240238429973386518902607166612101969723191188150446030289755179402085623844160561932311962986087230)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1274141479417987313995967982243080301715980,1399390646507127887741803569937518079255053,310727142806975237542126125,11463808176186391785139923757036720963336806974,20852813031706220593827928935244576,85080896432375420562882314983725999000,93912810202215508351719684266289775349410034885529,93912810202236113576431897107160657431694583014298,1399390646507127894996982611923252146348955,170824053528702134734106881089176806301,1399390646507127902250537529542844857197470,1904778086533331661885435000054089312118956797103449860642377643008611541838701567]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 73265249508197224056784115711726561099419281384759470781229375983474556033250167041134932790209463430997492715031879467267180442213356763335155634213106059700850856202386233521338431627770579876276357228016102032037781181950870908379609952367868093988407389337915059845730002157791315104152927722334815048479941360315980950991774912164781917105142863992029173132832538058361845362912370316587729045989951000479546193558258849285902356216255119639106560111780693847885077816291198838959164890181987810130387764562412410281607776309392633450948595746132137550125825678128837370201649208267713854030891978503070343095273214491385335280780602496510763518132184500932680128192719439970551911454678990771920961610407274659989336343246779155582702623081736618596455847659086395536597545013934916065021044017204988311192542482833920683639225903963987104062229527832375685371664200352703214604351705387365517904236761666004237481111999166167370446847504845898986266775916240523100163192283570343573844616375512347514261608923392124334240943484301761574358040377499348536534135931165041155760198806177233529546980494584280518026552868786539988265376450078213966104406483038870288598987466326270508688858295288872072503726856232483247676994898092767010445898799696583214490248469842956667960235590409633270717482142806573858714046566881895978753867078992266345708716885565262931029988571726976943616247503912977680498976051948994140050715223495140362096638424867685924860995371729358561791337653923509195929585779271731817940345087987214763324182547074749879077665529270192265059375246173168118516419149099336639758838328453533133562671904512564103280383777183574602302068784645706513109350971369137395885762066454275918918324788669535813139663734933597881458639551072230046662323528556719312239216543209564998169579353349317549471173709707831221100965802361659747484380176778886480028929986925767929923880582277733903437090624888871619582533296749354716103406409853044165498827176756829986493624219975216193473589907172292369649704276429324812876072608973008922269337717095211591162352260381991152908012214429428333431650029047095477457816479172270702689172246224848032650908192318866560418072020770788634860743583388563338950385345400406351409482716535371787044103071860766726333520485557846995424482285340582436695016260292609370950325812672479699323448674340370027435192671569484599781005775450963799317381886751454937039956549572073973731498351529390482502582188397955086377095917906231954601480275420596714012429137747579498370959027573445825396469476649208285568422394310826168783116504024669539883308533703282681571968459404786725848142470975472360389568113562371156801606813971855677996560016394799535359493540812570756803572380268275683871886514156852658420939835935253627863551370328855848542779843060186002600360258314906992379304)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [272038565460624654140482873,16227809574250409986346762213008698,1257898210547538438770956182843,93911516748122239664093752927103459114859665564989,11463808176186391656380857059384140074732234188,11463808176186391656380854844928119516005180877,11463808176186391656380854844928119516005443022,1399390646507127887741803569937519689868752,28383014287976490574160586652875068785229077891018770323755731753714591188,11463808176186391656380860896306907401218696692,82217853198304417538449235707690018972966719858175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 322207681610817334503424648522324836522359450009664895298529596871615802526908747793215509560048658796062416848826718865729080109919264061534993969685001027321731457301628034730929755549126079932129030751516166851254358339820630969711841690763677228362086367263031559260202636370718326595213372257939316423459718902252500400566213032793235084140858545723030729503506453161920000361295550638954768674269290314560478095363920160581117733134939008217871483845017786347401678966614909467334666472950795486931107962891042504470229807152683927437333562262557830488823468889637266194810307719076754432798728927995258739497315798821262431357077364250438359100426603067077900440302814410430295086312352226548534196304325028700288979814265904719814684036037117007584810421576415940672764520967243712687529110904372524551034980928062787734469216998723112913524123431352650330211116913363692257226610967698087738201716508845997631188709871720758564816034909316043468666793567592588088755051845518353419141330020063984286804043853963536418752296966282560585961410804527545851222552184366085847935412905580118411180877157685956419136544411221280300194646591611146425524670347627634204867016552301297489174987160909337381530490154929786813511091977089304641325786469021966083665609434055484862600870083161507743639335567176529255543374428926275083027506331320405271187255299101809616475956284879985547933618134334233638684954584400033126500227457577032560155299684476077302718676418523825097505500653949593925484602283322760227243220525619554396555088667624291731850133371754181548072641799858816227822414442365521901837590378802984706697173398785782336821373083572792926632448999799014608131279162163266338276011956577157347790914766526283059654782866887940649872938115466000591436606294831749863058735985996655796117847592064083163939523567810603487110813715912289242887673193365994374830677338194212821178900054720610348432175112218547974188323091776606975737434231135412183419691462442578201695237646430916008806447979737379297171704004090543162146406055197857952844573500047292766184577500884848400007283773214024124359783390663045321348860099619721286809928694538822787679106811680103203513808207995843944008725885517335398957106461619710792211257321351324966593699020678644197366277307791502605732667061044635862012313521664330573083873595141049410880224929273968708619815570115140941986773259007670710361647784265941899030002941522439623534618669921247367984563149900098264270959011491507766561995067281362160502194931327656594622344489474040994222989379166235221286300967558129982530550972688904189627141506517816944552976513032846848848450151700264241384500847380759056841708843556818278346312954214168204698370541674544906604811777281112504882280919198994902870118223656570829674238327954581014995979426128402521366365514562925468749429)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20852545596765397306409531382965921]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 162 s11 9728 (Replay.Compact.unpack 162 9728 289990422661108091437430619222059141062406158503743541715612859352424446483956099588895159436038693776379788610246353768907289745555653132108927579850232473258634421271253521373815296363817583523207247284522091569601981095319890028693722476415154246394976594917043801561673649741786728271944621852334933931034560739033446101340243371255158090316761839255690550207543367060202068335676349795818810404573497669692868706300261365007546181751575156940426042368833525129403581087793638901350479633404237838282358230868057792666472801397527198196775862011645610642445357439679752242398384558308266315959287119384016720551604207005466741575846539964329340931033210122824470458991244042651653042671075243681333638426220857995802676946267754044609894994333439374219613653899656469275616893517697647828547470796695041578434635727129882846670884111489647872681913191143090697113568590963141872103557279836694798739620644822475806024009704)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680750560616659401995195922127853235276446546526208 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9889
  rw [show get s12 9889 = 231584178528552284187732611680750560616659401995195922127853235276446546526208 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have choices : ∀ i : Nat, (231584178528552284187732611680750560616659401995195922127853235276446546526208 : Nat).testBit i → i=40 ∨ i=112 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680750560616659401995195922127853235276446546526208 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680750560616659401995195922127853235276446546526208 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680750560616659401995195922127853235276446546526208 : Nat).testBit i.val → i.val=40 ∨ i.val=112 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
