import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 40133852274697) (leaf 84122371432581)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370723237347941498886))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316510998665)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114910844559501) (leaf 114910844559497)) (.fork (leaf 114910844690577) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525670547))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 7822230218758660702340)))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 118208171548823)))) (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 119307280507017) (leaf 6789122479188201341064)))))) (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437539397651)))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714))))) (.fork (.fork (.fork (leaf 85232590957989897410068490) (leaf 87421711769747)) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))) (.fork (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (leaf 120409073901723) (.fork (leaf 1286173) (leaf 85835946946058649289785356)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121506840682645) (leaf 121506840682637)) (.fork (leaf 121506572181645) (.fork (leaf 121508719730837) (leaf 6936696433977169445004)))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 52229017165847)))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 86441664369572064459407374) (leaf 122608365609119)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592727)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577)))))) (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 8265006124671624741008) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 54428443107331) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 124805778268291)))) (.fork (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 125905692565667) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526037914533249156) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 127005338427555)))) (.fork (.fork (leaf 8486322021408760414342) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) (.fork (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523))))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 26941055131685)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926672416811) (leaf 59926403964965)) (.fork (leaf 59926672416805) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304007577771) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 103915728511141) (.fork (leaf 130304812884109) (leaf 6936768500368374268044)))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (.fork (leaf 61026184060967) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 131404458762415) (.fork (leaf 131403384971407) (leaf 131404458746023)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622097) (leaf 62126769446959)))) (.fork (.fork (leaf 62125695688721) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 91882494582086001678942224) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030849681) (leaf 132503030833297)))) (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739)))))) (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923)))) (.fork (.fork (leaf 63225878437907) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 33538930286629) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 7084382990303170461848)) (.fork (leaf 9150449853405433594024) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064504365) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373)))) (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (.fork (leaf 139100905906333) (leaf 9298023808194401697964))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 69823216705591) (.fork (leaf 69823216705583) (leaf 34638307647519)))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 105015911243935) (leaf 140200551866543))))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 9371810785588483047582) (leaf 96716463925156082222497824)))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 70)))) (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 5839118407) (.fork (leaf 6912925767) (leaf 6912794631)))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063)))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (leaf 119311039013063) (.fork (leaf 114912455614601) (leaf 74)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 7181279307) (.fork (leaf 7181295691) (leaf 7181393995)))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427)))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525)))))) (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 1712209) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62127843418129)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530389) (leaf 134704738771093))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 118211661586583)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 51133398278219) (leaf 51133398212635)) (.fork (leaf 52232909905995) (.fork (leaf 67626341195851) (leaf 52232909840411)))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725718605853)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517)))))) (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 123710025195679) (leaf 123710025162911)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 9371954918370892693662)))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018337))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 141302345490593)))))) (.fork (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 141302345375905) (.fork (leaf 8302034753247350751392) (leaf 1859683)))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115))))) (.fork (.fork (.fork (leaf 133606435217571) (leaf 1876069)) (.fork (leaf 59930430971941) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 56631493189671) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 138004616011979)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 132507057873125) (leaf 132507057873069)))))) (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913489) (leaf 62129856913457)))) (.fork (.fork (leaf 70926084202545) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 141303419117745)))) (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679251)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956283625) (.fork (leaf 141303956185273) (leaf 141303956054201)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 141304358887615) (leaf 141304358756543)))) (.fork (.fork (leaf 140204310388959) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)))))) (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3293453)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (leaf 3178773) (leaf 3277077)) (.fork (leaf 3211543) (.fork (leaf 3227927) (leaf 3277079))))) (.fork (.fork (.fork (leaf 3326231) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315)))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3391773) (.fork (leaf 3359007) (leaf 3490079)))))) (.fork (.fork (.fork (.fork (leaf 3178789) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3260711) (leaf 3326247)))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3211569) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (.fork (leaf 3342661) (leaf 3162439)))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3424585) (leaf 3457353)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3342673) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3178841))) (.fork (leaf 3227993) (.fork (leaf 3178845) (leaf 3195229)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3293535)))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3178857)))) (.fork (.fork (leaf 3228009) (leaf 3309929)) (.fork (leaf 3195245) (.fork (leaf 3162479) (leaf 3211631)))))) (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703)))) (.fork (.fork (leaf 3375473) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3391859))))) (.fork (.fork (.fork (leaf 3539315) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138695) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943)))))) (.fork (.fork (.fork (.fork (leaf 10201653272) (leaf 10604306462)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063)))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847))))) (.fork (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 12885426187) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 647179) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 105562780467216)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664323600) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 102264782405656) (leaf 105563317338136)))) (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 95668115193886)))) (.fork (.fork (leaf 100066161770526) (leaf 105563719991326)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 102265856147496) (leaf 105564391079976))) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (leaf 100067101294636)) (.fork (leaf 102266124582956) (.fork (leaf 105564659515436) (leaf 11543371820))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236)))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 11677589550)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266795671606) (.fork (leaf 105565330604086) (leaf 12214460470))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 105565599039546) (.fork (leaf 116560715481146) (leaf 123157785346106)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 12885549120) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767375) (leaf 15033172047)))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16643981391) (.fork (leaf 16912449615) (leaf 17046683727)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.upC 25 0 [27, 29, 17] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [38, 42] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [38, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [43, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 63] (by decide)),⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 51] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [60, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [58, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 5 4 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 3 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 23 1 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 2 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 2 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,46182978195471,81369497767952,151742536912913,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,340888606314528,464033908625441,85771840229410,94567933251619,94568470122532,217713772433445,367281180872742,376077273894951,393669459939368,499222576205865,376077810765866,499223113076779,393671070552108,499224186818605,23356280878,23356477487,27651706928,27649085489,57720213555,62015180852,53959954485,62015639606,57718050871,62013018168,230917039886394,160547220000827,178140479787068,230921334984765,230917037920318,459649822396479,477242008440896,512426380529729,477244156055618,459649820430403,24430153796,28725121093,28725186630,28725579847,398961164933269543421546569,58794086474,63089053771,55033827404,63089512525,63086891086,34536232497912903700560,204530908565585,239715280654418,178141553659987,204529834561620,239718501879893,204529832726614,239714204815447,459650896138328,486040249208921,521224621297754,459650894303323,521223547293788,450852653797469,521227842523230,486039173369951,521223545458784,21745864802,25503961188,29798928486,21206896744,208931102888041,195736424386666,208930563919979,543217001664620,477245765029997,472846644777070,543216462696559,208932176760944,204533593116785,204533591281778,208931639627891,270505364787316,208931637792885,490441517404278,486042931925111,490440978436216,481642737930361,552013629591674,244119770468475,230925091967100,226525971714173,244119231500414,525629111111808,543221297156225,512434432610434,525628574109827,543222907768964,543220758188166,244120844341383,239722258862216,244120305373321,525630184984714,552018464051339,521231599505548,525629646016653,516831405510798,31947657359,33021399184,31409672337,31408623762,33021464723,31946543253,31945494678,33020809367,33020285080,33019236505,22281818266,3664450022650534889795930886299,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,66309427364,67383169189,60941766822,60940718247,56645750952,302267762492004626020765865,274910391472298,266113224183979,266113223659692,266113222611117,274909317206190,274909316681903,274909315633328,257312835670193,257312834621618,257308539654323,556419732115636,547622564827317,547622564303030,556418657849527,556418657325240,538822176313529,279308438048954,266113761120443,266113760596156,266113759547581,279307900653758,279307900129471,279307899080896,261711418069185,261707123101890,560817778692291,547623101763780,547623101239493,560817241297094,560817240772807,279309511921864,274910928015561,274910927491274,274910926442699,279308974526668,279308974002381,279308972953806,270508584964303,270504289997008,560818852565201,556420268658898,556420268134611,556420267086036,560818315170005,560818314645718,560818313597143,552017925607640,552013630640345,30507002302834934255472677865918684,379611858025047785011482846,25962752060549764190518612958613728,3723878398533908715133967536354,290175846595386507745562852,290175846307156131593326822,374793864665728548109258986,295012731564574974149791980,2525699939344351588941450088686,25962752021863400147132925538177263,25962752021863252519119547878772976,3169281252668854065077653868787,25962752079892577304352679485509877,27451673835331179581688,3367337155829698736959615799545,30506011840789485172599468301488378,25962752021863695240977312612389115,311907879299243541086212349,23909610725211147211006,4026765568,6174249217,10469216514,36780085508,38390698246,40538181896,44833149194,3490025740,4026896654,7248122128,11543089426,37853958420,38390829334,41612054808,45907022106,120960507810075,129756600832284,116561923903773,116561923379486,129757137703199,120959970414880,120959969890593,129756063437090,129756062912803,411265404080420,411265403556133,391706724319651455163306278,391706724463775439332184359,31289353326164871090472,33650536567599693697321,33650680682787769553194,394124871286943072905269547,33945864629959086248236,191337842970925,200133935993134,186939257491759,472847183614256,481643276636465,468448598135090,481643813507379,472846644646196,481642737668405,508035851194678,516831944216887,503637265715512,508035312226618,516831405248827,25962752060549764190503219527389501,2525699939344351588937154498878,2525699939344351588937154597183,25962752079892577304348280902127937,25962752079897299832976133247766851,2357267556681259372349974155588,2337514919485463383937099796807,101210296649,229719520423821942130184522,2476167837747515523381427867979,110874169676,86178107725,37635807919851809476943,2079954478262363281442927645008,2079965361398734984301899256145,3109892780192054758674024436050,111947714899,86177911125,3060342529211794655077980967254,110337102167,111947911512,110876397914,696975387951878086046353748768247048573276,3050432971794649084212494340445,114094936414,29856974723800339790458176694391135,28558900489821163078034899138744672,461828554846805744978694498,473913975381508598435877219,494455678061052546466845029,2525699944067294602927847313766,2525699944067294602927847412071,115708039528,23041778044314926414897535674814826,2367220645020199975997378335083,4100197654363700845708936089964,2060145022143449308805405741421,2476152119350389026202514690414,2476152119350389026210031047023,113021456752,116243075442,301056917940763964056211828,24989077512599129068293972283920757,3793203039553154290014651683190,696978715322273208257674721511243397075321,291385511383846930658562427,36750364204313750999421,228513546299462681098326399,461828554846805749273661825,85080409585223917500413821525277938050,2387033736919700929549111398787,278084965896596592349352325,291386101679666085457367431,126291426936989628764777006963582243210,3060342529211794655077981491595,85080896343200216257398988732896514447,102823137681,84567363987,116242747797,30830500685095895032031022117589399,102286266776,113023685017,110874038682,101210362267,112486945180,1709784646780773366659653855012440492937630,102284431775,3773395991840173693419877044640,696981374102783336584288512231770890441121,232141651959884456358908323,113021522340,110337495461,696979375635865440794415236090395668844967,66464969889521584183671066191439466923,478750269027835068952154540,304681923214942141158134190,484784271504135513069195696,3723878398533872666537954611633,3070237586602510439716137669042,101211738548,696981373615926277934134157719443315626422,267200943162201960253231544,20690286317517151568057198860341690,2198811231504886504404969623995,113022505404,3080149578105511013968670101950,3783299521305122794240196153791,2466236504464184582819367489990,470287788290532664729211336,105505984969,8600633083084023788327799076557259,36750364151517326021068,470277161668759962972721613,67797605706495997883648211980384342481,3070244840157428127491185906130,302266286590364541470970324,85080896402656397139494066357909393880,302266581756288517379789273,105505788378,1350384004144521827870069290032077545411035,3723877189608053071708579172829,102823268830,461828407236833154376339936,3763492480381354750471275680227,10304702164991478401066422056653284,111948763621,94768894438,4120019211105230444883934450151,84411008364206417289128929221346529769,10304702166201142054406405964435949,3050424501049752422387882791406,111950074351,4129922732009881355041239863792,3793203041324257920268678074865,102284038642,25151356591633120091278263918105076,3783299521305122734857978089973,25151445801896717317554086385226232,3525797111177821447951515521529,83493556730,9817300338970708342938067867996669,3723878399419406515654096589310,270827278439754185189626367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 247895919610680498432383758869961953985446471142344750456431646060745556194599803416981741966077118815215225590094481426922376868684226945016320065550274456820905180968078897295810863250565636965199036137603190201044476318530070218470592493250587705006172489979829148679934534465903350888111892753242566621107196437601696863839134488811613044306665377264598679390908498497627218381306306917054629170850436214545826890557521284568827475044401694419331248373356300519485758575568005573814816580000051545231389214509772722262551473636370857915228007657633035436910123060043838849070642164612402908119524614677027621245107693682570596735251504125358982718721333477137942339442355434282246472532235955299837865472699046906265634867108559683761123763489160147352689586740592982721253485183556624577738161213994377911418206173645370652054831697105077007661012873339364764533939820840394044969515662479850333836936204707956590886353469905533673024224904026938684221949903033769183379610074537552603450626728668496916468294287142896703380227942058650303559406913020038403414734275487496868425327950573683662070588431424023217635386403748845724118936479559715822745845477086392314604149620277926984504940017444400978765480156373989381368731899894995879478157073747437171134916929811418463298873603085483198729463681752677000289871604415483996086465860584209594603555445819861310290389240071440263384095444642276626731894661567889389180633491989035174974371611464108137397137907630859418723615749109509907230027554437660904113487572754592338226565299652943625860684246163734239971930515234060201914487034932671869154963744686065742145516496304733053766146077231136160617777841657715655033878683366278501256047974989651281832507423658508492642041136583399901026736289845996434231097211118313929563038792380059729511527915202791670948302438226778093227918872743879672349495881454131342601223991455644237321212073479883949120084157026684584617185444682133187488297139810679552951605464507470537281739282538917254354909896793804598062335674339137742698323901852587125528398132235732669519666031212115298774906780295468163174249529186006719493898568850316315997329900881168166920741886589404934282280498333073140415881200718805414235202769745427706240719250574115016450028118628214004372102005540304414511962644719896489800444460505983247467227689109853507604015538043715356374719179229910014552446718819127541253239036594582941906374654636296446947936131280282324524017645418613231673281499850757263017968773643962216027556921236189549956643898486197945916983522833255242900661267004215738708607243303458418626887196502753449193433831658423404725305130947581696793059093194368799459907978279284862383668053700495559644700178077569386705290827764835479758679954086067434351868497673585871311731162553018810403517570393873145133922653267598111985146315886216026436194689383673643233844528605472124277556670468739131499279803745929593832130659660356448896179079542089820249092836484996221820951389728870515883507986783605823975592565822346160002625701006211555467228163568793617895075139133735594031631469277912632825520890727836170646069252837410862744711560435701569463457326016516967619020747496886965503185321982939156366657606876145946272180699893517827383737074125702477158807358421838985057493143063448733555133545628498826004105539913671849584876752831180592343908713154391838768121238109019863278934778732977644440252712971145713709575375222438924835581841429330664606698967897029101591614994311994506466203771146221464819734176222044391855719674896942634798346393170210091424914050934831364848630681867147437743066508762909930648575324698854050060987495710895681519894325469372427079273627887637868686709434834505960198272043769684182453196161059570537116196746932116569500825093678760426069131320479995098596150209810222467729501736679970395340012955015000583701213688077980602782877107171978176923403462941405435136928410200207181790217542405108367597651306304549956479558987913627986458792931565902685518638160075563756525637503982014738337046809830030663208730568785592130676988381026473784186616597948580360781496407366726228253492989943784201291145203084305650990359148834289567289870663988108390886282547188316198645840135714240181510360283100673226823873475097209552274879778433962091953717468877245492374237695613947787131958371966657897030939232480091176551991668151924870784379502965345139531707190786173708533762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [270827277899249654620295680,1881880445346907620353327534593,32616672055589132177924,299841497570000761255694854,3179184781248341435960600039944,696982703330274003277621201394617241899529,34536232493505190302221,297430878405763610013012494,3773381483992360453135567819280,3169281252668854067275066937873,23762234693481031799319,696981374102783336584288512231770889916953,37192671561568915329563,3763492480381408740881655829020,302266581756288516842918429,37192960000856571286048,37488324078818037895717,37193104116044647141932,2476152119350389026202514788911,24501695552863879513411458949485105,3070237586602492414317411734068,29856974723800339718400574870819381,30830530399284500837764638853993016,25151356598886822673028006196384314,2357267558304590876233798455867,57159562523592106204728568221783953983,3179170265135377921183987667520,308312391481982579375968833,86177976898,301058836456188620449813060,24989077542822864908519858592584261,70456386216624323759461067773664432713,111946928714,86177124939,372358007887384040822149709,43204940494870398008804077117526118991,115170382416,461828554846790351815905874,3783299521304960605271392490067,3050356800613450082208637424213,30992789678531565876414272769593943,30992789678531565930457468298039896,33832208130014993213360860153287260,479948568225676996370371166,361473837903443337249165921,70452816175774495827795735522111001186,101210690147,479958604479581744309408357,70457359891139638563532955323616924264,110873776745,86177714794,696975387951878086046353748768250269405803,631607277945756658586032111525664624611949,268405146651481279625532014,115168023151,571733533401487125740041675792066562626165,29856974723800339231959038557590135,116242682491,85080734143412216007620653001469497981,3773381483992360453135567295102,3733781919438559667073520112256,30506011840789780536677421982454401,23204007592447390939370032240038530,25475914766627096899847914417197699,696982703574227489305465605738508566008452,3783299521304960605267365433992,114097164937,287750321236769538634388116,3723878398533908688737902826134,116242879127,29856974740725743914825768682164890,3763492480676610742045980365470,22068380834827200363113491885986465,3783299521305122734856098255523,28558900509164714133691705498047141,3783299521305122776637540635304,3783299521305122741453168022185,115169989290,84567298731,696981374102783336583550534367036677165740,28558900509164714133691707108659885,25962752060549764298616000473764529,253892933046530587658666959617190630066,102821302963,696982703330828645146361929322973008728759,696979375635865440794415236090395400508089,30507002302834934255441881071325884,25962752089563983969367094224261822,213351479155282403686396023352931914438,3763492480381300654491941311176,30506011840789780536712618435154633,111947453130,3179160593728676871368181158604,374776154674522877107835598,127895220370994013727906730510039206600894300590802,3050424501787622185336264856275,33650104151658132509397,1383073708244919693518825412262765475566296,3723878398533818651929728488155,114094019292,4080405121582948001594859852509,20528274693986792055417306857509598,113020539615,110873252576,302259202175810550217937637,109799772902,4549820300882864046527025410208304708802712295,461828554846790343225610984,227301225972649727527654121,3070233959825105641224507953898,372366714822651027402134251,372367305118461386107785964,4080405121582948001594859328237,3733781910583041515824864039662,116241765103,30506011840787714231125196656087792,23041728506159402222755220095013617,3080149569840360739476367479538,239270126800780247130634770854611948275,25962752021863695313052503131984628,388084079850297972158829303,85080896313544063617944993504364598008,3070273863969513885511768937209,19229903306034513293341548658430714,571731539559820266956078559138598772413179,305895129976429694563029757,163514598081719703039442570109407990528,34831632655246777520898,270827720819276809080410884,3050424501049698372594478256902,111949288199,454574557099129818909020938,3624823851101936661010415194891,696981374102783355927101626065837685216013,83086648750900355681845256572353123087,374784271350003903954096913,2347400303698572666690706477843,252695751842387430690394901,84413117695186279659306161701256827673,3733733552221550857218802979610,489630011036498777707057949,5149859945552664878946520334322370382028654624297144653827790552109860,3466348180898822679940456747814,3723878399124258614864468775721,3783299521305122770042350179114,70456386216624325530816945786311742254,9317956058027188911068416241286539404453251273538647954226,30992789678531565876407676504609587,454574999821002989960434485,379620269776376397172642614,37192743583977506771768,37192743713720954688315,275668146031837441188991805,3783299521304906568672933286718,26043881735241000870702729293337413,3793203040733890052314860622662,304674690433802035743036231,114096771912,85080896283814154106021368309990036297,23909826915584906826571,28337117550869238256461,302267467254038449236808527,4576057476125528913,11151701220486772758501950079215595849314997081,127895220419994674564521869248765150071068923040602,30507002266568192810809319411684188,33649779844097590301534,35420667275173707649888,36601258895891119215458,26861378024972473799524,23909718829193849738086,2505820363166608626787749041000,37487062721259958670186,168831428945055554463993205817366287215,33059484033738884518769,253897639110315117751303219398483710835,3793203041324257920268679123828,4540129834176254838,23909772878986988360567,32321614270791040504697,37191986873674107360123,3763492480381300700669818606460,256314707179050564649096061,25962752079892577412450068075025278,37191554706249824998272,3763492480676610709047746139009,37486702611429177889667,436437274973455094019986308,470287197922664710911759238,459410703171527897864082312,2505892906980809658449489990537,25962752021863695313052498836493194,85080896402675740690495679971961869196,33060384698677232178062,374785156793719442012574608,282920816586794545225929617,2515763782460643896209788113810,2515764992124333273787344884627,2515784337298990773601278628756,2377097571032919162774279689109,2515784337298918592861938389910,2515783127635229215284381619095,2377133843235266624495679706008,301058983453581488350827417,308312538371269263399064474,278084522940468074709783451,2377115705658155273129506902940,2387030109256473972392024347549,2466258271770738309985568297886,2515764992124405432539136922527,2278072040624234737382498505632,20203657091823791495107324100744097,3763492480381408751883483222947,85080409446555291025279223808734008228,34535655966782998516645,27451890065298370401190,34535655962384952005543,31584104809011551474600,29517817253581004346281,30108185121534821667754,31584104822205691007915,33945288085635041661868,406215605132538870822867885,360275537912893099765470126,340930363831955191593767855,340930363831959589640278960,340930363327552033328272305,442485446296811935570006962,360275538129070279925765043,442483380261475680100225972,336094069753274360757031861,336094070185633119124132790,324003335781555780356019127,355439244338615427194229688,423142632912737698656752569,423142632894712303955415994,423138205676134613663028155,308303831273901293110203324,308308554216915279507526589,272040779628476411782599614,308303831273901288814711743,253902021312832249476518848,372364058473490014717514689,454574999821002981101966274,374785746963422407639733187,1257898213499540007081870234564,1198400920284492276967687263173,3070244848864345375677988148166,1257898213499503969488221246407,1257819624170995367112986006472,3723878398533908715125376586697,3763492480381408787059264885706,1257893369531489613829794567115,30911660032861337989466484223644620,35049271596843900279592537636475853,67796956609947007405797159546214552526,493256788495342665231176655,493257378863210619048629200,4278468282136083506145896502225,4209121874843481996410426233811,115168220116,4129915477421837873158001595350,4169507793586349827613654258648,104433423321,105503953882,105504936923,105506575324,105507099613,475112864947218479671546847,475123491568991181428036577,106578023394,106578547683,106580186084,106580710373,107652289510,107654648807,484794307758040261008233449,484794898125908214825685995,108725179372,108727866349,489619974782594029768020975,109799379952,109799248881,109798921202,109798986739,282920816586794549789332468,282920816586794547641848821,282920816586794543883752438,282920816586794551936816119,282920816586794546031236088,282920816586794546568107001,282920816586801150348760058,282920816586794518918173691,282920816586794544420623356,2317687329479273182044364215293,2317687329479129066854140875774,2317699420803900981371137692671]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 705227732210975584111207796805543510882578891935453709842329248436674279295890483149797629475574312847186461300859063913861043328784296386478487368931134189173404270770333846606825963061561312236891332768955917187312631904233149643146995433616652365648841480927258102114989099909249111504193293406005049488150539077644537360968551555085839654515812596285380780065594088830766701470179268487554822567617957864162219154193975772994963065272716444653886312865801690699313184642794112948202965880571199947072021828469028784021989954051236952751825280875737983199931394863245314953029399596155589619353776184308924059246854463759919809015192497178085822727460306961948145989788042430355174510327113024754743127662750868727833891422696961783131326167214522781847914801979888686222838587353110572371111405239977126618848715017437405815056615464669098008502415997240334529718139146332606507335779310580748128117806413440901419779546255433828681704364264539780834897217453523975907851654669654149271317973702134288792209331421013406386006070373368736394848362311588512565231130730952270761924525092422520007457437113765059655931862311010661349494910662264665664438651319232242226714559855408553822323184644240325058333234247392530594620837198830930120345142864070682450002713626704383839711565393275327313255630807373004969890829885792797708208790435220739251200248853408143230337566036214931207085035971766574534129526373971610209254097515438672804428317885850789009028203741521315715871453183279374283307890283949951705929539079234385362343544999827210890566724846263488866636410714360804218221875618625516860803663199333343812178833174176721543646832434560888904883712022465605531272629690516461141244714192253640784624662870233329892825160041619561463946146965120925870308798344756814280878959014969758476838915376748478792003896159281339453628268425321798646972032614822615758335857060161313837503777435742459541472797374206586098947065903654504906844489557006855398650884892808024993732908234370612441739676550493095016672673169264959450356706714530094279252445290483825924890580905311053668826812943497515719950946878417766892420624667460486537370803828455480324898190565587162103701449011245118226424838604931330625123565571632000942461322884117997473202818705766201756634007511351582460604765580995630582873644954608362818108474405667895120691641258731573341375197662584903927449131923361627070805873059962532372467583719669995607093998307322728117810840107144741696355267031029890252555249747957134231860701445609722917039425350540140261575431036952742974288071532904706010889813276859485907328929703745349524939526295831176948231091859710291826138926444027515789960390675395903982583637165263730211988584939712727545471492168529064291311566163813418783076275892735726371276406094365144889509400566976454764187635124123635683385731031594468769018620214541811249936462434037544804831373020140681508610493477165044221872772918404846542659907878581847737028633780221639069086604338429357319496141397643183419433368303203820712407643827003773723454656352826436794318010261730052351291588046987736612159567221370889470886352264950902468257970307555189453896418144289824617464428948423519573563875911023450932745218776158635900310836707180885620618748621518426715622632165292211998997513030339069445233759167105587432770494972519280535454349257261708931884873373978911626582509866141797089311442745741992527018512873838392359478044274120074288575351728261217181710106992984880137518537879849278422539704086545029812363150672892304155092264083897702457750924966023266685437556242867296438349140689178161039563748294616642517158676200280905083167490810016809279021193002693787496350304617165655724923995194219767912986029195812249150442764154093484098376600238556617669247558526277511767061063705688706068515855331258327404143715336424033298945019499482963974405677005274586621076973218115283559579266742876128383963155632983168582378593009174563692437883478084404123128334106240097284923100184495959867598687823688029153032329843725992584240439229)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2317687330660261119537037186048,2515777080644479513137025127425,2317687329479020927684914451458,2317694585100622522853365126147,2377127796244516922344565117956,2456355958758781259940256551941,2495970040015913428738102268934,2317687329479453326032143389703,2317687329479020945277100758024,30255578934535570723849,34682797512225863111690,4863988760683451405,4863988756925355024,25680894517037350786067,24795270626727871910934,25680894486251025208345,37339633152164432024603,20284796639806441709928712057918495,1267804147680352996499180033057,1198451700629332496592531133477,3179184781248341367782288167975,35420883269812655395882,37487134778853997384748,37487135036140255417391,494465713594297782285440048,424348016056649290152481841,1723415658132555312354313901109,24795342688717003559994,443690829170483356947780671,278084522940468083568153664,3723878398533530386369204687937,3070237586602510439716138193986,3070237586602564485112032072771,2525680601696632318293458555972,2099749430075310915933848212550,302264663006639271734514761,2476148492572930182314990343244,3819512132756706382,25962752096817538851023880478266447,2525695107773648276458404779088,2416739461273719756116578145361,4576066273292424275,37488252071820866032725,2317670402008789161868189242454,26043881732822558899625518589285463,5709671416650001251793502589716905819424724056,30831778316589461103425851427263579,388083340809480362934342749,270825064199759061132022879,308308406480720952520774752,2228560484715800079741590738017,85080734133505068915752721102109676644,286545674791597047582168166,249913038346299138246847887147439756393,167502525477800362327216208234809529452,28337549850234917917807,155537688445777277236064237862169875569,2347406355559875410397355840627,302267467019816075650634869,26861594155954623845495,3070244848421623515705372251257,696978715322273227600782983254887592301691,287752387290192760381084796,156867889997223168094090578797234754686,63810651965122397204138449283530167426,1049896470536797712518548264070,2476164203885642158507327034503,25962752089563983969364895201006728,2525624985795799388758018593931,2179039251643550627919248626828,155536227646776834082517557187716584589,2129510768264001333967905723534,308313128739137215874208912,2476109802223759500195002422417,308312391481982578569745554,383169562539996314090547665756871221550233069853807788,10385831803404903968651367227888824,32764300128355721909434,3723878398533314149815147074747,2476167837747515523384649094332,3733781919438559667073521161405,162184964348604980624268238839980659903,264782796933714012697236673,308303831273901288814613698,2179001772729533281170834887875,411048357058066173695497414,270827721143586542874301641,290175256731989884867220684,696982703330749378297483459456909171987661,696981374102783355927101626065837685740750,696982703574168056086794574960264981517519,308312391481967185406956752,2228558066273847025726294824148,277154422952952319775224271699651990744,250569863037254002317148130494045099225,1274163412085754137366683136715713838060765,85080409565402373451361176314947867884,18600106526753745297329185781365058634396538094,443691420259010822885676271,1743228743095269751715900167408,3842681951956134581177951196402,2476148492572930182322506863859,3763492480381300674281539540214,24989077562165678022353925388539128,696981374102832879579058226062518505870585,2387020430027524740010880668922,28337567983399742739708,36601709328421623698686,37192005138780329481472,275660472618516384740185346,4090308651047897095818109195523,3109858921414632362678089487621,37191734672094974874887,27599608148458812937481,317309547632615659758158690172641915485339541842367758,3050424501049698372588841571600,26043881727981984815934859117729046,22392978635996709780170508754621722,4040787420632753455921579234588,207960035433521264924562718,117291216067217618419757989511375169434893341103410,155537525879453838332747405843781391667,1372176034793146549215846477913576597755188,160191203405273782887068825186599179577,287759176754973586400646458,287759176754980183470413115,31878856388623303710014,4107742508908418367,18662045389796671148174191923303744,295011108088942715088803139,45677323562231731524274072920384882694458347558212,17039685887048791119097532441885587752400950599,30587022593430725945529299947525448,19554590255808861361433132164977994,295012731672674566862411083,29856974723800044570495395249558860,270826244232986211777189198,295010370201160965587342671,1328615238961551985237876870321291205547344,85080409585200949090504828480282989913,2297893588806168727225953850714,19229992473987920370312382600451420,144902403650779691568502618205111719283,15172906370813698856760166757700982,143572851136438699122156981934696306039,1285060426603059688525387742198205064156537,2317670399204721928679705548154,27451889966313866499452,34831632655242214118782,275662537915365662125954431,76332696027358731559641257202510552594109107528916596548769154,277154422952952319775224271699652515222,2159214076980386613862436443543,32764840562511371802013,297428959638095568348845472,696982703574217583366856150860193460917665,25962752021863400093072131648689570,46773628212527706754082531005969578700744889144740,2179001774795568621825156584869,24989077512599129068293971209983398,11240887867063642683024572968393436269821302190,696979375635865440794415236090394057905584,19554590255807385621907232716494258,2476109802076023400422259463603,23041728512206245164304390127392181,25962752060549764262578405214033335,696981374102832883207163850541287111136704,114321721037147482059984202967483028929,14317775396168736609713656906336584863557293527,3109856503562993133419739551192,114741705673142131389597112736167535688108504749529,1747811206639388179090441706963499981149686,308303683537808117436683767,83764784482056561583854031221101366103807784495148991888168447]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 60029774629071573288275024468289813189322513663186789116717705489887517619453807827151994038172835645099489286899374631657128673882394289245521718111790938643631993937431016608987928873812396621230917840532061930874355587803445904751792606625725353571562521436289011916652341654374011218233598520757953248373889671428864013949187531811112047688585159040381606586993498730021850576522412194085143671360717566532191110389104211283687563669786647002055324872991275495256360430473890087009611834492735198829124361140469607623014299711892959837625162056839930966903072671691001712463378841721573029313561985507431263664732688453509354959113020819769426335930118277318010063106469456298821001251149678227622936622366062044999234575019822722247410637662577445440242110720048398228206589944040424878230532780415437178849732792621635730102489596180855317868015410845745739028000428667198055279385034549668570802557625581833883070892471742031490840947542041667115576569499173809384689519536098356443056962647719703028469396936621666996828341098953199262640027164779807423175635938005846283218172857511183091128902828510083108723772347777647479341828499112744416251926059123793728133662044059525259273457941171818604781107635069330234777624973885281087000688832346418128893342041575584367398832887608119175532528488208046935262996416854613278713690446832343660465801036595925538795799510109773996038454071460360026365044252825345971365092121164430251575465762167575665297342881308473778601693042164481112667581663561158532202018899140377209109771886034967555865417017156824481763185273442215408771498540679826925682277401636853785390197852115391420794866445426200859872899192866963710837955968643254878837518897372825788285060982540826241987206676601142177610336684394279177398524771318654680604928116460587253066035989989513305521742999531336540593344340635347842555072333639239647716708414910520710314169174829917636943629545105947462532662794717592981169956427431685648049617018880999608168603774250735386916931277792845545169239178883021008677476898759778851781118928026757994337037016530402287963675162754344295645440276123380584499702427899955702996738798771274422680479894917584702778382985419764614343271433510959944992701779675971831896975653869037160851889840048132404220582312255625956317667525316683090090811522696025113110197106538128391080559517791658483978877228665554497814521437818631689017990292373181929728737242689781794256608401432475393838984747808713554967288491543621373031181835601061256277437173079800382551767662625365381011667153776479833747481234194215671026908741182261096866672151735300089685183631523335041356783842069012439513750192753098081393460726433229708680706990155060713224019938151969160768784880124322028880307069342703516319516177720403345171849876653963104411374923192381636513604663597085412091084760902289124749185894384057289441361161922066622492024231791571203253246161965500850718754585446771278484324669615848726968831752057710404643167498340732992513777300515380620673081726168608423053076121207372587692533556218056673950942429256159054988900714174306447769559938327450916329942068124626867509141916853632831286752475452480576232730327272847695943848732751346585313980993591557882129354090605781949153645783454053002481636303749481664724244808214813930385709364897568928789262932300483663608270153823343279066131208857365740930519660208437399671446000387031279949871111175244552472022385255218394258214212345191411209030898442922664621225086538370630)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10225193418219527299371861103900852836386578946086748231179,193451598171349688572155404,3783299521305176813237878625805,308303683537812519241291278,28042438110221288936976,5397395620408969733193057233077596967095440936,1747775316915128980677936634074284507207225,227305653569578170133059131,290166990302589735440487997,25680714168521618855487,290167582453918325531743810,25714074064434744971474952225306577451899612429104711260411464,168822178809387606603971444087015478858,25962752079892577412441265270199884,1862070986719092325309359887950,2476152119645536931389383808591,33208084954392925541978,67797605706495997293460516603259197020,85080734143412216745436372754323117661,91354602582864090170423604201674359374599947556453,5665069925587676673362733793092482113867028091,2357323175976059072650696005247,86604008392667730469664654932027438289852854179461,86239034576417668025585790076176991755377262728840,85080734113695610434880810926968805003,85080734133492979066594167933251491473,19230042004891512724051655501551250,2416720116099134423836301366931,461828554846816746537981589,30992789678531565876414268742538902,3060338901991577922423774582424,3050424501049752422387882268313,304684728399169200084915868,2270449032992933821782380903406934020232869,29856964820279730287453196325000871,691536856231969060364920366684918390986409,2515764992124459475734665369258,25962752021863400093087530717976235,11329998275099413043622835685104440811803907758,34093618750726335108784,268414002169590742817281716,10304702164990592849198520632841914,2228556853214911784722152953531,3763492480676610735434146158269,3050424501049698372593137063615,23041728512206245164304391738005184,2080011867345974132072969990744461946951362,3050424501049698372587767830213,18243686561005654557808087485114705637470836426,388084079850297963568535243,696981372966780223431342817348940668376783,84415795567535305761764876140239886034,20528116209849976061403708368623316,4169524714710469279939035862741,1344948793871870880750821824228132903982810,2278081712621087464774601807579,222466703393909317098968797,74445774203715787254945616538280203998,3783433726238289540885537298144,1252378029524130522405078605818318665553636,23909772878988867475173,658861770069454310715328574237959507875559,27599482034482358163176,2416716488878863553430177355498,374785156793719442013099756,3763492480676610709049088317165,303470489178662211870267119,135596509794256877749766121605765011184,1383073708244919693518825412260563230988020,27599554059083795338998,42187652673967430688329894578991903749140362885057409045187778789370959610,3723877189608053051911195858684,696975391846130435672271264922239427548926,152367255374054305724067777887879167391407429326593,2227012519653604516969650643044061765900034,10142413177601617588666006243120902,85080409446566169586263853060223276809,85080895838114635599865756829499791115,25962752096817538851015077942564621,24989127097901136677734560738088718,374183153098463745821511475211967241250153042697918226,577178715886279451109385750502753301632788,85080896432393560500852723380489983765,3763491271455481086042254513944,85080734143402538254627158878934439708,696941491907749485809496385997084092307232,3050435381382074904257051629345,3050435381382074908655903446818,369472147035941,3050464403865959064571037161254,291376655703572692219434793,229723357652873638582654767,2505892906980809517703680071474,28558900518836120726619945607927603,25962752060549764298615998326019893,5709649609331364317484795047654022818803423033,3070233959825051595825124316986,1241471045228968924927656273771607362639680,1663987281658921707677504771906,3763492480381156539303864473411,2060145022143431281212756727620,2545504569648414833844825364294,74445287386268799915788224592718534471,5709649609331364317484795047924269582771230536,2387032521352242679496432883530,2416735833167915194939288622924,44214974365894249751705042562472903095274088568655,5709682301693920647491898338134494794155169617,696982700328477381936731238784849287092051,4120019202840080170391631828820,3050406367162404153156858976085,3050387024349290319090063021910,43204940494870398008804077116720977752,2476167837747515523384649160537,7601558050696443016214319091137970288889610540590601213791,25962128096456822802563099775244128,28558890586300848794977315641628513,155537363828188413600471696454991484771,9087618902005669670419954672146277,696982702843496172789538371354309520529255,302264220284781517201020776,2228552017806835285576793921386,20203587744205802834995450542724972,25962742176372263129407868882032494,5665004573425161177170812983153790784528586612,272040631477986096472168312,37487819466748268156794,37488107906052837644161,25680714304861597833091,1285061755019650143322313994743478297565060,9612739953589613098244354212054445662562866041273566041994,3783451845220452324605416937358,17363565088512509717354553282828176,3351078359224915858,85080490189924980418096507144166086547,13827159004460654736820486876101890863656540053,25962752094399687139728229582411670,2337443590648406740186889230235,3070166259093691409269766526876,374785747035484401603123101,1252388662049933446952602922602210836879263,295010370201167567222085536,36601619197035313534885,17687925161664587275744380991051687,696981373615926269470767868599715203159978,74445774203715786664649797383481399212,3050435380791761079494198990765,284125314881608709078587310,1187040492330027617438443118701383926421423,3723878398533872664338930374577,67797524626382444011397843746247808947,20609315192253432851092488552978357,124297260395041990661473296509381646263,459410703171492704633395129,264782501767774641478080443,20609275568500769162006658383353789,3070196483124643542324197758911,20609404264692992936751776686380993,24989077542822274594695097619355587,10385792160306032874741118528526280,27585225986602111447124855753578442,1238086335248711590374569449419,37487062855397693560780,478752777568851908727478222,206050948117094091949500404585345521617,307104349142302925967628242,205376111180557190199366586613709805531,81853547887129930875219642709465898562784730421223,1355847134777367443422545482879348780570600,1388518230496991906639430156033233550907370,10705468509877409109915682845961099943295064045,1274166737914488045995417130778059708045295,2317695794468569520117130729457,696981374021623979145520266242244528084983,36601078573765005842425,308312391481989175639513082,10304702158946406833337084407158779,83085918296900550559280459308161865727]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4147340445537767897801107069313864496369823291887075852986560045036701244971636420983731625025353503421000983071036296073775384449616348231497784796124353986361498103505266190825393736054054437182572939996601016632628814869428331980504112140321630323385719344703658789561042781218147322823948734476648181628051862277925709761991200404025061997361868125808669823649063661382432149340766163884645666961385978788641087622535974508183140947845240740295764888856565217128686002746545218998959839514103390542632235201727889448652392381461760123405021970636753233384911960769162211091805104073210091535469315193393845428362475070107810570028805894597559014707214066768126037888376433222578991534113078673903158192654155512849413800114381588135855759781885259195890741374531861620848839570238324595350935426426311947132625423042987688640718890802973433299513848855059119860538262986645893726936368667416730312018361655030341867254319487615830250189126093875996744941380259863069751849214040074133882162283347071405790305681812301752343568515978909060347359590196622318754132147015881528255703181129134834998395893166772745325864505774217453837374667853378285028459332722639081108758223664723566578241015874526063311695027800049890025867724559239577664693115028654847444442133187166571184994258005090282634631661123606708052963228900065987396601654476749665376577526011920520083529091866926129935078379392324742251823103987999605936265420445087110685096706493192519077024564554710732510183096549323513541816799317717573649823093233581317336522111942902000567009408001399736834018098632785321685097916416544808782350356573156068414337416908630599858572682978650817656912789399760761397644157491712723688204848277500009343813208883727894499318155709019181351389866244067614748714948219219706246158023756706219596337329900996946090014188449422820051001042522048798609687537486497718540038644942971528359325773454537562514387907771316178987447003286915269606036982443046398297781830519935056447889645980746834806465215021310459847095853564852360911610550292770706685386339778986800762496393398058304166004975207321238782436218806179210902437826971000719612998242204727219669735507457005719525056778898305508744320538364412883358053909075786550748230648726479841779136094505276810567701282086606935877657577091584350187331048742229363890997237585812639708315538812301388001247509947005422169053704933711480264842448513631494338586290709721820555489033505488745064537525894248701130047132387529855642928924403590874845940265647476288695815576522014999085600173382681102488455013503349586077417519296752152021006808689105576838666502849052719021602970356088321714848307709025390316122479650007218301797441918688335412067486268202861529790934793916678553984065689001515431711815672809976012439634775539947079365102801858578084184660725094114667974824550629557745203084179087045047017558723262019214868708416542036043915345219061297316013508140595525442427312395775753824487159101174629350699964690333660623122242510395750894493175520435321232326429193279228697588888124800652140157871539346581595494570312483655450675127539535174809728561039538261988117203992469964905142656065606503785180337131548340665200328611339744996221453645729775802196594919294640528672927448127873334969485749119552270708747456635812092112051744779088505839532744012095705015093928733044304180750345960149097037671955486269736555044049641417467463539547271986467647283996698483839004987290058277311082932119056707484926764)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10142324010852117916111627854059520,3723878398533818590357076350978,1372183347169914212203940925335313713469485,11240925980013502663677675103462861673446807633,85080734083975374691255843334925359187,36602663981589582616661,1350399949444092111796741794921110823540862,25962752021863400093087526690986111,25962752021863400093087526422354048,444903593119979562163771522,30506001937269170547213320898517123,247857539806734889492551813,37487243005998113790087,27585225980556892053241351174396040,6228636621276133689565836794239827992000465907869188659368,2386996253282290156061313079466,1862054061462415769924861597868,19148456740462739556785849406527663,37192960029470452226225,30698553024673011177651,37192671700111676971190,36602375751210209679544,304682366134969280585013434,37193104116061560674494,37488324008449295554754,37488324131611509561542,23319422840687685048520,307103759657210868664342732,232138551969911445382240461,37635645810052944599246,35421856282648058960079,2525689065948707416136997935313,35126834603619243170002,2387032527107626828292907342037,1663987280330666062377869646038,19960278086147424687330798748309719,442483380261466868974721240,459410703171512495842433241,308303831273890294772242650,454574999820961199659194587,302264220284781502705277148,459410555597586292834474205,272041074776381591135361246,372357417537512892522469599,272040041236183747312163040,459410555597559907776633057,459410703171527889005484260,308311652477198167364376807,372367600176287969400625384,302264662988605082016061673,243019918301084286475344111,411053227052551430178740466,305891440501511969968036083,3050430545678742395942117087476,20203587744205210467511671060601077,2812711000024906160495431031030,1109328479248702872074074790135,3783298311641415384663353432312,155537931874327154052174940522367162617,165508034338067274143306388834926991610,2812711000024906160493820418299,3050424504739029172934121658620,8600633083084024112648552952436989,10304335654941447557899518831368446,19797969280835568923860868998011135,10385792154261403704605976006793472,10142403270453049909069244167624961,7789386226204146541703005213366530,1312287004208619690570958978662070807173379,33832327020622881016240913838643460,10385792185693475230774514389129477,20608176124192823071773857920719110,5274040587752291319977939710023943,10142413167922388783507020992387336,9087618921352024811390322480584969,84415876746671973370733302711711668490,85080409565416877166995646704291879179,83086648750910034172654521025814075660,84416120135610193864954839932163856653,84416120006802767036113277992681085198,277154422972770233947747054236986677519,253907698650631607918955630976775788816,10527225900441528598110771164048089913075439889,83085512698250258351621328679371315474,84416120145504035689041153405901117726,70456386216586847059251190246918002975,151546758450793407056514420380967901472,85080896343200216404954926920842090785,85075865711395200756815505926088333602,85080896036191086662180618744785312035,169496854308714830139764693340192053540,2080039781052617337283866620197561972005157,696982702843496172789390761326740383602982,15612209517943605191394862202922440310777485607,15612209523925131172426983630989572082039036200,14317775398827192630992840816747663542198671657,5575817938813371564616359048522071755047770410,46773628239745643809881306854939173011306607483179,1248192555934793988723529972610682611881254232887859500,1017711189074136231503312633237279306549221937459173681,305890702577699229794441522,691534197289090749127813928426111381805365,9317956058758073430759218042018397655946250032988809206076,152215024054979784362343871781618850111,305886274782577213576649025,220049293881869139562469698,2228535090779325331316591237444,2228535088418015971499210840390,2387032521352242677289356564807,372373504827760416759912777,2505892904176598281485359749451,305886274782577214113618252,15172975706337559452264304295024974,135596672063448108790380707762951952720,2060180080992452322434877004114,2228539926335264039821157898579,3179184782133857213492353767764,691534862065506381993547226121776928299350,220049292764958837104187735,299840464750361257841006937,15416364608281867225941056737024346,568767850125938106952591614470014138351862868144822621,9724077810849355291300445584440702304708204896,155537363610271070953497745215089547618,51628402278412922724645792593927916043914949781383688060410253,37191987010030463195534,1383031172137560050318928111650802012264850,1743228743095197694121862142356,82218566838479671345881258260471207827063969159582,4659310308905810453416311405666904199751199329770626357664,1012801297335376352413040046107274671036833,307103760846097398615808419,307102579389785553017805221,37488324114002409986474,3109858921414614328486222698923,11240817053766932552597606301681078565819029935,123631834645070453830834415516544342448,37191987108970669971890,11330150702989952685582066992739555717233187253,10304078168249422613473980783991224,308313128414886849001101753,142243623358550576223581226246453074363,10036348133989489350237345797988909972524538305,1225155440657154046444208679501475969505731,149555107502112133697378280161702844872,6253318209919110816975468567280930362936539140523751119308,9902565438211332559882379250195539389446363599,700480572031126584740737768648549569604125982285109718,8296868227771403078986966870878695558808345050,1274163412085565954763347884287455269231069,27451853801176331622879,3109858921414632362678088964576,76738991798911685016038167299531282260972196413661281750096361,28383405261506221064159029360952692359729224876421303086012485369536453119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 56771361576703297882623775636722776816644860035668315894347668498565257876411877548085784578332228848793168569723316899475512497206097606487176695364654470786687285260816269436937006530227175190089527426019013188189997052630359708682982633396967985476838917197012967435441610689992630127744044366895453700683220518402131890014528340505188884772634087611758263197485401793890209828243360645768289315771432478117865251560834582626068326609562386965415185117303725508222151586827092524422037659043427136690125052733062814049087463398242220640334499367417611709056960860033635039217579378168621795631214038112371505604060739796492535127735273578773280248889506008135906154141286000821672522751559733527777301324357539581428280605648118049493590281592794520938417265966043712030009238048626075964046938167574676774632873225052462218417948064653378602254248666913262849733821601785267885828493237935080055316522064018012904332592623688740593317358421002102387886508048357096549857271883475712295513337998310403132834883960143804948421931581635027551252365247253042334344043288404396391267262624610901220304535006164947409255039064069076970451085869099932467126099868143940065030951114425129772544213793115026275792352429252667212544740700235912027119089759172375838039235453750764139872101091268743520984863086708277031441861038779909854999599279767840732022708750357725913456672035043430821706918935511915119210933932089955138672587188558506635700917943231762128871626746217943299311022445550902995849704938855390061480911755251515306540045740233716268919747664507146249974927579055556678188984540892132156859902917379652812855016807108494085980187302873854123007967961158948122802199011071246155620739385996262112899945146857730294726480540244918867967780187591161418075992805982391459960223121744250628933772974340275720608452895364232493385374453180087349190410866909779498283491009140057166669717245818983565360693308842374789132589574074940155015372079669583442850319697330753189189828247917677293580565184144020647010400840351698533610172267060802231280775262961761038867477706712380320277062311701186912035911476124836508057085149769659926437867650353105364193516461640019828888304820478570693116097045785799760565846395160827842343450485698991235836092400317767952902930294224738747050772880482301578887108387517832418886300511937808063700573067849914149965145907760207352704453976530136824886886111582514172985795484547929097594727248939841072537466804545917536556957629841546251962342251307231646896842055037778947246028287726899418465733028926228909018920075151953443181630238927700010670448980474422815372151624565107760702976039020156454575710937775142100594736305676284986390899087371456496488814320397415714423541558233516935694251927218163309063101887979413113212302687364778092155012327285077268887198473951012618425780518526785216353139612831656657027823931685265868949087322651226447703139931861659610232663125875312595685620640900302352158290181079112291169987147078958161794723662220060578989323376600486490170433618026884331925279494720845870656924979787752999475839178520236789483120627018497203476008348718735378416979950082833808691055391956482391077855466600832886745786166508923746085666881980013712957566599063096502101002939096733663501486462316867595042678251785568155540902138623888650336278685586418428697237003304)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1274166735317814692673022323490898125789843,168832402510634559234507409276832226037,284121477454383237738666756,307103760846235939496827653,461847149182795861154798344,6302295194155570931714910136927796814834992861227216804804,1236237474771948237645946701200454775748410263541095378,193451598099274489729489875,696982698705854903083654755735878830332884,1677063050133865967326420423569042050390997,1904778086202088331462746116502524339407686396040890377029831243508143551025519597,2545505776507316276906508065774,3783299521304618261330163112943,253897639110307864196385470037093522417,304672478409973790927363058,152372786280127982746978330879052725079761439235063,2816342262797387930352491138101637483838050835940826184342150754993796854641335295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 510098154085049111154468606484495531202432827235323656952549960612843736287587175553404671947917913606694628901079202807030920386802934023684550412009884034233756294793540596908366315327486176181365915593305323745156332102216782757143031647447219695071307414678076093824032431368510302695421293096868206901602010367701841452238399260466172661771743760434654364138751531684834835693162726282087406848234200317712976689589613264056137147573182834276760294736293263617856539682357305531292752982347096088741604671840642674840201326918962788210822155469336752840428836886127645635847206166647349322743849524945163498378498958956788501076151834676942475347817026493308332719990618025879661934915355160463454356327345272842849579071936295391014701560220412927050056210289889448738755481341316998419261152651499935498860088197049368029154465055465319446009407921051448219161515835222023223215737719283613384076445196678298169062662060485047434545365386766028988780550638230532209134998148853027468606006936136939765619522078291616643979384811713673465443990238590752463071800285362216503210433489300614993621756744481596969689609008507456021915546912084014783306246603369632742755515298571413679406652543564694020461715705427613756015275506566436470449169410108571311009437581671355624128668679935724775885464064219064998534539532829264800089743168634664979420887235330098841980437233703551977598149806156902934988692291709160686461729171558622539492631976460924640216789942709310476787302375346789823190602558696176397126298826854162439620606890520212097052986086565908702306069159707504071351464094135865669138546259703015621155429910872433837392926583077540417888491576255804888586107498292411845896293449225521340793267497631076446353972232968555079138608671354231000588909444224584219064018591026161089985397400787234053420724201888879646291004712724748839496900984713595443688129299553024394835830426833704184472818079082580787433532704739851453167410068053688544984971068152696054611969176589796329411290360177580690888230423717805712641275930123282510831679721679012090096330184770477810827723421129154444540309461833852978364853831650164136380296616089891631429855564403860711525243499008346047298156961099109161998045547110650979119675432539028883669736121465833530500301765964420830066828572789042558841317886630669254779760164135879394072580719359559799798803584272867394437460396499902015884089246789894974486986789315647587581224240853929215549775364543709807562252723285784943061952686989556979802357708004126902720571097137137518687855471851696507653112785464714695746005998762222474885258066139224119555383322029796611742686233003746546176750940948096462796650404438407478254166073763603582796545712059758183043007470849491703388278486306868296235441162641716554141242944839905674000530728914440989860599951308289636128904720554233147420161888109306369805668)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3070244840157428127491186433095,92082900020074655249911131427553987076111381240953,19067327102048428221171213665705113,150907894869622587603185731867889738111368883313930,13871934742031161713619331778801004199894818066,6302367041941526731215888882117660498360400495231036562716,3109858921414632362679431142699,2228559270771673331353578806591,6302295194155214108900704063493824038705287339036117835098,253897638971610222615902247089513700699,51628770128227102294124958120660572845806839216675594716323204,2592649582377859700630362106677772490711767704967285621738076034140737230145195422163550997269628495296787671204382907903]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 162623043774488419314847321280220477847518013969478382097164745202592148807655789646015932942555374721271484052398149411956913089599656915137229556539539073937767113844409242866548077082221680945892343298869211833619647864292572256287558972059148216436172367736623072371714541237363612723013649270522148755348001434826789194836643849562361545677103094663130309631122882764073159656899915530542995135921951401369663937807582075439993700486382507655639684977764251800521914436348987623736010055457727424195790571935343790045988351075565770077721984746682775482438322055975370801489347088307529442134069888783074868069119356722976183366276694784589568851466551135379453323223982604224703616341994947674164863535347692815957428749083615172568697271455512039934450390266120506674180878603864663296967211324831664446729792821881083877099300953297606567005356332692606084653703993720912834480619538273872858557275361791216172725733079836876541744663010592259887508151999085862429394576769616297470476293955768016063493296051513071727389366833542557366531644781933537664004396799985622699629868731374291937720939744528058359447289656505873477134574961383520931939424354355690148577707793032517490413402917926171772939706521830584390355602388029757333312204858033036153370273405033343681316340759879192252572972067434795040589450223014410410656383995551432890131037474623247637507893952424301128046113323966026534521441773985619891351451075714411851000153740692026039751089996544569501297974719657453016258737980222964393419687719641570934144740712328675081330624041804758143686413026553353286584012389459678578853742114196969304347557709529945087475943091401404275020024678393313075728304684920433522634887796713753040414994594836996151433243252200093081554219282045917940670350080842451710696478622052930742736244722835029559973227926158802752929142076514613428845576576555452084668826827221584233566035341025479484983480817057226132796603012343769557733347278706914422476959963637884574965468363109903771257025798199391743845385300940309509077323258923777364767113274410990663190413711972887146957962230900559468190291986173976330942617743178996022785783596633801240435083127149894393338172715795271428924022285602556255505984230111261773091382770097423175083745143617496628935237370451179054283900412229135938160277903172001506895822403662607430573585586189598204000479963359927704670733259765793709347774603808577424784888076793138185022113034546051780321282619802763752316207444708809900311620360020892435184616391749978144824340793717009878969533584693796856948642224891558524702053245292385959925878073555518961859224012928987839729313720010702299708120904799448960644214899922712652048220760988571616643356437914042542081978093762371816050979560338156582954383957581123853531691072077357209506693552827952185688969385340108189180438015788192)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2047298245255517294055790867933772645670496,28383014287976290001198089538143648497524156369252682707641380025813180102,10304702164991035156725125017771727,305895277099907959672282890,769323143817775159777755647888358901139267610848534301,2228552021201900888468440915743,139587679539010991618061380283449617961382667722530,10385851542738602978499239236575034,374784418923954293264588604,11285451232540651191719894159823392155832164164,305894244640800547561447238,19797890041790804217986280237178697,25962752021863695295038106232692554,290170534257403017484083021,299839283726515924628971343,379621450422038109479051094,1154365406816391455905611411100814678302552,4169562199379942833079845461849,80390975988276670066457851955124010836098901417824,35421207768704862429029,2505892903733876423708277284711,2545474339565615470362938056552,28336937351888429031274,299841940598147285410946923,156867889997223168094144632988953223021,155537363630074483623923312809081053039,284125610029513888968286065,1851340786573205404646491160354512563904371,372367009952535204732903285,374785747035486605189783415,461828554846755158048350073,1328615239042711351138387875717699641548668,10385851542738602906435041685708673,2079954478262417324638456094594,2198807604727427660518250979204,63079919600645620181841024996126413086758209056459001547595659,2525695107773648283055474548620,2525695110135119790055116447629,3783299521305050719057461845903,2505855422014891020492617424784,159525534553725716498185918089920782228,2505855422014873001692840206229,2505873560772323853564369969047,1306833179064121069555352740368888683044762,308308849382854663074553755,3763488852275622205095306239900,24988770498633535441563695809601438,3763492480381246611295070232479,3763488851832612105955277447072,15578693226679569724219448083357602,10385792183276066169276841876660133,379621450331966117467987878,2505885649293406934004113481639,24502408684908899866776931010027433,2525681805457057358504417730476,3733767402144878424183733362605,165508034357877941549331317120837099438,2179022328010241592019038904239,468285033373239776586210792628156408995761,19554590263066253201888247389888435,383169560621908991149091840032848311675872798493056949,2386996251363792715008245800886,3050424501787622185336264335288,1197934844983480790348695737090046016692156,285334240449004158072299453,2505877187107096868479346941887,155536227815159650196889953791322103745,203123447468136687799115714,670544266209352282795980644680839685217867098177413063,6302379020408946322520124898959856046611276470982718791676,3410844676944296863052046997125944268784943182489202554684552422629375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1840965347552623608220593886239913826253316097283167504742239837869487878962455299097594004961223492468150046599763941323253561842144440755030984524512441599762584709988703624326932530477922592926729591377938613700759384550702877749318881917725519767611017435205172527721099517106118889809885718725201358831754354069329650345468365937733420024793963306645254067758859614589615043975213915102847557994307595513291643014238133503068102185889885889620103646410642645877940902541050310615244799542144866152271669052558312044615470963936340239545877217059209347553461111563662898197923535797821833132428280963246561509930232411438309580191277326060666313760605101846230309499647251932302506582825230033218529248231640741406230660911470339266028031883242782846794720149175560174195111642237254659666760271869324058006217208883122027270433625122281268531711930937773978402050772918781901285998094229604189674830778012755939515493348581104212957657498774803448409736978387457595951720792938509633000392301400556705500178452442036621417757784678185147656130000765972595733079251092228720598541540031395326213241543544523485706302964246890722474336504010989035634985195045083612938007948957722040263377305571615903772653880480552277217116714803661039045966849077317629911539389750611527376532374625909996242482303765021027109809990962361327207684186000511817646358157078093086461048275172504773798559239326218285832457431140038080696759128518306982553559987822889389165980682115379530026904565845650506656188678625981609622630439856293411484437468263117182579764827481657830119598277235141417574690878832819210178936540912860583197503061770984871341179602052900879084106362538820590214626777440489681550918974650745684833416939789604578222171531504587303772094478124660965501154635071277888385633139257888889799796780223820114523079354357790490594882431067726303626968707937141217230379784523728031891141975955651245725086674857225422277131088351707547650502548111410586068429627338034613031673241697032620848044906284767507931383466851611446390182284147165502474578118799604238058934231817567043729680583081522567566671419638162418927672047878430017343991610949870396619532452436264703088467343780552064813983942945516489177770563350582804563781767825018492937320883264963599228328843712502343627594466182791514125113160158181547369136101948443198235586034365508553957825898207607545470909948562896456347835175189809180304693913748950066780783614431994313942880703057907724248841731160545040806838950426902704787831253953874082332817807955684155273990307857955189658524615440492979597376293388385053953200108333711830686301193886119437276760726562090637476415591612375920035733821005758603298410075140703663613909182870846462021302684942514141711886939263896296523325561128335237101483157772846747728959987497077576462731577613948210730501415473401205232478031981977348054051692757318356054713811763858122688425784521458078339787063276632954970752423393566771077529162066619938912583794393848728679104539150082266411322832247786735147704616035192372084199896675408949995478552070641884033435435072)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36601799341020408356885,220050179631829449866518576,299841940489869561345351809,1377619885372417418260748162715385016361095,33059411971728812843235,37488252021223999971568,2387033729982662174168150745330,91354602577423562093195103583209363889705773703415,232139438260495027335864570,22433835080338885353759,93912765687837396897675476474868237806773854282068,290169058301530614695240022,249913038346299138246847882733287088471,204721233600970220444824428248038515034,20528145879304637138533734583378346,51629088788523648864589088874764056007663647400692233113182638,757356002857521646982460276262194302137141132602384824,1852161422218433069928047452602,11062476443673911728321922688056225515489731013,422945496434579339577252746099910387761591028287853786712063091148,5709649626614249296138148410325377285687845326,718440599830643992081652347838920532612919328835772881,9220415153398258042164331098104794679462178900826493952467,2052668318163444066229437635533237417288152,1875122643505107350688784014963332746948617823047809475326328509175711452198347254,51629088932208626316695812891706520917018363192595288442544639]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11784000126678217913809864065068128458598476942898304639992663158387019436903302239500176548313083357797845690967578215128787039908421283042878874722281563718003046644113068919007336600608319086749432851772509524914588870826697448289325191538813504846004435235076696320536880076234176318175527701498059680930908537465345921647098406459832706183966105058334107998630355555503594015899962663707463842859357469101405568596216565240444216268209326693986315520049086610940878210089706720698819993972145340381387986128817674319420308827403984162995104418012744534011216037146271808081298847898049970786226625092022053560599426504628496982349687581723125538838562905328701006115374130282790268239315633365551387238811830904225287030184671331621953162382067488172204328930181764393826103278735253134643506620363492938851454639937612591938068362396780611053152184184062401438944463881709792879572570108738925493042393393268200045272452750340763904254311399531412152387120098393028309510132241972851186328882656618630547360484903142376940239099873142691795707000900124359376265811828538115813484867587883921525023896111353963653913916700167133380506124618688780017986217353349339923589871265547505390426668534312462457502454916362582127214246333724589531522840319372193802352425669870310504920393046407327888346820765867861404659403703918090894082213413365278589791265589730723436425521573579654531105275300042423569239540506328932443569101320180509294662353479593279476875131749131401858806495674258142024568439696968784365544282485831897761518930799977066074110322011775478169299422738925519063472954885428013773944850497795317242325450132837962072016835532012820813811860502251473459431812867648254577837606533717778382454854685787496038912282589412006462164819919543881194722705452581904099221874014445402170491358948893386710162496028068626783173891409373692535258078011313618748250358769743781478733915174755319415729097556725815074621717340650021819213472373023233875658016667765828993050422484564792253410262508529549871508304427796231966659792997868308422049803955750975335544289065595628360362565582352884909283214121578366693229795306286586424187833424312890913710869883022318466108164595095021312659792818381335679204517579685278451495445807865932917798974092922709622811421945447123118581035315291125861563722904921325324437944530312736602945392316453840168946047255805275311313131717057585808689080795910134388212243963946537765882589676417662024042350696082300262338366857803847176955334265334341872089696197225488080345205542007891221139015797995304439801261630020042972750152045233326353606537983321895513574783969279694017449267026584182219942037078369979781545842869185701334281220293401513825176365257158903863030644179710746074243041004093499952451880464360554088012524362832157319839259085444653351897865526754911965455313616286145198831439057)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [769333374329263700017170442264735795193202134004015715,11463971552268267805682233635134552687288525428,1377625202284430272112255359933278594540252,6302379002505328230540660344211884950503736466821575091090,168827534217347835416743207786672628627,6228636621277516379330271726426679168763661744429039854485,51026364565969696926221953438469430233650297353020500619043741,33352662669049665500858760530363133419872835837234802450564998534693626788,2047303563141056075351601885639641086567335,2047303560868891409645643513775436011086762,290166990302589733560689588,4090308651047680876847916098485,11285462112270417338834744813994770780631868348,1377590642600037729147907355856871119365056,6302379002505328230540660263032716844919815417959653057479,568963524376239397448521086148199913357659423227421370571493989372313366009997168865761112892511221982188,205417386076830867179079641671189426834619384814910119381909427120892216622354262926631935]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 358314603587884984367659872286105495508543527161207644707554890788435623467302409012855162423906627565772024639348992820460333094571911543437504168311801114496514408561068627060662024863877672790192477012746793713540815581218766383055893459936054646705356814677432463220674322228958309986818254759178663321520035480123578639160381594377612708847672200880440781412702329631039987994226005634508487482545499329940137843067447289044437397486556366969113202703951348842007330955043135099039310594777667552777372225320342726472541878875048347011950507316364994147163451794562868457997723553550844582196476273527228845785547788315389506423899334058437686501862710049191634358822368382867024559568556749505029550278202623409188344087109926393350157468625830987293033128544827589421277829123167286989911815036147160428683012241397918088350806453327630272991476960629395549152460313908991881636600072893842667881343924514864262178578164099441225855547965980072134550194431138746458173360295824699220870623591553728116936656436480160020502618647735569817501493045424452630870702176503964850629952400832108804302459151969833414525577643416462895301388777196446392888245191413116403801237225664633564745891558093207644100413232513129332429908236012868557393487696961703016594156383423768549596283973926198289250926434714664875255258609039997628424230555899497182303972801767371431899102709685644056806453729665051383172365340363240434794639384164778742463560226263430313731704135106455157162922584585009495834562749864184978618002370283675619407983903300658052197386454905978583200703675998770133112543339514974538746119721581438645697202810670209438338336195340723586641044541510959902426708494242444271003652040576349128082509319485171256499735778365348175284538890738203471355457625849057133504454298441048630203977235772429845074482307282997008970928736226731433397448415759022636080493798156854207687664582020562910174923527691002482453683778016231915665304426414262504306203770772426967692597264190939981898498391511575352489894383746083333340054392080018633869296385188641964006137560195359601871164428985763523848110522201836904756008739407157840866646218488356640702167705505659419717380771839118481081292574606906951945553642439361798704336678972107939072625130776235721630518882111352087868189182025551540277169842437811873392716472844291348829318862312877740637534683715806353622267082639822117024890258404738036544526215033568255022622645472120210066081680857869329960475459179324652190539673124375581595309385896098924498573668012793301275604039750243034831748969311669547395920403772833155645943803780044826057482126757896915996383593216026728307971634659165082462170312446634940109310904775488850863675483660552034289039388872565886391668717652545552055954166958229057398202099554634101264920891177327001121026461318863888329290448637480)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2476146074573212489556559504531,93912765421052697756002251253019506220561673233643,6302379018582069275856496819142435514863005502768030164360,6302379022968536680652588854573182474071137374513680098745,2515714209122333034088376837563,307088411101351451642340798,203120790380270973325944255,253903156500112146420690904167015720385,69453555189114345846346850429345063674322142810786128027765454387838962311171017541871149990840247799,92816059373676033753690442318028268614064839075324,139589821096634405437207892533736548827806368245247]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7369291322071344868486804827253638419189612936741424284533329568128354903802207136031720826636638245221352678083430904736631694493081613558494507937709863143724436579138711799586952253732757574027239506460290898879533002673703399881615816643176690607109770831088554152680993143607346438962914989164832854511384614596755408260794886156314674892181809399103578005266019551004792459839768236894464315093622342897533468160287126542588939608693639905590732216096271508001331699171554641255864739438208847623165540763903867780601020583068250180035496835627193895913663454761202230014238307524661614831831898146934426866029211397205529337099957289126091170861410537907078621203902571968160840606585196639217423979319104511250842225962615268626156526533982025184667673924310282662773994755873329843255689002121628332369782537375329870911685884198312194690961651735342112487171875077760406668112926304371632193722374777347631049410318388339016479615356597503346753977109374262622120443436392036793058617714387005795860035815096129463688745396541558266553495545270399808967057832074169435574403346110744176335045592423284249637554902549185825439874788150170572848652338704149876243990576076682362797064421486498299969944250747404750674330370026179433834340304930348665605736937623424155711032077976932947076142221434857837307239928714552356597600148874478160137351935553817591930348640601075233927165184691063097495856388376118479583951271212379594217554662087830138581725552825832885435217978853701528569270387863140390144203747842500767850015022217471842515902224305526718568480555892368675451444642546734817238970322787318886575076436188114584526720868853249707743326215742085473324968116098057743781597718070479228766875675560396306372768367623996254908376504202366578808016461460014402900629403844880877849471836430950903694487691522411985585684733232270092943842584658920327399124151599557256478368317722544073227523859795923780685459640072668356198765192542740780830239280954097908894790943314438363798231062615473147383838344989635876650621382643849216181935016854881490638084497218223806424310294038140266835388276602304617867996505652104569289273397030355359867826183212459645251613505026654146048716473258296028627436699854275234050495885289447709966921052044959859087096991379551080078003357773132027082315495907280302737249779510767072951149873253530159724105722490134267801903018700171620676313564953402165819186098941822438498040970880061378741071666709575539502622026202695053802518134173375049761511969000657876376745796200761806588377385177583751750962342654559039918256276662076482231678128004443247834823590062843904688095225391217582028403597366539505479174133063252016647904630092146731411653620867499295421205331945679370347227804585237489535805768164040525396)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [290167877601823504884574104,83315585216069166786009307644377362453512972150701,93912765660614807544000399397798269212232397367218,93912765421052697756002251253019506161188045334509,15603934670570495901734232467814931744583896903329116914321410014057880621182759217151]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 929060136722976025139343199393643414630216722705489426970845659173828718330264901266932989705493517178908018500477594057282324025049429682240783003560952904857748821764200461140521275902705936489892048918896630357713584641241979581834580319917307483710827287155544032810870941379099390970968624786090296780457968765665259376722908624527499729535052682032698410139347701215594643255249076199975516987237607227336943204603727198805682230118664923658056031032328424329259231411538275768173282066927984536020963627813644808126947755580026812273984658671374809293642009519913649789646556404774606779803544967945963595703605910492108592856967858453414376775994008100787143752188343906684740340656003074776812506483006322870039384805713704083045092908255372950138718237038075392460374431347279287296477626872851652153339319112979239365061250486617149505498547182765458025339832391856606205210345226218404536638114540886487539704864261868323507917085388102196651708784249672550809740117063123249351872219801669738617398606328520855942493854460257456923630707328979262499869761940806889412030339183258419977357125085828576136989828137714200915303405736973503682952520662257074759143711690052051439612042260409143832688649210416898609450642296971110966135637414436848863106092796859843450989748415886009636718942974008506896475876274835733785761573133364701721220442896784341709075012240531230371533421051364043559297189798836041084672763380694417597364509060096972339037591781427430048448830365745145038575251344797035748614005673227112522040011841764733946977278440417769498806268574905551243766146154256966701324101069434486777942455644068761489485891775063095493932325389444168741625247350866560928344850670324428611830418790086750922075391045730996571892502377360533149233798784218211837962074701213268032482270484878910743284649985481190053909098141113476435116500688395430634513397719069178686502589426214783585126842524909850754526306340865363680955594526027543163599418610464673681981551066520041096059310241146707952365208637686119654880045120835823369123540537481094014749519880498649046526022220848733751670689448309496715290593803512531759167376698624841467387876129265925989006987861260837811059715551725911652598968307780741882601103940964532063273067334471359461933799694215647057255830043404071684779359560610256420133503604053713805325368471561719726986576247164721705827743057508828728880242561919709875096474327065604394768702783847738280617086714287612829526010156314389793393126187008578973899409912452134457740608847542917847903466935568204363657914344599422995896367138239873612635682127489211476884566828625529996245196502951162137003050189037398861742534476157448004068328870201418622460071300313010120597576695584353443565440513791248932)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [307094019776269566512965657,11463960622687096894043243561159607671732840596,307100808394204299137099925,116070898748993955215157399,150905753736704127701821282953430936052896224913566,291385954105731089848117409,23041411559657060924858603296434338,2832519253416520878227651766436,10304583255039596262148463978653861,84416119580945347859700568580132841639,5709682301697571530745411503067556399972755625,696982702843971547809843369277776825297068,10304702097283367658654853757708462,25962128096456822802563097896200367,85080734143406172115689785660422924466,1274166735155585137285527123814519420496051,46773717464511158394721261399979636542615818283196,85078462147038648756967722251363068101,227305653569578170133162182,473913974660849086315440327,18498547963760391418614599689316553,24502240263407307255064124298733771,25962752060549764262578407898851532,225993748123297664182642430146966759629,5709682299035464655925693369731698959655413980,10304424798714567805537474441619677,66505818245925492641811252633911912332411718871263,483584496656866072398342368,10304702097283367658654854294579425,1693330138695022187753662765638481763608812,10437973916992971034196563552025223313791133934,66504034169972064027454395122262738539456351906031,3842681952546502449131768654064,94229997809,2525699947904559663630645045490,10304702164991035156725125017741555,85080896392756504340539633194451151104,85080895838114635599865763428180502786,305895130102515090966096132,302264220266753909519624453,66504034169972064027454395122262738539460646873350,3050387024349290323488914843911,459410260377623521054337289,1862070986719092325310701676810,7133802972878186763,11463960622687096894043242823091457638911977751,224883374315408254658488600,2228539928253725423486414694689,1372143466029842972686462720531231867283746,85075865770817532749033080858889464100,232140616924377193212979493,2179001770811017847712174942502,91354602577429544268510364347250232792319018674471,2347411190672011276258861394217,11463628500450274033032324769332631750778825004,2387020430027470696815352228141,291384329783294536016406831,3367314186239072009213235210544,19229903343511213503241068321843505,2179001772729515266772325411122,2337458099824367543776212199731,20446986576275352302791552784410933,2693850619857224027070871644471,2505855422015125207673240856888,38872900269644869114777988401392019902167317950104411963134301495699319101,291385953727318742602656063,14318385222719015124043525628106607448959494505,15254085523202804328945271813220762,203120790380200595991832988,93910044675688644878600804511406081105488143198629,3723878398533872686337485449639,1916655063575693999298098441904903649044905,914749455099658364286264472475621459634602,10304583310648117730904779124877740,139579116047406914187329197901857014482057622170029,3109815400085126236027799644591,374793864827864733374982577,268405146651481248755067315,45749042318667342391733,2822581878899608025295053924790,3783299521305122741461758978488,93912765682422122448495921281691536322136756201913,19148912316906225125729595191339458,295010370147117773816506820,93912765660614807138332391820917489291012357761478,20528185551422597879685731048499657,20852822954572890558061327271864778,10527193208743018388245039242128516786049788366,27941639601755603736573695268865034869360226655011923469832300890961488342,11463960622687096894043243561159607671732840919,228896917698635695484792459993596565845936909583678539206457883686816107997661,1882545099559510777615861791900297499114848745065607999692738920557166976107293183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17234671498394269087326032759011773078836502559448111860868847391484345820059896777893416001047221938705450252568171236405349079506700006954727965965408409126650257198010821900502446245686869622633771588057667333987872394019822888036667995151686139828513697827185675911850449323792777487440107381953482294458039475075317446593427727979926748637160474193834970926549013520338596242887724718201980786315753558054038845969727210199215731237045886531588818477674097648133897758769493878572886575134493080302202164115872702213266272451914456942839830908293189552170705170956079615640690065955539290666449179163960736802408713578938484135066424196668072389315083185165364977771187242895079101612902016677276872807948540387641055332385617551832781820024047007991083675485066007722267470427590601724487588884321068102230979944783145914362874079710323044297988163929543992956265279116571792512629945662854427833648134570313145025124793285651726267843512487828845818627392655379308592496322222686543727848483497461832096212888645578822330683100822892295386293396560532163030457673731087835999891764843113980665134948458113599931134370442262521388982153548251960920044148202668265000511844809159226516831476281464135808680176576836375732630556804340407742577970473392423384219855344216402510155192600200714847983460225139758275808074028889590775906376735857893139750804943330362844134855137207639761986364553973594063120279727607727863746422179942745765691281812475875956477190276304333075912148856105214238251747964568604198863736445939674951020854065134985357893151466601667412157796197731137091632949120701859452827184324033154780637327446611534003477787444441794887310051027139313132916644385038323887765291410247362165265687693167413682499644445720862569247957944003147494685316335317059272516349824108884627199292013656236680646387841690590541797449950182646174678994953944021872482834031477824870455503111335481796253284324563888953900922905325341473717820275459467776620341555100668572521895211686456171904652178384539313819622494310105662872871268227164753296475641274878177594202921954327072183809193315044165872443405972854789725930906682386082940914200040951580401633044095426923588246952349317940119658702979041420142674760210103721356581524573117042784102468248646738876770622734501940770824931647865724703628881860670538026935397571849818669136065953425451313840739338134776361779042109824429459483054863882622798262965767519039903095640701298836226127872654354223578506462298933644864455984509307029311569666522819490275104109669482993554613076413147945603321503694505985084613245372533764637430647059516196115919795660646417091150017442257711264705643665941097270909255676189895925947615444078724550146636954102593786789414755613832273123086964687891716176444659528314742820093999561244452569325388952539872362310865003416253273685720347946849808209118240454870985749313418132395816185490302951158020886827941447079250370157104994041212880482063475103742102938227761327809226119025691757992037876682934421929902576896075215065139045051270891521504707132376062540510919816203199249357215032496369866126641786737721608058717609329)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [257529536695491077269891642,11463960651930518449503465798451841942926142011,1109328481019049873395005073980,10705577402893279851324724840953579966085474877,299841940742315233133210174,914746799889189085788320324952079732976191,914746799240092536797842239712468429580864,3892286588954501474704605456961,3971514751468765812298149407299,4011128832725897981094921382468,4040839403409636916887861602886,3921997159638240410497545677383,3971514761209655621493510646344,3852672517438259115103194720841,3892286598695391283899966696010,4050742913983030149891693357643,3931900670211633643501377432140,4119665323395141866926994967670210981923143610673255361101,61388466163518331534287956031316964422524315314766,14317993181539352728488050726635329410818058831,117293000143173036007795390736507029612106801687120,10225313145530185088350671089631660221757669095337778948689,61388644585836735936119379333132408897312267643474,33102556415704730955210029360491091,18243686595566799392792119281109381603924322900,61388733837823510241228125707876979307671086901845,914749458669699214114196137807873013066326,18243686595566799798841288312948624033281419864,7493709248476358829866716668184087433570363993,502894314320985675898584382754634147465663934210648666,61388778417507253928872247769131684965760706488923,4119722197000607715013058807292499498480263718474851953244,7601680779201382119235968656355652260200352476768120220254,111664239264854285348731183386030516831,7493747365418365958108243133401278918401665633,13630888582133171227764627208383074,914749459643373729428114477731924622387811,3921997162146781427337320999524,516750703967607344514404907176793568710869348470327763769711798886,4119731183408131160258385900820063933878846633236068772455,268409573870058940658461289,56377825827973983316586,1802649865276115912289163094635,1388477019642038126293460754970577458178670,61387797015943117941497542820394228473341380012655,2109703727635435256167126379123,25962752079892577376419072032877172,2047298245254923034478868029059151326521975,232141209399938568733502073,253898125888145605391393394132514777723,85080896194647411690709293932947188348,2179001770811053883106263673469,643803781651498107510304057985,28337477783843713493635,2763285273126234663996604164740,914736162332823633718355477418294997297797,62272968925252943614819442668190022752459813386657935491476106,2416724952245188803124070230667,77467705164554202504349862003673068281353301142158,111663265045577650314176588846922345104,92813650838740106709003083622224655220024143784596,4040782583748739252703300102806,32210130306090624194549959415245464,162184315222353895374032518914072783513,914749455099658364286264526518816988080794,61385120676043555341656130776508162771228368710321,61871234432159916884634777532327064997763187713760936155359935,1682441102953482770619957652218176937110215,22067737062483081221959263700822729,3070215825937757376390993783499,26861594019615182006989,29856974723800339790458168908753614,274490611761449387114373338842778413778,1017734208349350511941552503373588402169571861363632853,6302295194155214108899374267501436119165897936198863170262,927939547840931902482632218132284718570911754818300631,26861197702846362594009,85080734143412214383964900943617305307,45939749326537067706881581883527125617629666189423958963029536263687580394,87698216625868529090059277027529936831159869582071,2525669716493504679048043244321,93181167163172025679492794002769789605712487525158,3437700944369070552548283716200526241097832369823308656115129446050632,66504034169972064027434583245783284004163481971529,11240523037834154875575204836024397541038893900,31436620943808122170190,302264663042668083249228623,1388511579569879016504142080898358807112530,93910044675688644878600733184192373988812601437011,11240882380004877107757844821721925016314194772,6302385009279421833554639444181530133315240186955007535975,85080734143412216745436372754591624043,7493731031864753753066833037564560264401202038,5709671416650001301315939864410575332089277303,3356901745139926126450383338339748950109151389436174840490678157585279,165508034338052760244997070594711497601,89893234744565844525519845921543145264828691688328,10142324030199653918863712181595024,10527225892466241753039690533252893543773776789,1388479678179248472268156333444547392842647,5709671416650001251754816520731340123865099160,914734833104827846384630898353179348577183,2264846167926652367465461766611877794342971205785112936461840800754597,1388511578434014550217449525361706358025127,276470479703985138343615650319552521076200728399004721680285969351,20689909974073507089612619948698574,28383418766171364021019111893368793260667532982412235736166301344551676911,7493627568746462915912566387211233560430259184,92085308751007909539896857714524009625220287343603,25803887568951196134275566576572959966238595693788556508191769124801243458790977481727]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7598244973511433445015877628210772567034199156776833646162842041015734025292317055865782978003540757103100694697103281750843681686873468202090749040741316473777771096131192356903551601894334234469266735468930520476559367692719658417595640125684062812025699190796157841731878752880553738435046823437962832862443189930557068246929033435082549762705812169154518995945634726469101972058148244113008595176515201417260718725085024550910001416843387697434128060541790457796882931845553848785562138093998877894196275658871526963987902227594603020215395627158956958840539250777421892103251048689687442272419022302773359584918937700318546670082883769422835231259063083198017568849401485072686730579566725454038152516192817310249852905543830722679877989755987389321800984153444310580447611758798586231545337296966613784742947992592658277523422953093558930996725387661333032231255306391345570806994545125640596783316686686178767971080932504633177749618922545810960969590789272593607268313315727675786422388609812952055020228671977662009277184546196279477523603096965660222072412561697377795421805356615680439618537722287991873065561811894694623549190672057992734906235944266640726399747810498526480007223334571457484232953743261506718668571037785089799252147198326413397482263328805152036891374660124425345625418245583507036901537356283411229355322479255198456167088769332503465382478027597853277574735484854634494549740288708500154293868040891631468484647905555529814038016009076628001434846703547159110879588000204205230472773749880463207505988959956035301002936855178932885495497173565754925704760536887864084580987821103988829125907770470236409618276883727238530908241218003930363459557045974171201133686291926998433761435105871489997408712895565866989481179143393324885178583060661563766917166025859339931716416553896866032049716717508154884801406884524432857936247280684898324374577372726356251959693719354386014997129388997490284084871977187174885718245621796510750191027097360249733121372985347537461072409469918540808771784312527999273196295598479911407889383795693346389712114920582597321338614437874185278080087364993687736211863073732838810913920915698432477564290211495229511383386482697013614289376625377712424266773734601196686532962885616280512440478456067218369602913199035906354630053370512735264121354692445101010631818867363166885239236831529122639768272857654168294822643810860393384416584203408427641694937777223507690007707102593618628347558378227873448513679322920114011078866379953155823206519918133865174541424631620982071872835694158944621642874655945061252032126416648659353648900709208875283240812493539818772721152576031265369352388724141648106172399449632400580363661354096520684816108654417626740951621445776542018097724699280069152301787964490189105484693330906930510473233196248864631809045680475484307438175575547834008533557826345406401816195456855023580355120837476531300990056265017537451928738687926249560649332273030128749370322877925541134529409694929250424790904346036061930902347326509814139596217370978131808321052319261122556372018411985085112715976776496298737177778999591047007449795838701553366340580067525236170772779176488154738518905846705435561918461847739196082000714794710076637)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [310731571484855542249893126,20852842771282268052897047068257544,1733325223961614385396864789833,33102556415706206766835301604404635,696981374102753636903678039636835883822493,85080733578840224238141605506566139296,1388479678179109816937798620669010781679010,1901687487893935094991488363939,769334107221220692549537688982033423728711633613368795,61388644613059327155904885710241736028193162472947,7761574109122410339476036085858561675557088759,25962752060549764262578406019608056,2228560484125450226187356777978,33059303885337755954685,3763492480381246578311063055871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 64976219724949595972859100632509264384489013463160795718127764979463610631798396829994658070287105627806452697551144057177585488620970743302934423357089596488218590222577161111467116107626529522331214169817635234234253961748451502455692756987007936377280063263277875913307566778957490961371459223513795923520010729999690986627229591899532994525636830612730061100933487096217519258194636346249437582479874769586858001019955904395447052682299588694859002925647285399341439743903228539625419026530006957835036171728222105249121261261208462106698755682519027983836234489014783913781829447336626035115175242315393236000405277132670891650275511859511330162259689274004221819670726242067398207841458270042165176694830877729465778867287785117251083241082053133066490529093267604276716142994779970316049703232313333340861510169649506621057906549961487937882979022594425128442723401130139480701325617223953989502283006694159936155189466924780007264587502736693973678795987462532474033380353249940024139039585565662384440323179336769811706319941894196819628862842742576975202901269668803476884856744107985031457136106315814664022308473849382302633755853023391638649726229950604946950411802672144754483303035294036089895170265338843481539148013247679931018698358233732901589931080845561270868852634121159113585929887710520201134135053059618568575299589563637755329270293323911647643994424155906616303670900271677312590165270872328073796381111579979704273721971941741678651406053635405747731074210099858972331337988651183254920597100044942877502629319549598052634476391989504788296223107600352460947113402556097261442202275033680170691107860377272988309520464935239059729747808312257941056103610458226090055269648603544126024499824384684230562490795874830877320411634287284266101588589727805274067427401526779828346211817131887647307652083186434376880784956581065563109753105311018600838221985692770805431264892174234692198360870380597444274090735897112253919619680024683128239183036881840898624649075066670028243164163793130155725253111476112838304577081773498264157106872691926315871542116257877014681958252370771418682570406740036432595716638745834602322577942027503026888667107061855655646973204870848118826877727913438634764423641454741166102383228672108324812875770053554408824529549191299609204660867596040976417713608912822827943139433059924244358212569008017427311639436105838417451641244311966345976722982242647302647717860064254319003130223629435452235407087962407831229558622743914472594376791863937309249358973245398420904798361909563628187043317394230024094103097363265721098987390633178311483269383210644245910194004857146543433774391380886879121793603563315841737272900586322024754855748622394413317271984133497635945047772276574015479318333070984495885307891750434120191879064038203675446238685273162386874187949928603583790813203450801875477778407342628376354614945539089)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3931900673015845035858402094593,1034570063735885040519894489866705799753222,15578604076861231037670026576211465,1274166735155585137285379549861929744084524,1901701995003986619152696618541,38570755512781084433337799149548479161887458489184715850133051,2248670961509874850176664857702510758211140,2466271568626570575577859894853,1034583358044182896129036898903944974315078,227301225972632122722790985,30830530399284500387288126004833866,10437957562169925787045342418471629687685918284,86239034538306042038014659607310136911999851048525,11062182414451612461508530449647300686847946325,226094661426368320423243351,85080896343200216404954926918962818664,544818222705777280502483456515973279256896553258069669,6081487124378552767246423487179036873940739319924736143026,696981372966463282975253967034955984940723,92813472389195790775952939681120014829798749777592,4119731184140978319753225562275653541290585802392132071148,93912185841239645342130711892242436596550639824621,10385851615274890025139938101014254,259945322245334287285595887,30992789678531565876379096182632176,37487135018548069379828,257527470606111626542821109,1248207171085227671917806529496052273163764770525097719,3783299521305122723869572935417,139218781199998666204364634943507388860629688004352,111664239264857912126190027273554636545,5149968556888162834735050337365605376572607944381432158986396024909577,22716853391916786698027702912462602,3486222926243858164775181659918,9342814253794906134891663837504775531083794387887055351575,7552640919702045787658964781530517482934796002523858808605,502895776268746819076542077066179230188908804988677921,7552640921163235192771705385036427759156296479943573057316,3763492480381156550302202998565,2387020429880185005392179801900,33748837860482896358188916876279030563435303153070324069642029,502896873064084296795560364007159652676395892986556233,9220415127086767925684013318102978579678056257451813187402,168830130385561170621653677934900424525,930932703640336619210804996531339824992697686635523918,706453361795629490653847702720512155726826092593098581,16530282385046878007128,25475944474770040463735069931810649,3050483748007238471944920182618,37635303532075701677917,3424327932447650511606380447942825433674115602486415689863016584523623,1786190697265514718788340873934397461111907327664140601082620411569323033614036865,62071120875580360982765125133469302223879684528850893437939616,4179298585373964337709809886600252149355996376425824061904554526977968,230706169079541445457360034217856185062262130704462410950752985488819267514313,1236260128716436345514581441159290972972379443826339789,28383162567684365547646215219079057000675416151654629383302540020635938795,1715106215930280768305070483389440180629493,2588454395624731740270601966283535799381848941859335210509162895060989,42187652673967430688329894578902678974323534626137669555774307105612443647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1235462535346339482823175310883439094400883932859323234696069782298702483203425632200259231115204744942521725609975645762111474553433344761363666532238562072538772962691851246511161644974983128642440180804983690044787644585094364686720196355529065273782734143897533493713564580778980520479246552969537270785437448360409916978073015549335262656536877410987896058733520761858380233901174030094987223005822404721504773223837275847022579358423625928621885354080057827065832840448860483829898994310131876461749776416015917404763942227940494025111603043588124818050796053207071291010038343238957337046814161456464044527057194312782177392451689393292427350935377436292627726923457476590803520623019289223956228754207667397555072015745493973152246104824931447530350498334410871857364367149442799025351816922688084198443406987060215005017573597586658027672064674919378229344894591721520538021275616917943638549559867314849121414566487403575008628065450333107355464553175606181791143262130283675730813073029493231516980903397513251467838690364518029653837106714213869928329712160840585991174670202822698087295496673324457769219244542404401540601935804197646742114010984623909717809373904785102187533984999647442744619232224629426614869309817020948031251360715211972455168240511238163655120958106711686361912833445362207837093718720202090560483248137485476359974756867798181893161321790126733509079647203561580705769334700533590787939954562098363124692469588950498824433885317541453789507674515470434246134518818140484203705955577434575707702651391476025339244698295241906206728306067199024439067753608031807051744346799042782627839482461445419901057211872736211211537079591278119849989976258508294998623279445361478171194071774565827594295686300210941520366425472338084470462115774166361133502519832269091041657669819722120828315568796403878847150772288264087909984183293470465421880070814181942127975794630715786036621012939492804310417858216654604083319329122438343422666454275260947525827302681393278497573778322578074739758694104689702242065212034595407771539240392548277656348502737888871721457675588994665385541077554311726396013776754952931228149365580500226172396892969500006086532987777238332421750710726997456171873127569106571143867080888427945325000161764088284308716276819729964093815224794644788504189158171685585482348302154406521624566536233665099217587753924721318828327643314097937216668404938105738866992166968192978625687707154048037734447352566718438177172477615621585559771562246587513060567880267680898345439412604057315721584214417405926796697019975160949706363919882403944476164365154345310228019748898404288424406756559579797823931193484066951413984600989382599031077102666654947875827625320588092913640725224326974624820835014913418132304018195007134263366719409609262167430806203380633501023689453269124180801846939798354271896789632336888649422117140576423381782769733728939208313004113771013698223035635482693542630114325539287279325789146420008880736089603064637746)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [508494657050113149922198999502486075003760761379459335471397548070,2248670961509706490331322045985120718827564,396614007229133931864861274676538433132915509097149455847235694689,1125473186451626883978036085197965059662990455236407488,1225144141975929716060772577915470964076849,37767286466706346469542761172694900698869207614790518577901877,18986029094115153223004805070598477,2515714210007956893611530137980,1257898205234696014747354837383,769331549414709836448571199190915473165140486375354811,152369039439114706044654116160754972966050112680380,921953237446683983492639817489986156980167635290501565,11463960631327484514837269768442832508580803006,11463960655253588438965755480711359593627005375,11463960647278220464256260243288517231944937920,11463960651265904451611007861999938412785971649,2317695794468515452723488108994,272040041650622666780881347,305891440447448977056444868,305890112173789270858412485,308310767249662008489849286,285334092911086967051563463,305890554174958949322240456,459410260233429169751372233,425564321925098646422991306,18661936446234411703247100628447691,160191284693422927431077191344746410444,1267796893239991584389442712013,3050387023611366495348329329102,1257898213499882221279385465295,3169263123504034425896656482768,3109856503267827205044978921937,10385802025136883935279261779669458,10142413177600879592782470374502867,10385851615280202633383372511424980,10304702149267915897954249730961877,2227012523872751763698230002549306710766038,10385831787685474004658636735689175,1225164083154412857271512852874498812424666,10142413171556249846133802480873947,10304702097282629752816927794409948,10385851542738455350496855082742237,10142413177600879592720896649572830,10142413177598518121249085675254239,914762088850677948372416124251036289544672,10385831735697826784416854743265761,85080895838114635157125884663571362274,8118386015683550392172361992417848520610951651,206705258046713362281417404018794934756,83086648671663730686843616574586761701,7493731031867593646961045618871921380646138342,691528878591938620259518656872487829778919,3464723423825230713036876164324175841982929244293540369585129397694952,696982702518977619131554366400334152905193,124235132778921410630245824107710448027714759897578,927939548242356215727046945215600531051867568395661803,1125538955943208975303224281994992502348034689881813484,5575850607916872174458568039835841545949950445,25257526824106092502083730272599287635671329832374115176419349712758980522682287501823]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 43034635135275816195558847587857636903830294068325067232221121929691199884424479396617827924465336051901889564497885537990604585619803584880690808372321008288287681376961668992684661859356658387207232618967887673168043470543387752303444505165153157751651685002475587250158723961225503065228068797712176792878550549861407932239992569093564782182421303771294297019452555391457468535600572646409146552412391503549305798095193977788685931303449332492569513887122084999881150663929588627534809240700128590320962697305687040634279929936141053606069879821010833615231455452291438377531292337712311327966143928999318526020955657020770804052598340344567994389017546702817098302099554066136549140717165625941858823764721705881205463692996719252098536329270214107670769800884444838897660409998632746059566136668525725045064480736351547974408782701683868495071542291651557743124879325976147794773341678019035627759731824785340617084410648150699935029699590547843404182454939382245173112245129763208734190315788187629138849187894305449877864414352856930563310724151357907516589396094955430101751493466290255688933957735660434331653991670661499324040671112416434461584961610706672892176002093007126066546352105830663947498735278169031235841239431195792801199240012926990877768487020867536753135388961850197416289365050315986525149359460109545344369044971448854475237843686560684145135342780765460214237224231446452387293487613772252622900697142614107170942210335724393759470957591726288074194036851824671077323250265345460306454658269921412222322415659345303206778984061042438598368833823219228239863278187924099875151487837438708286363651142954095214452884065530113495065826914257775929313072648565578490012601787707522319034663738175799502646626364457991653173871159842702107710575703551421374195255473991842745324646777216120187264285999034783068100247293996294649585668600755187213384395689081457242921814640821634438105538558411682439142024082221881681685332714687845105270937342000181863743421841752153798552132387553756730205849088137521989386840460535421211304694271402310781970289851717036722371091986987769109627122806634467391795577347204425246174486637244226323699053594702552964367296990771807974697895709287086494610534177451763384228777501045227183721123670876359878350421521286745561827756052208277934401049177108254721583969717663308639024583079619830816634460769028753054161885160326484744844527407030613142359720764162864657354883425402047117842271502551354442492438256466040306971224937957427992596861873816484686557871511461062070071834833758525620664610391109662380843719115357918638694806885547970398868729713229750728106877538128545747976763342065992704846971508759781628570689345562595390738142885664364100961339531896698953350282259901504091506260168431071092072808367426396677622967852835865710853156336294444606022485515624651338979204178713737160454667787520217242323806383596789711615628637220090933478551446769231334911986594281188583280429051987767233666024110232084880557693054186513679061087308964)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [153551436710386915750326800,1399368713433871341922890144351009784476178,1257898211580556124493024375316,92085665628277264667207184566917710252632703808099,1257893374253964196285978587749,4090226434055945436083524842087,691536855745240747478556471756207105454697,61388733837794928350526412278094126524049928696427,112543119783722686014720138396286607072905763435117,1017734207724924199206368299106314017798840967974040175,302264220266747311642555076,28337477852013434417866,93912007195712624482497369231545368309801283760844,232140618851924430797681357,139587233524107021248928040063355519183711330742991,1383055099052919267855436436452613795820242,3763488853160777663870545048275,51628966287656333127898826659527444612706624368046245888144304,51629113476070829378064080119908421402656047124875022018294706,1904778990717532794454906533559179732465088310191735377250732132287769075138737106,1388507593265283681690808335955630230877140,5068889625501257665864499025051300569525736343539222977516683691570137,15603949491957586940408399726834404543978817707461739339453934440603155868558122300407,232515309951520492881265587879389610407368525352712887481759365103546929001471]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 36907507027345744607719846351879502031024543291617102297649658592106651117149081391520202878778683281996002237433096608816739453091247301566681564078041606074200313993924824316711764955208226385435482198476792878880787369180159275597477027710476147443406657761005310079849901956864546315610921292680776236799106934199836722905982659908546320988309614901645532608952082408768715848467220836227853124501680649047435072825538457108401327091707025739336336075073450474830679565117339373002563668870953643499023622815833405714039387559966045359093393446658511161168903863943285435840411985683005512245712071323727560680032275806147398271980481078075239182249628042236573797036434606752098909574148664841231202300878193602797037578662348211044207009167594765181248185896681159372560813839532552988558665410456696685702758126661620284515460559094650121055057931692938593499230140010890314316209496260038983007372747804468908270669277416922474389916022494913992722082108373213826955269088369174861767013690156515929223454062005165560578052755381866903578300701612274086440445526158945771241334753738169307367863828278501915051749006216403058428684926864520233514673216444612682077034959094295218827332364727869095988069211744562651347673765659493433991586062765069016751897612047843596638596224926936079748724187703296631088321128726936860859448567108863415393806195920435613324717586820900652867071736891095981686840546903325291895090205897021322818206841389669979346502750311353419925808396489704315796987391408446352539241932877903150569941204828793953950927440439235350580184347795685321829367859928081417627742168452659913660877786878845849378493291944248544239323386760407095143433270466071117667997591814566384839311777626256989241136898476178160422582474346401209221051474590974115463855002476112279106236617163656646894910938312517559085595255580022369085857345777540841745342713578074384107806372251810206052263956890731178551015701639294532767234611380442558930883542397891826697015545371816102832477572546607631024775815380054235563908920676213152998516409332369227831668483802390283453642359624538718710135008984439311600050397451166480578537767166808729747450454979008492275667049025941704589782180569510873043553934428747479808628045647510052082462634394175428333556143427623005402821418253812245427776775114397780643389168789502145120923501064374449963018226996837499953884312847700949605691474681094657312561233171355930182967942094949039259838871731352416802041429632159501298127766720665563064229991428598882928419250922687406107649633586231987095960047363612088465215367603062104221131478695312196523098664230130372017788677885007247674450300322889900973656506766400161992963366155097800567140907344461698723355071803980237266616547200000390676597520399041054539138661075394010082180272703765789248387012778918111309908913548008444757914159945)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [307090920453117391762633757,29856974723800339790458168640320549,61388109313499483281547761814523914308360536798246,1023686345798903406122145866152624929387563,2347400303698572666690702324780,298637885547795384210633811,2047303561842684755108614097231221586867312,682521272751699896440370344473285955783727912697246841,2525669720921750189604904678797,2069041751049788192112703148231955274675600,422942885184675565839722323175766160431727954827438002702426322344,6253237374260606090451257933643194083209121374180465980871,290166991725762402598532596,93910044675688645284357977633878246133596798858742,2387034943335700362086883538424,33060024428309432415738,307102579389785554630391293,307095495659910649205143039]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1761364480996098651549654832211102799037778520650735049696529998370819402934812788437108927171325625467582944576322137746477586134468200367891360222785228548186981426793975776373891344711749966715190194733396569065879258082074349448778327048438462700179579509332470995820467692349386278207418988888089573898912533572566971029472684125276017743937890988330556211707605627333092825972914804974265999820413011676889852032376364121685511504145482994246546929312518989084645791983418622654711983595469912129897800433591460890896767923760977545174325881257570595634091384884121976830519449021144531328178530346677078062903150115436092089721052326971243871801546586798830810218081394868248445974034357602575738643563287505452669778181821486471488349488334858466428457581399407905575920805349128615532177057649362886242284893920602800442547530660104433797873605295312281956130167075190735203289005857411414061525424193477734530802266201841953455786074428559214160635156674367864617209170915098680627983427437584803979816016088085302445846563908973687067483798567032586101897490293142254802857994766761661526933152331691761044375212775954168749908837441344077249371013198370607707748652268510845280386330410151730623630815034779668071741007389222925110006331334680244954163984528263942260373276006425303357911489531922763338713847458821721179956493518272123070964314243123020905759416785494909695280484213069024244484412753410883883751696505534517269479769792879111685689454215089813542837243477772178708952162842190936187892816012746854827740567377484791299148084237878711822720782737693360146386228129827462335915313411432419867715613737334477574384617193718937453907988686589234960718201575192681178441036869623771035831657336924480554970533427434269878402127941374441305244528018606792754515906203717083040502909705803795209514930919667533627271592317151539195198722692961030699331985787310397454172309904930768332607676913650264282234049332154461527449922239332586566695155289137877894633369279062809193751519362365799598686429289031620832698241316304140700929770319129179068020732821208909416411229919709165348229119154132291085922325029542893389662311453148068371245957094579485265941158330552852070087412727516875001368790795632273733709997227469662350405926033882308338981506351379244299660984812431732271314911966962704912832087952645142723703883359922505499708353311825861917237718819803521312021346125875855364574987134417970655699199136359047736096766389225364840385809964228439435690618744220993112274187376682331905577368080848461146903738823558440825021848662579765168713440505967409039751522988359188201652429989235314089855227880602632677423630516111281040407132750227153209308410358422214417499573208926733817905510438381055112857488435046781230612552001091683871563707626926075190358072034385244716722614792822353735348873309613054776331002857982929775103422774075293500295397297097435958378190750592321843037603166)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [18986355933256738845934364793255444,93912810022539771584930464517403183650815499056966,93910044697468046563250821595853412940539009185607,769331547452189812469373059799317806042957684820686739,286548627387671304760997780,28383418766168952731220326092437229457238727867243356047025203489575024558,232516966613362235276400761675659466459698063347494428987718114123083131664336,1388479676962115712236499833886706513491922,51627593042941652239811072157761914379263429889266244868388845,230706058678576299525742996448702342504048051230384758653407076061195785222138,20762798784881210762495459754101640240539657398714367423891611362448390143]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 45019143637969964366840394970398967677134955905719051893309314181499775261250430655430337040936891485257777948191646042685435159484051909852451151938315814099765720656710478371520871938303109777721800000475760960111285344619886193984134438208034002439698805658658889701586755008215503370837727600361530113247241354261757288929142709500591515832269035275997293350188540647492104323655986053764768528624576286425694879684633561850438193707529585676479201941804488065950178083235335055320018533576829831153717792214533783223080458846034335184010922356330619562929991653757845671150452837860718444059940431615804941062458445730018063048295641935282755404196344553433751218449050560191758060299146070126096681749853981393659782644874313003454763022745972853392886352268022787742269508460240360639264894513677174151314195967632195582267959901215801994454280122986032652180837452722478496816004495349389383180587610106559495126151276769958096519485649667647433577232154977924651918650469438712821543150373035116799578662668758749995643538261746114048529615943685174729376009814100071959616620419612163753527799113473184308207662160151214729985306067846732773368720834874410874999427770027504451517119479288310567025714718930334391507067132282259107255810181127798943943049590233704849818736057015623183119238819158268174084022007924875335539921123330119216255578606785941833774274599227720769497898875773497878607032657291973221837629086387128381916276151128016529300357141278757767458024806695864566543850835793067865819381162164468275850551968288600122317388902196411863850070686231305287076585150579975669050889758592085844683378374993685423094195212610000247209397891530516729655571677193618306307747659471804072480041596957955798161144428624394014944743957255134421630040730372523983681133174588222847191771645895378091824153968395417134195415594247871621632338191985001296201275941798056154558033904842304964708927643200342296384016708296357567570080839510984315753922256945273271811660877193382484946139468750041115198216018333717652778101243609632944696924926850610158577704901018383336420304580706836555769503881538152262213007144946531011649238124904506263140510013779944139516929578581948966117822943523445454842341046078338516694782587344957605902407585565717967224877577152673964678430797204333634830935972499800440047910625789083532909790064019563372763428803655382568670844051167353497553480548975891445710219993239216192701632190346305741551372505919599894698508542679907260039519018705282012424488526680496790790843052641834296002668924087010562664628501416030625510989048273184210290465071936363325696544464665842572787317010071080088525766184503136992000590997500274209460266299812476108115447967364439409651323939185696004906473535553039293297579814769000219626218486095095198861933052733573593687456470836730782077102)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [7493665687683042392767060768374501249753757769,10385792121617012428144619381635149,137394891865125884497274740730019851660523482167375,2248670961509864946656350574660313175963735,61388466163518331534268147781762578723496754624600,1399368713433871347969144249467208222390401,502896872796219424185483762522786539464569181001955458,10385851604394557576544077440923779,3723878398533872721526152509573,991013915901493646626209377577836809959559,295011107998866309462505608,286547594045645037872887945,2178967920445292723934438013067,19797820712312900958214788008032396,70455412472758985807693058785398700177,147561671156641343425593460808686712980,37488107835667181910172,290170534005254212493260957,24340010752750362258767647353649311,2476164204180790063687216740512,2416730996874286876269943765154,61387797015938465480965807025547766553805410416803,29856974723800339592255804840261799,3783299521305122776650426038441,2525627403647438611418224441514,11240925948112031260116060009335608656128129200,308310177638429583765125298,763336834181807001446105216147365904166186352207214795,9902565450839485317477818122899454145363982543,20447115340175244891023092877506768,308303683483742931675691219,66505818245925492641811271976725026166480661919957,168827047380021262749158692696104548567,307104350853815922052741337,4129919095638926508367939778778,61388733837794928350526412278094108505253372704987,4708371117204463846159390959937908427590236093144280348894,4119731183410049198585318980225650814966278724356340398313,914736162332823633718355477424892067068164,4119731183410049220371365831140421971859676442351187998983,315973436966002430290967876755094415262837648470220440482348284169,10304662521888474695974738365692171,315973436966002424444916715049389455320990853065848836060565747981,46773717306586240691852218624334817233959721384218,1377587983900538384901247160561378958522652,1388477019642008415732517905843979879201056,42187706593860764989585520399150633371320268812986396763564809915843983658,18421635229617928817938947511187146009670990123,92812847717877756511429448094774835672640155564339,11330156172763642266902654028951571598155200828,11330156148837457094285046129665929024265009473,760322848504887253765766432029387280296267342861842760,307100218206544118195173706,5149866564128759205556052216801332949319764334780395577876819047332180,628645820816498926459479030371256463540010294772997507065041402197,76738991254134389039796247067680256345210323833075318873897306,3464767862090936524077840281265853295613253446430302931352621705083258,159522451270877559711553008907161188854,28162522443151653964047753569392300775183932176291880103768021141344762360,232516966694242075277852666093152459334082453666422312918444873868344072354303]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 195668202555992554647619673162112994488465694553927461375276663758664779156293629349539850052666460109662950909290254224359157292124296629910860451647200004342680722434300169603662385010875760025040601386124840383016575503590348499472189353460357690290983689906542972846937692340241647623118916700477034106605832583095741817007543407281531808667392441064325903735004620291994038154844599525735843195573289573737432576502065401566987899472267987055594906181007080695452662218267217685681141064464115083056417612131712319381200943072902602146891336355180287344809268860370615878230412283697956651008226523577189807001797367165142638026523854855108277256797161389104835319027924867674838443908339372761728229399070606604200251262987417735716853770376520892678777079006043281406705439289925374747463163522107298605623461055823435020079615347696959435612741176291496830667465348704850722977146324637975698979152134848373448650929138179176512613294114617199749115985988972603440097479287805119478478997221105294032974304961094418545424539319395178582214278152471666746760929508692565348826336216202422295247443065776352467321289505657155960488184993886843171776020394356271169630347220116607779403282860670632473360861803600738599512591365826719330380150120354033920275865163723843540277239147636915967520571141975085697859046287035737574434773770009851276312915248479329955040087118065344778092750135086136334927365282571225895588702901541460968423317146963893815787334245986144351298839132465976066853902735362035732018603122246827757496992984004871838920438924562610448419750474702680389319017913825373679904797205270416699368268973386616803022469355225990433848354161464624895008919230612262441330211785397683683810863636964307022192220142986851456317234011699143524759418194128106606259588733373077344289014530401671911512238999066945387931061402823423050965316114133374420316516265214677068510132877104737028396136248170803177323727802542165042612683199110539234146920742350283103790829367896383215060900872455434483616801796579758122896459053709103395073795910026462831866285633930955322607059752866048557280687679710385524569603697547772644105598622627422985745898307460321654002572274569109971836335331954325899046941260119281038283409810117807212052002636795117452167709645958874202889137070804762684925761155937471036844094776415924084265373426120355527670618926756138157017963081293416677722720458813726349474965237977107582100532121909519372130592927248203297708328976179740755830824982273049607812966360211797220164383497668444735445696924149382271068981192138030153111280641549904922495984003121048389693560604296032523953586007326819712872459670951157925034235330160454981276822561304929326509686127704645228450359077579436032824626131083667536372805474709790520716269475606658486917608943420950939269538865365794300165637751597606209059169167321862251173212846283575953375114286417787233041120804823487689375216978272571639749241484262169631626635395399727688354678418972734226997151071433156048062538591404873052804005449794438373652777934762)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [296214868225642584234441499,308313423580819617781562141,93910044675688644878620651459573274358135125195592,11463628500450274033034747492623664327119092553,679631953149850234377830021009983379734611847773026351803129412432,166173297392874088971662289904080108371,25152703707364657795374641096375126,37192095226146978184028,29856974723799454148540266781784926,2387034944959824495108957682527,299844891680778949317245792,299846662568260596524956526,19797890041791246993900453969017711,7493540445160713680594480529688125082985184112,28558900509164714061609924083759986,2971186667128732985183248464756,74445287366444833145047757908405861237,1822467786679834455706182007674,295009337021345648611605371,3723878399419406447471489760124,2505885652245102110209297267581,37634745028551598259071,5709671415984737790900041144030294450558188425,383169562539985425053913739992918777233044778777983894,23204007592447390921342438517291928,61388778439285325411802407119399196413823853738906,2476169045935141087302552042396,631607277945756658586032111525663819479966,1361286998889536086218461504771320827886507,22716853397962448867816571974892462,75530207811356683750592933559209925614718448109980023049632703,1312278360413147986811328336872159623527363,5709682267798363366064926684111179056516447172,5149929064778787125782730039275872383311898247796175601078245649431501,286547593451163282742459342,33751197348352005741411744967605200,502895776670176563544843740024484532113797711155903459,2179031993956508213439394659300,18199477110457405267081297765240812915431586790,151991253612611979757634137207243592618062736631184446146990400750677603335167]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2823935675693651182475039174443084476793497286487602642575534190119474984349177925098253968029104971546769919224130760034695573842395361185926264420011332745935990477586553013756734065710025754524782497306156663562559279059240249248674371410496116782187046660525195172623955518827455415366911705998530994467501657058033057359057929840091097011816035718340074701632828745633224872315549762855958711838977214589815989059860596533784307523613333819062415308649246909079381511627628847155018737685905498021815639288817170373256235181102635283739598252088499234977937481587674403523631114154829312220768604508630185160899952029595108211773341181694471901216374960304419020019228028146255685737567216058278596286074111715935218690324377598121499767172741056711333225783224861191416271461933703892534192076692965833645573605657208957921836281271958060785189732813161766915325919357705896022548995067142630090780102796626177005349279300661078372706070616046835628586498450467650006118620846702742190331305048224515730129496535856736167915772973455637637425605178511814568979686798424147182389478955680247737528317721513767120189942130240090355578852861056004335545923145910221974249232344684075629771605584633826841766609938175160934822576437777663922891473842645957655527398607789272886681290657303288780561767926076997060993041981563089210677992157071490619680824835369039968207915364390737223731044164811063142603731300369392938557510066091274582890586015043714365804862665757463585665617121098252371187930956797053952023300853830976128939377889094955496855292372452409750320411828080877517471955551950361898935289675913871836947355781334619796136843210770855314274136552488357205984987927349285117331145466761709186228400218519048488291366640715512445384198273022674291976812153076760191940905005946654837150071626456605811600359417923877856685306865231005682507351948074904574023550558185523902793849161517968814496081187744883070175408315030515683054691173776187276759191947656768050551808178232253707607500955167210991516754750269455046530576450475223446580007114636939796814660010211971830900615268755942629098424922087725002223056349421169608573365493387084605586751712778052224043960251738625397965378364308128352314689340868098171431206565007812345643194992463972316263442929915105950824515609310267621087108209807766638522878832865623046173551191650877933178468846791726368607442039506987613927573181424009846813596187435359697205210771120039935105189086742820020662843800684538591731361145790681802733886398948534214302242597814129905926801759371437983188444205200952815133732198348262176027643736397259148865305417817389961873794351930354812331853572422454914948125128769724392882821160120016385791829063292492384614684913557811825654825898611121118241855294481255861492877818567394184649624558073190840743493330653710362549775827344730096009157174742378624093348463074185196136587441050093153454114351098167510572367975700747377680962353394304617783178538152588619640491705344423047129057)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [33832327020622881016240913838128131,11463960647278220464256259505220367199124077574,11463960622687096894043242823091457638911982599,25962682755250377431154673724079112,1361286998889377628683178810733422567504905,212686865177167964631703080961911340042,1399368713433871341923186949563257407683595,228514579263063391565265932,19148456733208446805330909457562639,19148456740462296943034234454686736,15254115247063554687426646894722065,37192960029470448073746,30107680711777067645971,291377246269623190708042772,284125167019403718386007061,305886126866304838099287062,203122709346136952289901592,226094956790470441883155481,11463960655253588438965754742643209560806145050,203122709418212138513873947,11463960651265904451611007123931788379965111324,155537525879447792523003648965841533982,475132640253235043298851875,489639750088610593395325989,494475453367069110094150694,479968343531693559997676583,160191284693422927430986851070824954920,35421856179289668893737,10527225900441528548588333299004547027050970154,2357321966164777686268879584303,63079919917920818422168567770604683680526043514444307100744754,92085665628277264667058544716592757124176401972275,19148446835732761494272061688003637,19554471353113633391394306200452150,1361289658724949386543664060542956726402105,2347411190671921175649215331386,13630769658883990516867259380677691,3931900672130203148748774358076,479968343874004520978758718,18986355933256000886086199391042627,290170533932934933614181444,20447115340175244891023090726124613,20689909969238099121188839928118343,111661966931741680466873888959128288328,36602159508052907965515,25962752094399687247816815367076954,7493747368080310524138365890125104919698488412,7601680779567872821753531470835184705769344668973558676607,13630789516704225927292148277984384,111663752279013594183406598375925234817,493266528664461552213310594,473923715550627485418011779,479968344648700631291542660,470296938091783597893893253,484804047927159147990367367,493266528736527943418002568,478759418901152393321528457,484804047999225539195059338,470296938163849989098585227,475132641442308505797409932,61387797048615543051446435951649986379897501203598,914759429745520521833101298641713595956368,213354724370529540926654742785716141202,2270475617633979093232008626146389154610324,914763418403618190304482981030030631779477,13630829135621776633729820454435990,111664969451357485280091766797792197784,111663752278976117483106659851211029657,61388644531378264786304480955914910678091122752667,113273870635053248503171842552918625729975255448732,111665537438054549303222169974294723742,13630829150130953333196330930289823,478759419207366377093741728,13631017339982825448426382319434918,111664320344970261942849468713617603754,914764083017061426386568851604257792572588,1125487801601837333300604426237272931495002733688962222,111662454066114617965908082420999142576,914764082692542873936920370483141270289585,4119731183410049280263054953145054281516055917312542227656,20528175650320136010480915963985098,696982703249144364863014519705423695363283,169495880168690545729128498368886357204,38570976192138967827748622442552423729521367556480646367165653,85080895838114635157125880259350740183,2080011867345974132076659447647800379882713,914762087877241142937025050585854122278106,37488324114019323526364,914763418403618190304187743048457195076829,111663427819896780467443807188530511070,111663752338455275187744868016048717023,111663752338457693482141983840446397666,23041896886558697577210145881341157,4233221793419716382593569207422359775691698691058082066488737542356201,111663427819904034612693334119303560427,13630789516704226035391739112537325,696970071039894946382862043457019874262254,3109834742898240070094595472627,13630789468342470758209713135041782,345607657952213680777751642566505413172001290882783200994527570869178402946302,3169280048465509030704834198784,7847146480319334196173582439386291492081284236602478968067,692809046225270685399214151755856497392018673923107433525524872459,1399368713433871341923186949783162149158156,1399368713433871341923186949783162149158157,3050356800613450082207563693327,212686865038518680231668419382079175952,19797810808792143196604501081734417,14317993181539353075108843284570720376313396498,2179012655275465051884344229139,305894244658825940918254868,25962752021863400093065534578933013,424357755829420617961192726,111665212770985568471134619859531611416,4576211425201863963,1399368713433871341923186949783162149158172,502896873063931812407395205514108024617008776342158646,62072101690687640371334961960457202010046070953220787508886846,30992789678531565426005931521195337,28051716983354195947323893519649682234209005108656465450648838103194811727,11463938877182105498904093086668553832382086493,148888627304638136134987141152580582750,82962884905987577438699953736570236784010235323846958131199327,160188606930030763248899585516739247456,3783299521305050683868794797409,10385851586260670282324644115529059,278084522940468078199455076,278084522940468074441358693,278084522940468082494422374,37189807122656219544935,11463628500450274033034747492623690717545643368,1399368713433871341923186949783162149158249,287759176754973586400722282,276876482852898336198147435,372364058581574206751161708,280504588657459513487670637,372367600356436358984777070,111665456348030215953672645181621681521,1399368713433871341923186949783162149158258,111664969451357485132517814208384220531,1257864355311836881521593859444,914764082692542876355509915532734470569333,20284826341901213554203838450351478,10385237513598046985390305850473847,914762088851014711590039154093854508760442,10385831735698269488255823994961275,4708371117204463840714873089509908187581258537669091409276,77100497796108037216498384104569224573,85080734004695224972493117330371526014,7493731031866863123669240031487382227835436415,85079273245348761317871070309357370752,92812847717881744844453910159837296470492548709761,696981374021574437365432512788460351765890,696982698705835094834100370023654982958467,28382569432400834413631314010861092417761091726214335211865507601457134997,111663752308741080087730329781950102934,2156281643761312293907824984062335365954970,62072101690687640371334961958185552322560604357162400352288159,1556478519570638981058057539002054701886944469361783425227385452915123464164776836950164848039,9023836641491417616955254836820492286915566454601953721774,3070244840157428127490381036976,83767947753416242826000277713089235141850637170276524962397619,84415065212564653396971846764115836341,914746799889129648951284613637611675958711,1881880445199297638966632168888,342141060322854506272472506,109625290238385477457649492281969434623558860062142,271419072950181132695906048202813260008460659156549313593239682301435555528129,5709682288401640689646366534165284651285626306,10304583255039596334212659381976520,13381971624003563297959823989270695592199372237,30505942512520507894598563736075726,1257898205234696014747891711439,276470479703985125188539834950951670282786810608983630766213447133,625325480619912789315759791821149589891896026445937796936422800863,146230333572347556178044021524965637600,927939547974747280655433513662479370962976230299745763,2545513033604116944010098425316,7601680775913003533258047644155242220209798154224644439526,143608950130991412296095685754019604523105660452327,814199643882019395795309179986413430231345167140666860,4708371117202947357366285871135189312552827853544406957567]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 16027782847524645642091881004616647440946754442368254060954380512335083998492342828947856052872872639778341296646955682913234859534658026736043730906932930685546425556232901393256211052029166461167571229756916872158079889647356844299929980078945185401628576969686656378689087627040998121728593891324518143245907294954108220904717871287210526944634030160624663356605080824727544500257514592700794796176379747684173098868903003140211008493451539488781933326005074562949031853657250802327639273298115769361233540429253823142525782331099611430735421858678953355253392295705530765863912946212918780886374630572661169642338854424411867443697106937485837494874491546641924699121773192157758881402800037139425337222204269584877287652753151617053958851462112656125179606235202476730396122313574224043660590260534866376174144215726449929228321325952478027429669175089299023490239948293406584365914940251714763251685660520284307925396054966176671801657711350545184715049020737227331219621074083875438797452055649945186279251856245600679227277710300919475846292182833977066725923738218175272975318677538869366987736943868603189873576858660626900461181945998842387069530618116246385510736493135846271406224082690919545562907669446029787833908233751473068712609643708070155621986146955351354906165950224676626811120939923666965686451021884656189512515786583483120106411935958613907537914904962331642210244001138733631187133086775921352388452122348645357093906676721444630908077075735666023813733330642510158478155896953288839353092888436789686160987319057965068206920106132094424031920692168100207768397538085977771332151095500313740715344599773839007448744757792827002014375445857932136240466515861348508313648778063704094565424808406075263621745842808842500609002694251546348795765883270016514306740619235224214900913677561121194716033162423842476401470417974781811304340064838522681183517128464532709938249417635772337891452217391533946724799538962315259255568820888959909730452175359333622908296297044006262728207308068018122884799250290704602047838185285178100706072727621518009123463893586500114200491452522802662007350710346176680388865886666368779477505036194239441685761614113275385104422485109593738511280347728940137433708529177372018055680489529868628899299146730496197023515036516145260767729553713248001739689695795106543573133941411368373812866874144688697188885428651245771753074640238186682299363496502911062287946237546810459254348373343092675365558098935197449865587224435490312199405809450261843705135291073944890299861903490386776625919775123271228212819618155429155781178146113413681915463281270154056971003853946877032397862873698716317735026765601780834061487967801517573442217032833997032687924711870629545289134640980209876124972970044370505902847288387533971151630226669036887924947837255480804766787631019401297074483068546613101940345000044864935496323335654326957195800578171097375906224068738586743489103318092447999488585870638460028587702698763846987866583190398378040286910819530810095872491879014136342336106635627905552386573247687523829512163372124463249788858036963524381858426352385852896042109603733611265247748033229564878819617515263172746623623849514085539863357194570373124298443593931278452191336000328558931635820384402758306550497345316668927993370995039498520133644086511685132051095071607332780394801782553021214461352475696772666152928821625541159112017379306043719771174586353844761102981169770252474996810782214407811004706457208888731020165602062815038555252819788071530241307801392804513947082130991486756853493674002105850436928100346313399981161661194109706409455778205948815419492417526304262320639661187286124)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51627593042941651972125899211691405367996810190526116931616258,36602375933722696138244,33945864616756353711623,36454819997761696742922,2047303561842684755108614097099279654632972,64283823966775985735053987343452806949736323774738565994397200,422933242207778012955655366320239187079333495327561878567704378901,37192960009647294955031,290413231359889422170087742156110558702195754227878065078479610107999187418682,7356481484989956371254913154356663005640860063213246398015,1388516235681353413636888320115514128219723,11240566593977120755698528147956130009471794823,3464767863697089900687622403057218851697226147893935048472253757701781,769334107533191559896351715224676328926275523686186723,754352616725094226676240451258846685684377236244578021,23041728536385499426359923345768166,422933242207778012955655366343504977381534601753665278867523518186,422933242207778012955655366343505545338544079442159742031077064430,6302361055631221691697617812035264478439732695766133915599,36750364191111018463185,310731423965091309408534482,10385851612857038313846481663868883,295011108088942715084652500,93912542413597389217403237606584305531561521725401,13784822205727014720189267049996135242481030556327604409099226956948636509745409246578608295526370,217317690477023306916112057806892350279570773023721638019858824113995710561370580569888997534526647722003267981164183677142089718,23192848154817109796748984719941039980269820114841998914081160595605750993773111197695]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 71898504707709600239492687199183918893497547378342866858021268780611414419862739105223405411880167706663301056656404817900651234434117676174736286550068382884058526574991035372973611735372872046653504412192355512396863551203017909739506163185934638531333761964399257780525767428635381880181025666358320088382893125811280578381968488565167068629136975037765163480211610505526415527335309275923505339911092827905119814521754012603471548121741978136393907875677482681329791569142044564316372588409811899317567762810202720792616433274313292235043993370083201049606680207963164293764963478770409816120150786950689297410245619717650199713695541788577952375957659630375443629539220911090118905732564418019082624965460723929846262060397333784740472936018079273789962912912558368841114587823474781024704779366632192237057608560685415652705526250516800133636447042266028833721954117791078001019751242798104617640394396201307425238583146069550565634359801410367265224495412571944224381967374648750766514814003340634423687207720388401043682442684320679091103280339911375845349504886031443334735643851325912994511980827572634904245025543115393766189707634633646040681634968641292954119057786529766160167570085538493955396260498479501890144020250033329792731912036273260825164594205628150635164919070776417490370859662956740160337179311070616539551205969129967113750483620509586255240288463741733392574477360201467324448309339100526075071234966518086909548752285466429266813646477676779246592546862386227254592333837592838651545477939467946462319726875437467424401735409437022081976612519336237702381082278761151620930314863655957682364158500424797660093222598956098943959595415103404224803297092883059053099774039891375971438544977003198227113822363030844557017381790657225103791558683168908726758876902260402651414198104942768673402160942932847353978550153946674661890474368537978441052779657156626259336335267652466708902211412404968696819774861502646381930179956899438808194057276978903517209124727987630220373875775771283768196381613005431433399969496248072405178209047839875237338577356771721652966876100413083442923369453052155596669225574646348351314460308400480091310712880632501651253797358261550801934188428679688761513891561805620212947178598625226974483682663721706465621275439172860501935311381196964849445766099329253265646788860292721709868685051136431727557888794297004613704255334435572029239067952372645106185059015227143025642538436972577047038800503143896133530217004744319701696670534505315378245839925544594701518048201559002996638689674039492324155552403216426252717448158704804945483522588669981061175918766295055223686371765052636640815457165257629310640482643529460673164679169800335767088447851967098753571652847698255470716695097824269127462589534861478073144540248997227396938525494080006285964982764293396252615945348722869085050301316093496576188360)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1377627199209766174018984690427463388643520,1904721992009544790150903598096172304884212158051421865449970754065730405927796975,6302361055630820223837535351827982684077380824778656727411,28382569432400834413631314010861103304802991331313557201728613937036149140,6302364056824432482846677883094786666964561688236133728663,592446125326856483535308402453251177008347675851045994766718484892,1143446733721359469023861845152952735046583772647801273,925096608999970381151752600975459031940330699118004542852238890070790775520322269563742247477375981765119]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 163818304012636281374688075182054744930895129709749513939817031280321713552858200095872470557833897991240002809372972177600714522215709562825531458238508920179951659229232160183601958225399741454193566897418501203846523297352861747418177425839008053446999209221337427969503162223528457569343848914823558842198240493071104564735357284810655835629273332701102339067318458863760081030696754917290567381901537158826551166436979026543606577705250472152814193826494232673198286897684345552315728898248406818120155523820683864007493219353257171609196464465080614735045565679335695632562763015987822199062949937522824262334371709775461985538281297960583078414077608269987314110516128410032708954987309163677207698360915694228630142995232232140467157354802441939634992065038443928449438065590158654358215440648351037937056673423556226288182460931570750394148582411902615909213316713423818993942174604290721996000834231104653161691648701251590454929227180678084250695193771133727123218510165837054193334098822957532255303573359032927911392748837027404506693001088765745266445375798678549546992333974679921449630372959440941425482151984685436827275846129351117992033011696512670058895948778289832584096084435326004655405723108162326175650651428201420322783040274925767645571285347162737238124830684899600353065421280048557412703240319516527747167324150833249568650547379144043624931438221398958365117001648108677827003474841514694174399692920385917221713534385948883150307008329157312831595605939672528679073657162677061391709554869810552925758470205089939644017532560844301382351613815927091474162151731300927399863141206208533173650328499008458201057566759705744615144213484781591384742257047841066664579266476985134298025903102328194892422745931931959355296313078637853092393584995371493013080174343991605727875517235427626334478117514440999634641229877629388394873822018079406225095619573224533365915015373575925667766265162676540115599607691090635300675822134948414696024467649565160739531942625529541370837543368904099435168989588431367832464258562975144514161865234373264295654506188355087809586092784768130958571744778114636046004047032158187260780450884993835111918017840578483743184550499132015866863465080141540348455916653716852127244185406469093401743079965210461339580491918650289066606080235351841831522888656824013810590204814673318229335029684450366463525703012596029443289375135327744392021616402371442081451528084274384637666455413639139592014909342419741919163636533784978575114863907718474330005511285122319257739055190233749883628758718762482627485166435140841795786407940500760803989567463207405388273199925432682079884544599189518217603269960899060451233937441713859336145370449587896848690264480091112338489044488741182833822944)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3060849012729531905071344743474015754535905180784601331209293212999910938546946888,93912497812106992156156954535147634160440712643490,6302295194155214108894721239329630084054001336336232760230,423142632894703492829922227,443700568943254684756493236,769331182076780479743237771551930599633964232875459527,310731569737304955201274825,282920816586794547373425611,21204618408964029325744186569198040326929393759966304722483176899124937678,64283823966775985735053987343452024491841653323946974939497424,6302382016124380550732809777061235373271948791172637672401,6302382015758023908611348700092086593488881508352391398356,422933242207778012955655366343504490445212729350743803972102702038,51629113473077674024810387619627098813910713828477845692531689,28383405297717566585145604108451328143714440074069888717358584143727608831]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8291749472016561205795688409408292055369185119206218668662817106957054654720632638011983584451418572740341154773202594266807407989658481531528666735873889719360743678550103819122102731274866775715670638305112667968461359805719363058015120639297592973427073610891272294317685208226234076715175729704645134058233257001270566325026925819107158316464960011656639987342252220208711430700248575204911123390717564783330191662493631144201523606472199082129206734019534305003813442765040004337684287885496341311191383059806393418452534161284382935939876160980497639472354635995453198170426745728406749349237999535793579320959438552139418239245210096305508990947989216569344573773417762164115931561894228292126309936843383266415267990192270524083350895883705624564723484970254333833167508446966923594109872123383699069762898446649358202150241251426030268403740231234824884167645047185010129718661157575827116326867986668609324978139546639982421693149025543655167399034678560647657983023023887948246451273299295026950940134655147518859938313155213409070772014831934378232634611010508855938459434492126546926554296465513919348900765301161980416684417135771138974068135088306732566168722192164788816374187084453354506066794620196749208164159622092736256134323786368675816729330819687110153102530904459739593451374164129387811356668371767873778769678510743099519774612090776077036997927956269011862812880093828202739412176906595925844278596930979908400075396368990551324672332343514404010963514503709419075820481453130431866620453770671412024523934408577957855673030926718665257061274631165029991996505591433371810359672797932742018370278443393815976432913702466777322966435910658255031122122885123479460684750390695976298434175074104458500788868362093664205313194406896662337739755882166133439049535066092081569703671193535238876675949916263510174630236239838316900513082003703170539064242987421116007161701403287963388613743889772236557234151053484366489396750234492928757164143677253001880989554905323980359282647655997725084802664944861163913642566774774554353209402884911953357075819784774335085955249196205918616766829925791486522943359876759848195638717881131474397211622657256277000689098285667326252967867785010838126041695006157380880559169436891359032260536054344302059440659844415522903208534725031637654141181638705591546804497194094428225381222204017110798794189848567045987821111789737914052633099045148436640757644968902506795611914932050092122315405978305821195590312982050375799066364027742594845290464413676936222861657107785061860829860258769717258111440721900236924217261799434845128864163311067581421521354224379385624156683428887124729126603720999268319413986217056231676445858693328725117470322183596803142199059716280271507787203510007937463580280216696728887482245807750222112086864481627332085292621)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [13630789516704226035391736695997561,769333376827273839971146642567712154580606020828284091,93912497812109650774526654320506518742905941935292,51628966353517808734013766149839766944188144462724228862723529,422945898463392393837157674415922721156240512340057565022259529214,14273783760237689138258588106486316309147043327]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 495133109854549997007615161152445507507318326364117833487484896934543918718632348973087337178777653744263705166733898518316368105392963820023116130745371597446362212890945607221963522624115673017151536619517152108776235804682116016755793411940986345375384464594469402136009689602693529241240952863274087816621955837155386501555715690353571495672865806876591374579257976782720094883333491725748347420325512051970736556603662253859988740470498140525415905786661980759168137383295273697343912738510963490446491640990300787662945323569789993616578043893578537060927317137410185255356327125186776471716178516509476582566387733257244844989902605159484783090880330013860053071373115482358963229016647414579351913803397705740133499206920670044099168496846223880460903708766648488197090616840606215765153969282749254477120639283250459735939094555959195275305864835888179447213678750139553650078781205283098940423931704853778235319918828772325196771630795244022566842483791470747846349338921993712922533628974046815892578620121555929443162135162274573533292950538073320860877842128239843769274223240265358391575681927747646060228290446748380061205175585280972557037904380775560748878845312113288767320796386502194089657771298244861534946136292770735717963003895082499300683141891769643762900474508805494110081183578049425817723877884749851600843928483481878965029015279135945106834997283621298523999762902395887752652446460615910832931001550224152655117450498915852127237417204181481842371445000818393294808837929121715745979997057616041518507191304502265224698318653935263745466147104828451054297931329050129768646773669300362543441697804140262308988056894041303124451672397324635207122001683512756110461479473343118693771315912531360230999293488135761585040524882048563598257648284938024138936524965534207663520134761988147388128083237737321777611552644085104859175000020178013390444221285628295990110734300951374207055254323053681456936263619743556223689574303532483568670868760481446575524150985613314893106667345298646602998655760166603874088890019669731189366196056305916559077745120214449690235960889329274792272526548591412897320443151451934687414753498935134677382091364749197593658414705780872408493396896886957713205105195853341094474086776646816625422034558032500181613906400250722133471466572853501088386946576037999518466725094421231640905332095538780209475259573989649360896017564471390603468069296816328560856893028163772518024563094762570385682026666738062584272210821863951521291266704018165062300050683990022766352466747212373429968769388100308713548072158196361517063549754174165227519584466135301537439112988776233040399786561040279396145100555752997740733466446089353774962290324605517470583810847775781668572098947763850907576098973875952918777257427477661369568692221780986627990272420165401018966385089841779412838957070864285203377768315424592)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [4463129911874532439833641294674621228568914902263811327674,422933242207778012955655366343505545130512119385179801818845988587,11463927955579466815937128239153658379262773015,34536232493505190315801,305892768648958714129434397,696981369477839309918227466236388059825957,7493747365417311243104337375654170761069086502,914759429745520519414511753609712581461809,301056475002731203686319924,13630957900730742111050651386791734,84571416775545737963771258759259826346635595679850790462441273,769311085983241378845660376725401047749912667905869646,3783299521304600310704133359439,37488252021240913512273,168164623961670334512754262822146557789,2832481768008691151386056279903,33748837860482896090530953228580580428462665175774271888148322,83564898032651635172882451695413113120103023319786072705353577,203123447504174285474514794,1388511579975665869952161813494160411608940,276469876709875735690713428327653108557640887059806417729032963950,4119731184140978248971169685943254423501645843512531961731,310731275904574016638437252,61388778439276685024151898904733825545138523260829,11463938844615208285967958771921236776547796894,2228549599512456179750711510945,2270475617633979135543969536739852451366831,25962742190879372964783418978617264,25475914766627096899858909533489073,25962128094038380723412692422674355,7601680777009263527600502527661880221238337168785766795190,3763492480381408793662777608120,290413231359889422170087742156108506995523870311141073325165033827529818687420,3070196483124643542324197967805,310731571484824760218830782,6302381995660458465880839192579185764170735845689450055618,2198811231504868485607339902916,93912720819558977462388369892329495944131224291269,2525685436809362808860304558027,502896873064084296130216199368969518165437315519104978,2367224277700580879266473068499,310731128745075759459649492,232139881090491989483898837,214005698540157809305339862,308311357329288577345144791,11463960622686691226029620427157392326036572120,310731571556882354256758745,310731571052479195991263194,305893211514931659154933723,310731276336919580866004956,310730685608763657932785629,272039155396120644710320094,19960248367123704854113895973144543,2327604145468688690365982853088,37487819605291029809121,92085665366933758703122164938361043329787393525730,310731571484824760218830819,18255832624522057393555164852668388,1361285670310418936575573587340458848438245,9342799277787762269479050733913822589010511758230201583590,310731276336919580866004967,136261123673297420212918445764219521000,169491742448191467371942825849647286249,1248239695027782176788266372014747715070107262020012014,1747801902043417655664226139724656478570479,64283823966775985735053987343452648475282130408398803478300657,93912854798261386812004766932865391646290295932924,11463628500450274033034747491038397256941979645,79550789672313047791198867889900307339735078612928262636193791]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 354324764621771885299364408363323440710320239357719668775576785191600003990574090131710352576249808169465458259267367245353799230601757602091558623254003668075441609915054295570418796221971609479320885324023798813763695555500646209551749831305698076902048521086583914787573153048601533937932760266451740703011104499827682782773701545057241414274113246185600221949753622428044320926298123805651542566836164357538339654808608856243901156156640416774310496897054421940612794446406898554600088711722982106467944992406838698779309957277032932170959882756644169344114596823777903810105995284990682524244560079335890605415846552276786055710676168687614336069373141991918416630115201792208006183195692204217831732298302700777291328234280261474238011507043966538530475499488074264838973548328064391156409120639992867323180709866098292014503369648328891174423019956032225050065355340316652843727747353676916777973621850499171218517784649100217907413218249374451775255642944747672591880624686588353909695707351871777036174943764056320185369521305305409197603438874257879125776942547804934088445758692900999318204416415442956639450932520681428780312005262428310567776846380469977333540465231726512741326487497622501041865993418601907820083143707111486777800334258474913785129922118833028886914428531474833197444945837037167103400102675085981394913613358662247215783522506896186486814916250736702616780695941220099577641824387544237656300642404387167482093612043003210795324937143288040515806011737988880561946425172947831332680799635002706844545733377382281921498247531406407430237736384453923649116808225115027738725907288252180667274062839494874782381734407079492370779514518034084324438327429672502760519752434592843310120815115600147940535385798696644893023382905933680307373929278488702418213631442226129815258123947502674781026009326723449680052887752029333436175517970831293890452154853450174944768905244531909822769084687003276703260850362471799863190707904381763452093437920331732623079606836723548774527879527657827227485740878454792446562635799628050820594350160605792689240953888073109382505187828231017460961761773726892858409457509514140728895193903098211601161426740124533474931457447687027506693392933411711346287038963244544525154155702443367366131555296808870291597933762616320227814234693757088225355027183312435292935781603805482461649672849398279432603953664785012985875226118278795399292321355241591202422900355836647884982328532853746558328745198976462896791278490728520634316723736729728792282429348623656282150729748923812134032501132487524788657906758097669381974038509823223495596739138620545254936374762816611457061814137843915433499162313058691171599898831242863447250685515616460097391911780710897022374740869631345446487674771141639975828962458141208019597315817257836285874273186298603868479696906815996465316456536893946425644498527547193458455413348503822540535043802349286450202110560813757963641102281159677793418303305064242662544137209107421676118159861486855041875510293591770956461520867844733475634831668640461220880374046586946)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1399410584927054772468316839734299713620342,6302196416374713375502317981930835563801483156727128148369,10526997206099185090432429297826153314536147348,3486193909219849949115162053014,148888302786046992153325041928733772184,98527660441,61388778439276685024151898904733825545138254825882,5709671412661667801437751461716731398862981534,3723869935610359491758892272031,111664969451357484542185957458325784993,9220421113397474433061034699482293285227196666919255198117,61388733772476666990504300452799339414725759420857,168167626293139807306938871847186614714,51627593042941651972125899210636482326090055786307728062597564,769311085983241378845497681657401375862221758398417380,1053652073123667118650287888814856111799364470105459173,111664239264781741091790301547787864552,2198807604727409641719815784937,85080896254068533576425565927882869227,3550963013157412250844849983075696066680488778037120339209495958845119987698051923808668253821030863340080000015263746559]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1766325158089909679675707260049747896068669762559119663466534588805202087971598795401841784382201352844923206069733954294247393072401395084297997289658284755183011345525924766025787815540177388794508896354788348295041161198234646116871065569704762302026358726084425268104868191315007712560652734590045927390475606888329761093682475450254729086842941937999501700100183944397577232473027914438528976770314831148833632013291062321306826726597354407647368493790161118450605140878205817529209469986119472327045160812560604728808024470103025636600529773759025742400934349706713453291346320305741541881429536743531659305488794416332814129319703109837679217762422887361830108952257948548154102137071925527486209831285005560048397863522869280571681288538906743402865148972780813661083031645407470730480736916846358137177468747841613441240520626706700646608560442383153751972050057625905231882816524239071011190652443022816741708116961229467521284717046462560056438755368898919121478054113615616393157654555801635771562070099569141777436550967467983074512192475242165333062909747290021867894404230946444041437262377412541337361682030169743550749945870790262239570659718746704156684644487108612544394799596486864633831764668749508377383617203510398636050321620110772640254740345199430526354979502741868292903789599081354556983557593503082912672905650812499304318842468242277341654025386562731630938317601267837578887603329018865668310335957674646536790436848787941233885691125865050972989169122674282600855141874304818765942245182696229812172413819718268144247602635262793500986459262469081638701424153419323990820077078777913261322707729675863366145892033799818242335506401504147600157130958828978663921987280257050063057267028387576481386102001537149095567170703756371829389414733987064556624652260369519313295735032386884982286099130552185112508045762369843090932107576490395211998182816226243287532810541678313293985335010562128740355525252001938790882211336013224256464619804702613444682927441947035365108327788768989858388789799605240521368979400466076492235874432703694425921882721888436003920212879049382608546009936687218239756966113966810783046475868938161399454718391888084880333029916286856034716570753451231826120023823996849137901510779955645731222151784840247177481875860295453467110741085827924934715157862916042747454172185097033072704914978008493004392444254326583129797241939094486316523031729638182269230241984355541304244260908837311008639334519425959317949801315648637815309254491512426589071358752813076224600422396165374697265781349563640500694574240584693768376305768570659226743010736234792025649427534039346020597026071536848080275956852256252886328634145984482623150581427225223561125423169092138733871136488927008341637186901355605748924338470524417963275383606764517389777885169551241545137807775941370434330953021109339965085)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93910044675688644878600771870408843424108295178927,93910044675688644878600733183306840188086781954845,93910044675688644878600791213221957258175090477947,93910044675688644878600764616853925736333246942189,1904721992009544790150903598093178053092231444572939737712000067670272100696640507,278643268306659835395975687639517264682920932445283435815139064314075670039551]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 103029040517700146520109788894548087869129884939524579206055981850494340335914420661699402883734959487385741516029818239069422376665778529946231668426164582390938488495806983077688910694549233929288892942601868723103808024868083324018492404528637876846851569539175841931753493340411524611581716514253053331308946672244546228268365835981896621979595894855080089618307547620596098141689961531999218732806299146205104270046240604220246271915204868172109085009162680513152717622072707979333055000121680169314535707799143162530186036301341114058627253451659057414277660615762794798290993083030322208418921021809720983980362190809614995359480732661197736408781054702700201628294976154534726865289211376395248541101173019506264996237677137163011620058495776292065875933997568832150722915374179842113612160623701605785595961796023205803579882664905316599572400214282704693876640115701877616541517300834126145810695649429700003584089872419438853950060461089705798786362357502505839264800757438620552531483754958391712024916684292797207956359838114296474852050625906265839150711653312484613847607641091312822862579723373904122139769789421846195130476625348699711711654546353392744423747219621190218641236483490642207729970691677924620263042860157695864646631095585613270381445297918443060183479533618117531151819384922658136973634114846811452173955852803990741508299112182593087705871739259321606512501596913286730022914705949632688876160229374102539747983707989109335025163780231399009594313733837550163602110722471385661753455846072845870469714624487290762113653235058742916057468894065558352548985659178897593592738253411731251615142121009906423290978317632098756991322062786591149621140241029976405909241130947897366926228117792959699526748742231322839593623892344588375869721856631834746605752477376007817000759785748748991443245629832676171961745649714373375383299977582936254523663460674185043871396975715598992405560647106686569812376034384051504220516729182044079196769377442488493576259392311557839401113467009598194967237358495915682785829728106480956884007442847503559487262058576859492922647660689683440726880097737329260453616592703647610165805091155263833868411294222882387244729084477167757202753528558990486086241931506130375706227483212972506796805352584017442954388238817498897820478955037932758977535470329079616781910790456684954043834070584658033902448429167733658504893667139083008611090161177275365416922360834306362990489069508946341714888079135555688022733215667291713051464192208839784126282487792535816554737812147829908610816829749589657692476145245885330083722885937199594003111127168267357150930979324539159668781290282993440055112750792187950350881165523161170203408803592148649987461252164991365229651872)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [11463628500450274033032316062415385763267955747,11463628500450274033032324326736879171778399674,11463628503773506400626990491497194051675114939,51627593042941651972114990237529919277236197206437041105948127,422933242330383646920851578142548668455582969823402871473900375538,769334104009325331496919539520594338309527132261305846,1615701317445117820583395847777256538180518965931728436640603057874185740595645951]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 22832426760905884008054919097258140470731767107620110327193559600132065926484847639311330216370749484650379226115045012499034297175970610422066830191716621990789879720161639354462405118584998403333411291309311374494466005573393823338237103649623940554456685669311945393755546944913300337273428997232207278151584300394173906496444588711564205152563486851177713102251965659422087277654292663616918909259898208954253200501517618973076364859185016560905257546087797474528238218734532100114207391943213004808053255653918743024411413189841998224932781896839163469196637821953428651156303529042092717362718874502737529346325453874061843674576663626606903545611532410587769615007294876830368288494188180219261796995319851461268327423426039828314923734992891087123220746228461244236631482359591579722624293283023834167007389839261931845514748324389966529888858232746027912391890141982718135884132491812384330230911447435028542360853095313062519137196855202083252512448554674489258120788253162501355322936127436097390829624301249326594589726152550630201636045973830426684730253277022341716352558124674680596220555961371049471377745189688514602425796108393827187930572572137933299454278161498186799416575553151188724156785026987295741381750105843686800754947520862527477553265052522955472961765244326232205761617399456347337365088663403723011834564459129258900046464376587530942250920780551756215394021919745884496820160217828325833555366409640861912181815252494552866336964780541443128297329453215530994153394124859607084167720818269859481482949977274879232555713248388737945778650701859544295982767045558401150643707984030135789791929923644878686664685301262373323748040977164711780311507800385155576816452212135220786661607119780136381098861136024424184267285562343357118656029939677535494205517762656505353405276306526699363586938311967262587855266764367213115937443256526308237301844616068929970811846886888855254158987419459598013010869369338429523009052497509680220992207151251175991975019922956252462885479478693378359678351204602465760511557785812564374015886280019301249067817814819639045173079458718601040391269030792822852135775727309811072169306686668491842552082558529451637686677287659943252366440795126961391314042491851617481497047848140572489218027776221221375453376001536140213739305759458492678687489055969519750353029857567695791078793216854866775968337074391985638697856272302864509556900168122972112997784511667398683756208349197583541374624225939765585290628664730596220094129155123588250736556861696888956834910874094474050688594285785123331362997050295937187490637048800256750418806902378412057892149180140191319099288190425695946226708303611781919219468841851127001795792533414574034979359417389802455199143530559614608524417834979948253389526017771913)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11463628500450274033032316062415385764342026068,93910044675688644878600805727415522506416286093203,11463628500450274033032329049103362041423613847,11463938844615208285967958770335844363387817956,115117988364988297514981080017166480268610618854031692632237377611095389957139101521701377651807834111]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 896801074306508086010530097583661455116414034608828510750146224481791364163855029959482133567006305933527263532511637639898054744033197425610780727692855614498517345962828717078246904919735824985095890746926153421172301837323177291795058199397754075529757824954102303910683441377931428463746862199027944185060869501650013795159547557232417281551542080715188961089807387316035443066998734759932319156152330043606764278453977590336765525243328241644404979068740559510281030561191094550151544583258294401617125512199773128971038273837113926657493611154929537129538091400941894237747611682958837613588725245213571708172263503052134306701450335368723066867306107597783875754616378053646206402087493336142615367899173196113273857241697676928839655914579594954300941740718102125360212398561019792078630098092111885412558192977635202546723905528145799413569169581922408579654139131926303590835615175664231056077351315146482477037052815852239104661252958224268514570290211143463049732143661024459703241716177904165741662998619877387320217337339221167561810608942927553472065360852903909642252198910085446332736621737032745323605026454836686407985687032123503080817249364558948580170651702839558870362793684978019480024111102317461553079439598185510979005597584579782937600419151385280996638106156392417221185459952198076138750271015454152743168190214739210058723107590212060547094812764389848360672016251545498745540377827666898676033415138427203801440554492892995461057567595292360318682449758386600575220640071813461286966679297402669749853911141962424707286599650793161633284862423072303830587380198920536826586748089919561055886351630791349842693295331582454460157788093065866661066624001305571541079148256564772804600669387360420389549225854248265235011777386786772313852948962491511814345991160914211211846609891091508942701848385542490660887305188352291752624272014442666025285867616659014522094446683658399129382213785102622278603047290421993540860807216366945244013777069388628157588826406890170643482639813210076932860669077366175431632336153104620744260646685742583377709816295396270994359273351910979421394460491249771043381206377647426230153274386408960210214103771720774169677530613641031967199285603910791158473490587515800576270055184318468056987369939897895202239944932229033791875314716259037437599164299882609909155459119415526332826673520408617799260776411813947247631044539578423195570729866908314238195152916401190307556214363726590340600534533608039937518569643926689915293038799569061043116560733502953901933547236831812068680590708008851380390278421509395041232420389181562330221160781308015176035715403065665250128630281692360221426217755445756506017712281695711786715755757151403549871452591133673616139352616363663889737763218114358608532001767195006658848981188955730584279611052765287130619975652144747056649369117816522824)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20852218768505325048012881400188992]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 65 s32 20480 (Replay.Compact.unpack 65 20480 27271417099253984565567260996915783549108629190003422522802496879940143284253239475006435981813381886092462326959274182192243624129044971741181683707760334371733492870249220445531546213837478052018856100901654592166148790474304524630797627280102611017036325008204274072408195388074325760527486379412880032135435802838177958457820836718736755633293645)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734604793932776045060414543323820393614573575700742144 := by
  have h := step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))) 20544
  rw [show get s33 20544 = 231584178474632390853426734604793932776045060414543323820393614573575700742144 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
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
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426734604793932776045060414543323820393614573575700742144 : Nat).testBit i → i=40 ∨ i=53 ∨ i=157 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734604793932776045060414543323820393614573575700742144 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734604793932776045060414543323820393614573575700742144 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734604793932776045060414543323820393614573575700742144 : Nat).testBit i.val → i.val=40 ∨ i.val=53 ∨ i.val=157 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
