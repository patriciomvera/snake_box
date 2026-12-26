import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 37935634227203)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 40133852209157))) (.fork (.fork (leaf 84122371432581) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 41232692764675)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 97316510998665)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559501) (leaf 114910844559497)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 14844950634499)) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))))) (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 7896026205551489900678)) (.fork (leaf 1253401) (leaf 48930482233367))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462601)) (.fork (leaf 119307280507017) (leaf 119309428072601))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 51129237069845) (leaf 88521223397525))) (.fork (.fork (leaf 88521223397517) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121506840682645) (leaf 121506840682637))) (.fork (.fork (leaf 121506572181645) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 34636831121435) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (leaf 122608365609119))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 123705863954589) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 8265006124671624741008))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 54428443107331) (leaf 91820295217283)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 88253503491431971867082756) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 1368103) (leaf 56628540203047))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 127005338427555)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))) (.fork (.fork (.fork (leaf 1400875) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (.fork (leaf 129205167038635) (leaf 102816082649251)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 97318390292645)) (.fork (leaf 97318390292621) (leaf 130304007577771)))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (.fork (leaf 103915728511141) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 103915460010125))))) (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967))) (.fork (.fork (leaf 61026049810471) (leaf 97318524510375)) (.fork (leaf 131403519221931) (.fork (leaf 105015240155303) (leaf 131403519221927)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849681) (leaf 132503030833297))))) (.fork (.fork (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 101716973740197) (.fork (leaf 101716973740181) (leaf 99517816152213)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 1515577)) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 66524816023605)) (.fork (leaf 66524816023577) (leaf 136901614280857))) (.fork (.fork (leaf 9150449853405433495704) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 68723570860061))) (.fork (.fork (leaf 68723839311901) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021021)) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 35738356244535))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 69823216705567) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 105015911243935)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 9371810785588751548590))) (.fork (.fork (leaf 9371810785588483047582) (leaf 35738221944865)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 42336097181701))) (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 125908377247941))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 48933703852103) (.fork (leaf 57730333745223) (leaf 99135754527527676485861384)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928551710789))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 62128917192781) (.fork (leaf 62127843418129) (leaf 62128917192777)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 1728595) (leaf 63228026200147)) (.fork (leaf 102157552558725185994768402) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (.fork (leaf 51133264076883) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 9150593986187843240136))) (.fork (.fork (leaf 9150562459341049888920) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 138003542139083))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725718605853))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869))))) (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690018337)) (.fork (leaf 53332555800657) (leaf 53332555800609))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 141302345490641) (leaf 141302345490593)))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 8302034753247350751392)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789388489)) (.fork (leaf 9150666052579048063144) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076801099) (leaf 61030076604459))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 131407411994799) (leaf 140203773485231))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 9372026984762097385646) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363505)) (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419314353)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419117745) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 141303956054201))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221))) (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358953199)) (.fork (leaf 141304358887647) (leaf 141304358887615)))) (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 141304359002361) (leaf 141304359002353)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3178773))) (.fork (.fork (leaf 3326231) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3359007) (leaf 3440927))) (.fork (.fork (leaf 3490079) (leaf 3309861)) (.fork (leaf 3211559) (leaf 3227943)))) (.fork (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3522871))))) (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3457353)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3211601) (leaf 3227987)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3178841) (leaf 3178845)) (.fork (leaf 3277149) (leaf 3211615))))) (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3309933) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3441009)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3391859) (leaf 3424627))) (.fork (.fork (leaf 3539315) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 12886007872)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107233392) (leaf 16644104312))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214951990)) (.fork (leaf 12886040640) (leaf 14228217940))) (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 105562780467216)) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 139647641436176))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 102264782405656))))) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 123155906297886)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 105564391079976) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 138550008840236) (leaf 100067235512366))))) (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 123156980039726))) (.fork (.fork (leaf 131953073193006) (leaf 139649654702126)) (.fork (leaf 102266795671606) (leaf 105565330604086)))) (.fork (.fork (.fork (leaf 12214460470) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 105565599039546)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157785346106) (leaf 136351925076026)) (.fork (leaf 139650460008506) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 15033172047) (leaf 16643981391))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 27, 17] (by decide)),⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 40 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),(m.bitC 56 2 (by decide))⟩⟩,⟨⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,46182978195468,151742536912909,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,59379802542103,340888606314520,464033908625433,464034445496346,94567933251611,94568470122524,217713772433437,367281180872734,376077273894943,393669459939360,499222576205857,376077810765858,393669996810275,499223113076772,393671070552101,499224186818598,62015180840,53959954473,62015639594,57718050859,62013018156,195732667797550,160547220000815,195734815412272,230921334984753,459649822396466,477242008440883,398961164933269543421546550,58794086455,63089053752,55033827385,63089512506,63086891067,34536232497912903700541,178141555494974,204530908565567,239714206650432,239718501879873,459650896138306,486040249208899,521224621297732,486039175204933,521223547293766,450852653797447,521227842523208,486039173369929,521223545458762,21745864780,25503961166,29798928464,21206896722,408630210234900743977504851,32174977212080062009428,208931102888021,195736424386646,208930563919959,472846644777048,490439904563289,208932176760922,204533591281755,208931637792860,490441517404253,486042933760094,552014168559711,486042931925088,490440978436193,481642737930338,552013629591651,34536448719079703908452,244119770468453,230925091967078,244119231500391,525629111111784,512434432610409,525628574109802,508035312357483,543222907768940,543220758188142,244120844341359,239722258862192,244120307208305,244120305373298,525630184984691,521231601340532,521231599505525,525629647851638,552019000922231,525629646016632,516831405510777,552017925083258,31947657339,33021399164,31410196605,31408623742,33021464703,31947067520,31946543233,31945494658,33019236483,26576785540,22281818245,3664450022650534889795930886278,66311590023,67385331848,65774129289,65773605002,65772556427,66310475916,66309427341,67384742030,67384217743,67383169168,60941766801,60940718226,56645750931,302267762492004626020765844,274910391472277,266113224183958,266113223659671,274909317206168,274909316681881,257312835670170,556419732115611,547622564303004,547622563254429,556418657849502,556418657325215,556418656276640,538822176313505,538822175264930,538817880297635,279308438048932,266113761120421,266113760596134,266113759547559,279307900653736,279307900129449,279307899080874,261711418069163,261707123101868,560817778692269,560817241297072,560817240772785,279309511921842,274910926442675,279308974526644,279308974002357,279308972953782,270504289996983,560818852565176,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017925607615,552013630640320,4107749085576597698,30507002302834934255472677865918659,379611858025047785011482821,25962752060549764190518612958613703,3723878398533908715133967536329,275659881476161254932615370,290175846595386507745562827,290175846307156131593326797,374793864665728548109258961,295012731564574974149791955,2505885644570463920013420826837,2525699939344351588941450088663,25962752021863400147132925538177240,25962752079892577304352679485509850,275661800586142430563799259,295005647204103767823323358,30506011840789485172599468301488351,25962752021863695240977312612389088,311907879299243541086212322,23909610725211147210979,4026765541,6174249190,10469216487,36780085481,38390698219,40538181869,44833149167,4026896625,7248122099,11543089397,37853958391,38390829305,41612054779,45907022077,120960507810046,129757137703167,120959970414848,120959969890561,129756063437058,129756062912771,411265941475588,398071264547077,398071264022790,411265404080391,411265403556104,391706724319651455163306249,31289353326164871090442,33650536567599693697291,394124871286943072905269516,33945864629959086248205,200133935993102,481643276636431,468448598135056,472846644646161,481642737668370,235322603573523,222127925072148,516831944216853,503637265715478,508035312226584,516831405248793,25962752060549764190503219527389467,2525699939344351588937154498844,25962752060549764262585005237047582,2337514919485463383937099796769,229719520423821942130184483,2476167837747515523381427867940,2525699946428766109927489311013,110874169638,86178107687,220047817025446136090661160,37635807919851809476906,257527913381994995692802348,2079954478262363281442927644973,111947911471,110876397872,461828554846805744978694450,473913975381508598435877171,494455678061052546466844981,2525699944067294602927847412023,2367220645020199975997378335032,273243506387217992029409593,2060145022143449308805405741370,116243075389,20852783344124462227777016631529790,36750364204313750999360,461828554846805749273661762,2228553225847193157073919119684,33650536567599694778693,126291426936989628764777006963582243144,102823137610,84567363916,116242747726,102286266703,113023684944,110874038610,101210362195,308311653576219430940381526,102284431703,3773395991840173693419877044568,696981374102783336584288512231770890441049,113021522266,696979375635865440794415236090395668844893,478750269027835068952154462,3723878398533872666537954611553,3070237586602510439716137668962,267200943162201960253231460,2198811231504886504404969623910,113022505319,27747218134252147839337,3783299521305122794240196153707,470287788290532664729211247,470277161668759962972721521,67797605706495997883648211980384342389,3070244840157428127491185906038,302266581756288517379789175,3723877189608053071708579172729,102823268730,461828407236833154376339835,111948763516,4129915469156687636049094316414,111950074241,25151356591633120091278263918104965,3783299521305122734857978089862,25151445801896717317554086385226119,4169529558678970041954773569930,284125610047548079492993420,3723878399419406515654096589197,1881880445346907620353327534478,32616672055589132177809,34536232493505190302099,10304078169458791172989369094705556,696981374102783336584288512231770889916822,37192671561568915329432,302266581756288516842918297,37192960000856571285916,37488324078818037895585,37193104116044647141798,2476152119350389026202514788775,36602664210315653419433,101212262826,25151356598886822673028004585443755,3070237586602492414317411733933,3793203039553154298817187156398,86177976751,115170382256,461828554846790351815905714,24177890131257704209623073411109301,30992789678531565930422283925426614,3783298311641415349487571767735,30992789678531565876414272769593784,30992789678531565930457468298039737,4288379048182891887777912721850,3733781910583041524623105069499,70452816175774495827795735522111001022,101210689983,479958604479581744309408193,70457359891139638563532955323616924100,268405146651481279625531845,3733781919438559667073520112072,696982703574227489305465605738508566008265,4248764971648702732978275488202,3783299521304960605267365433804,114097164749,253228318989209752806616308309103350228,195868859424670205243167189,27585315141253940271372237661835735,101209379288,3723878398533908688737902825946,116242878939,555399979789608892037393522140832004706780,3763492480676610742045980365277,3783299521305122734856098255327,28558900509164714133691705498046945,3783299521305122776637540635108,3783299521305122741453168021989,3733773447659456241663342318055,25475914764209097614608468057952745,30506011840789780536677421714018795,85080734083956028483959120700346536429,25962752021863695313052498836361710,253892933046530587658666959617190629871,102821302768,3783299521305122770042350047729,31289353326164871647730,25962752089563983969367094224261620,22717170333585490824875045145940469,3763492480381300654491941310967,30506011840789780536712618435154424,3763492480381408776077034000889,374776154674522877107835387,3109852885197285618142229107196,3238567213670384784558932300287]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3989562764697134568928820537129063976500600408029095779456819952082079832806610475197700371581108642750665888868212944556504186324900594037338368952889270616643231557622123134793646196178080768428400972698397308617467226926254055988606712220245419895032241972207799064686827778631971833408566693394713972935566137499171035469877519944042312695061963476043531473767433134189924494879498496992808921010942969169715688496526303442822203025308244474236722269649193359597988372845596010168725021683847076838090159870577245662339295313330180191835599318940369065336317012402522555291145183175995711721122859045600914007332624909744717522660286172243021791871548290781434220775822941309669734615800572132943208642009876200520628093199203721186115687192877887524912159970070798441598507150739181786869322391878841285789141463939134871105750471485843153705097313858988784327265322330718642301552109870336242880969570232722152334906485713451113769434592778021849868811439653495565189208250337229269880873287525079013669355712907953133208822581936257768738634030907869056595631471300693634203687780217510938688256071103405243081770621620996224672677740487492413499035957190789580678027451151021458201721336320195087121617093206452846966041702205438275779060336202995966542028351656088265838048175798401722488415853619466410440775839990906729801420269825496980634136301439872359128149044622070115671159432864763018187951704978962939771441037616753332930376588949810117937393930287136281511943301765710351759589237801048460486448488399353174739961058801889276332014584212170086651398666359396456652825033433368519205557879275304251663275312761714873968182745263944877155462167487523827213762174127830506255551537651578598751988545957008831395112255921626524243017135647019296329140988740702281058588053002644514701926181651452880857576440388033524556833675634714561619237338747164621724934572071903385534223296997131148765971656317966309212061589002631285612790778010477099253396797678699930541584447840139379426271856191204398699645773002244218741763502111768462931912522001674051781106157879559637622412723885653340258622720589560143739265652088141133047986038816414126874822005186533718317448993362188356416352373354614381869864765763970491587841005022969811321646641022280683947162065817500808010242149726196158021735997635812340512818688074087180813811346448690100473759331661694995222117438479511661504226757831630526611098031518685476315190251166535282722653339878466320289764336809643754773163907404864066264969323755515359246763713784673137471712662968549285876581448739169887449090962128310682042514761875302362964078761684735618436951821956445068597679117440264461809089114331313435978248346371830322389059395591592171873679236889960658394855902570478637830368495786723158580808361821504108408267321369405062227159544796589518855538374037002087655719665246885467602091142765994374422748662921446559315326871746942098167029696488488445286569698027483849086516887836141748753661640306518165671580794324966716415462499149531000699988496055398755063620361221581012659675415178546892842322136359157742912051306358473031284444783786145514484047899461322883719435975412915751403738947193860756559282089670683020115037522481423112807874152815211643612878465019299746179764316560890737109286541627768205305789079882542978350592644455275135357694804070146156273334568413941509296609758234035332877324569611200145208655011915477861109170259302412737372476073675052778186585584691787298775338431153629222286034006950311520254708671186354981575203248738219507705526868565803336031202824994117646890625836571949535093783657525420668513865243395140874881271273741042326865225064924959921691063235511352693831568179829833083977281038802030014192819943803551319893723497799839490950227184023327722184449021750514026799007355037826142473224786151676612697812543020750744056486570463277527528396014214793057573771622038855388491609921994035458158617276771103033166610070874579571798467642845738406956210628558643193216933518594591212645610558687933382529367951308789739932285230832042363894732049425579498316075856399332967886330249681659348588936885861720503355296055477193842391287322642875426680594511601080682266955748112701481185235882762595096617632724446010069661632070904940328950242816512671964146903397656536523617346204205877070227516993158089271313076507673585771249679578637410797118147266562)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [67798417171261757632956485501488140800,127895220370994013727906730510039206600894300590595,257527913670278155382723078,20852783334452464924625881526833675,1383073708244919693518825412262765475566095,3723878398533818651929728487954,114094019091,113020539412,110873252373,3179184781248251330974113829400,20528274693986792055417305246896665,302259497341767517918794266,302259202175810550217937436,109799772701,461828554846790343225610782,4169536812676645655884194386464,37339633152170875228706,3070233959825105641224507953699,1350402613336522240233946066489203586142758,25151356598887265412911167240442407,4080405121582948001594859328040,3733781910583041515824864039465,696978714916476435574928364172412025606699,4288379048182891878979671691821,116241764910,30506011840787714231125196656087599,388084079850297972158829104,3070273863969513885511768937009,305895129976429694563029555,111949287990,374784861591768861665694268,7700185558052516735533009181359903729332630212757199327807,3624823851101936661010415194688,696981374102783355927101626065837685215810,83086648750900355681845256572353122884,374784271350003903954096710,489630011036498777707057738,3723878399124258614864468775503,3783299521305122770042350178896,70456386216624325530816945786311742036,9317956058027188911068416241286539404453251273538647954008,454574999821002989960434267,379620269776376397172642396,26043881735241000870702729293337187,304674690433802035743036005,232140618113349487755760230,23909826915584906826344,28337117550869238256234,302267467254038449236808300,4576057476125528686,30507002266568192810809319411683952,33649779844097590301298,35420667275173707649652,36601258895891119215222,26861378024972473799288,20284846164662158320711406885868155,23909718829193849737853,2476109802223759500190170059390,305885979580635431469421186,696981373615926245292694270235690526577283,37487062721259958669957,220050178208687569570337414,33059484033738884518536,3793203041324257920268679123598,23909772878986988360335,32321614270791040504465,83086648750900355681845256565642007187,37191554706249824998037,3793203037191682791817545257624,37486702611429177889434,470287197922664710911759004,459410703171527897864082078,10385851581424081578169382155883173,25962752021863695313052498836492966,85080896402675740690495679971961868968,1792733046039803231030173504169,33060384698677232177835,374785156793719442012574383,3783299521305122770040470344368,2515784337298990773601278628530,2515784337298918592861938389683,301058983453581488350827188,308312538371269263399064245,278084522940468074709783222,2377115705658155273129506902711,2218658173032152630233998299832,2515764992124405432539136922297,3763492480381408751883483222715,32174472690159508329148,34535655966782998516413,33945288098829449794238,34535655962384952005311,31584104822205959606976,29517817253581004346049,33945288085635041661634,36159672105764133966533,31436639013189729227462,360275537912893099765469895,340930363327552033328272072,442483380261475680100225737,336094069753274360757031626,355439244338615427194229451,423142632912737698656752332,423142632894712303955415757,423138205676134613663027918,308303831273901293110203087,308308554216915279507526352,305885389230775280165753553,406213243949297436000260818,253902021276796855387787987,3070244848864345375677988147924,1257819624170995367112986006229,3723878398533872686328894493398,3783298311641415378067088446167,30911660032861337989466484223644376,493256788495342665231176409,493257378863210619048628954,4278468282136083506145896501979,4209121874843481996410426233565,115168219870,4129915477421837873158001595104,113023029985,105504936674,475112864947218479671546596,475123491568991181428036326,479956833592163865285169897,484794898125908214825685739,489619974782594029768020717,489630601404366731524510447,109799379696,109799248625,109798986482,282920816586794549789332212,282920816586794547641848565,282920816586794543883752182,282920816586794551936815863,282920816586794546031235832,282920816586794546568106745,282920816586801150348759802,282920816586794544420623099,2317687329479273182044364215036,2317687329479129066854140875517,2317699420803900981371137692414,2515777080644479513137025127168,2317694585100622522853365125889,2377127796244516922344565117698,2456355958758781259940256551683,2317687329479453326032143389444,2317687329479093038056585040645,2317687329479020945277100757766,30255578934535570723591,34682797512225863111432,4863988756925354763,25680894517037350785806,25680894486251025208081,32470161148247404024595,37339633152164432024341,423138205676125801732084502,37487134778853997384473,37487135036140255417116,24795342688717003559719,443690829170483356947780396,278084522940468083568153389,3723878398533530386369204687667,3070237586602510439716138193716,20852822940068880010145651639882555,26861197825993812513597,28337477852030614410048,3070237586602564485112032072513,2099749430075310915933848212291,16876549545730557081346493460517700,302264663006639271734514503,147558425753194667852660090131543495496,2476148492572930182314990342987,162184964378319165392880931968048698191,1350402613336522240233946066489203585979216,2317670402008789161868189242193,2525699947904559670223688405842,5709671416650001251793502589716905819424723795,220051213280179667255104340,220049293773782746894963541,30831778316589461103425851427263320,270825064199759061132022618,282920816460693756464862043,2525699944067294602927847084892,286545674791597047582167902,249913038346299138246847887147439756129,155537688445777277236064237862169875299,460619628919076135833965414,34683139858365310702440,2347406355559875410397355840361,1377629194593401295419422526826369738511213,696978715322273227600782983254887592301432,287752387290192760381084537,2545499734240176183113789084539,94230647676,763347065273016914196496165297295359740687655833441149,156867889997223168094090578797234754431,1377629857990226781118430324823411536434052,63810651965122397204138449283530167176,1049896470536797712518548263820,2476164203885642158507327034253,25962752089563983969364895201006478,2525624985795799388758018593681,2179039251643550627919248626578,155536227646776834082517557187716584342,1703608617503989227955391042455,308313128739137215874208665,2476109802223759500195002422170,383169562539996314090547665756871221550233069853807540,10385831803404903968651367227888576,18256337770557713761610021663282114,252563705030938630862968020451947221955,32764300128355721909189,19797969280835569356268003460780999,3723878398533314149815147074504,3733833902805000251289978344394,709444324539397483572641263129656518908473207294268389,3070273862641348312204681221094,152211291744955650941906393124559918058,38633470998184000570770498223270152347973046113744337387059872853049816544424231868871787375582633813707534701567]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10155159842331376608093796364398875299583883835923072836943049242792800220601026858053678033231299699946188079806236531083032493852345545920348536249604719095734327992666195339414250038089991989807718958584701901318738160566217027397624400807180200783278142202687056513238148541958581751572863215436222270296770811450260982963872867789131752059018535651129677664342389479475187828028176838449977559896931387042642830176869789001110591614267359830178327224637656962898090540746620146331009525110568199826161068546844391659717833417506859556240442442792759529053487378420369240766153381163118478259761067505506313051006145992049105315155284357409561947025350131432530393129847542374944618763837558475747727333592764975262700444717241014485989046078114928020762077998116742060612670567602583939590450173103442531393931897210320747271559163847281516545507323804065420349041272004213951264978541545589266271804268726810101224323069833238976676441413477330074061782099019484485714487179230483672261940555819414728700797645894125925415232694505550328993809642436803396406536515674428885106454133344481195521506194834031012663942011205885698390622774374745030178295493520157637696615892826993530043453339145374330060569523588555630344299932805347889342393055384574827287969468632202836710546851378230882499500788262806963813327913325965275402325670587947674618276619436157622967271167195633161017269776627637162724092607273243717100066971634184978413180446606620462182958185141777767445003576845644303233166643277961462700495775699456264654850314239667726874243969718790276870655101159462924254017854448484581021755500216623568183613378976472813897904343597278993664667767342205763104157255940227898790756543056676043966518621790609762413664608906333679587369163954449689268451558225792019540193757818059606715099600753602839660604148285975510180755760389714818888671351555645664788602708607158976462301814661571071524408940325517138552086113962489328460285277442040090818229184935787113283769073314202585235740527865395567795185363957282112288431540487198951173508400192971911862263335850649161063520934315086223919956846616753552441908130467772046673098846057218084280802637478335059853781120698608223818318105233235787605749526476541186041592449395550003999217367467403038099542703384363940419915543204114155500667014642071883789969018817720591018286964698029537513588433007162390252871169599209770533898569452034441603611668030579998735762043147767465576034146445058809516016529133785295385367501910836819603457064374695691797013804511509280093330625747478033836085637493391570483671908887891378150267164936530374716766115487858687819506130879000400678619963133422140983467623651209132066335278630809138819991228523094375352539643897387017267886644926783839474419389470153103439032186572814782683687022516063887832394030752671425516022174910667239831830615631952585162133257716962793854408433882591110919538740296755879679228238122328750966770210545225468434584362614913573562898623222721338769770885777498468792684484861506876055566994294625918044434287288268378088054161257459230864914255626556981553676229472558627695478159997984305623646964544394397634618898777582402545838666806089848345928210353380111052460361956034236389855517156360755530235534542797820062848374312049564430973291023455108539451700136839742970916985815264085313767397196494830923014486553921474003126333858116288117016590281967793539031388922034894957952464555693602147729739070562868738746570612853624596621118267547137957708466647686248142415292002429828884978016992352913921320154191694790945345817593195899699412942187182318157558451614645297968443363346843352989596084798287399997028336342953825926455956326232012535616921945137)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [26714110365535969744019,2337456890013122228009368130765,3733781919438559667073521161438,264782796933714012697236705,308303831273901288814613737,2456291877425353621063954339050,2179001772729533281170834887915,290175256731989884867220722,696981374102783355927101626065837685740787,218840368692951995351569706,93912096600147226124502935316566279129438774105439,85080896402689045958799755536240186725,1743228743095269751715900167527,2416745504574418062178744145256,3842681951956134581177951196521,3109856503120181183861853427051,2387020430027524740010880669037,2337458098201018016701543388526,3109858921414632362678089487728,4040787420632753455921579234674,2287984024895895360799943955827,9612937585880030404177053209725538007038655396531092526458,155537525879453838332747405843781391739,2337458097758242115736985703804,287759176754973586400646525,4107742508908418430,18662045389796671148174191923303807,275661947511497510402856320,5397357526731373475494443725714463767805498753,29856974723800044570495395249558914,25475914766627096899847911732516227,144902403650779691568502618205111719321,15172906370813698856760166757701020,2387033729982698209565729756573,2317670399204721928679705548190,27451889966313866499488,34831632655242214118818,696982703574217583366856150860193460917673,18174940705654873904148093716174250,11240887867063642683024572968393436269821302196,696979375635865440794415236090394057905590,19554590255807385621907232716494264,628608254103506612568437919512816461300472569293975172124856489405,696981374102832883207163850541287111136704,25151356650877569018342764038395329,3109856503562993133419739551170,193451598171349688572155332,3783299521305176813237878625733,28042438110221288936903,214004663324583528757728714,27156489905753658496461,227305653569584767202825679,290166990302589735440487888,25680714168521618855378,2347411190672011276247318664661,25714074064434744971474952225306577451899612429104711260411355,25962752079892577412441265270199773,1862070986719092325309359887839,2476152119645536931389383808480,67797605706495997293460516603259196898,3783299521305176784648696468963,2357323175976059072650696005095,4090308651047897084812523443688,86239034576417668025585790076176991755377262728683,461828554846816746537981421,30992789678531565876414268742538734,291386101481408735602808305,29856964820279730287453196325000691,2515764992124459475734665369077,227305653569584767202924022,2228556853214911784722152953335,3892234614885201898028365321721,4143813095423579642,461828407020607583086941691,168167626213903181131345639724951934462,2080011867345974132072969990744461946852863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4037271172244527420684133539293009779657668016445009862151859756630420314691638046810869140938710918460394153889009232253660110317340235642277574849900280095262199993249353301079588318361824330392990902358258634169204179361659236420626019479701479060078590248067701252603399203419548675558201999730139343177514489157108274854259703451318502274053948006805480826450324911481615682511470403489702387801039587151148342211936977991101756333832453193281023596683614195892269949285006659785955558342475643222043086102290706626462368784244888007007335624680182045644100773553831274065114121184594600291459494632449876534830461548081515967530229310747657708900576831409182218271841879349189830121773119652250348070063734536589597177947064935874031630697207026438080582106181847051046498473298073158630522575129730826446837398683106697055864204493721001206577438423386289484803461679611410127259129395343464416034184287169082190239142934494675109005713018233461929403188468341230492784024447741094095899846465648216262132635390394399426267191492091989033893349989921821336771254876937884347586856125791312925418110931868213199884743999821337577952037454167167610596540931521202553157735049026892216525619302673353380356635740990979404137817422411479801374846002182257486209055164522002082859108256397495953196255795469996722783226682121104050667923537528443092400163218391815509392850530913445661752606325360312184210321462842998651107055720873684026989704078988022079177833412254826818335251230037122006777815253136462272011198485506714278267810703258421610268393586806999214437057849794899195325698315335937117547470110317019999533667202173069801485700105489044034348084876917108672077395720462624492185266485228739894006855609786271851509076152507900955347990729699510064511750444638973832533260963857114504510848249765093561544292478145071442579276697323244944355104562537553787442828845337991274649165403864807532666033465715539169155088345030100232736216682555060384334421868761355489608495571700533124613224095217878994868702547479055555568146827147245272466576761502498399133828879235431047404580988689195942297868150827145085903698162746334786696268292745664435407341193143722814984805367312388114904701873389337696226781161925838554030761809457851492837130291139200012146113566631406307432129212531435307463760695567972520257044223957005958591760844687944469307713235913755732355942089716980013461825769003657089157300121156921059804420198997810110660657383506334786498352284222816169897153356355075267516147716127789579249384454316700782920926950164274753428400307351861411172155593123047231561609275360776573615118176555409469021701377518909131937460552788307140607447490257190677802288840038766413490082178469099477825944048494710992712847534152677039929788265858360831175147242728894186387722792169668405629099189829821113309173720788835884751718974331995740981048866546502678036333067603071226679521995961181909345373305318472101398388995627187592864914241411380392052893610424825966061776567637544100541063999746643405402816818846245104826962578277633255443204875158733556349041956070030705706898924854624199315338297168930801191485)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [308303831273907890179970561,37634727000958949561858,20528116209849976061403708368623108,3763488853161210035830299432454,3070244848864273304883368334855,5620305079047159135321445132250311042361595404,3783433726238289540885537297934,27599482034482358162959,696982703330798934589699265315005591983632,374785156793719442013099538,257528946742000473762338324,303470489178662211870266902,135596509794256877749766121605765010967,1023693656958577940088492220387077054010904,1023693656958577937670197859300049675359769,1383073708244919693518825412260563230987804,3723877189608053051911195858462,10142413177601617588666006243120674,299849025120701881922098723,85080895838114635599865756829499790885,25962752096817538851015077942564391,2337456890013122232409830594089,270826097397773511752160811,369472147035694,291376655703572692219434545,2505892906980809517703680071219,170823972517887828830719740351494755897,305894981537693609132594752,1663987281658921707677504771650,305885979526585640750290499,10304702164991035805212681543063114,295005647150023188899534412,302264220284781517201020493,297429992944022646649230929,272040631477986096472168021,37488107906052837643872,2387033729982914386746694342244,285334093019179959473772135,218841106670827709916255850,2505799807147490068256904484459,3070166259093691409269766526577,1252388662049933446952602922602210836878963,295005647204103770776639092,74445774203715786664649797383481398905,36749301299813494134395,284125314881608709078587004,1187040492330027617438443118701383926421117,2337449635720280714297320445568,3723878398533872664338930374274,20609315192253432851092488552978052,124297260395041990661473296509381645958,264782501767774641478080136,3070196483124643542324197758603,1238086335248711590374569449102,149555675508627120747522684244203804305,2317695794468569520117130729113,475123491568997776618755739,10304702158946406833337084407158428,85080734133492976262689068722957358757,276871759855834540557342374,33797822254624552359592,295005647150023189973276330,10142403264407387631154403240318638,37634727000954654070451,36602663981589582616245,25962752021863400093087526690985654,299840317068524611945895607,307093871986212386994329273,37191897052389272590011,247857539806734889492551357,2386996253282290156061313078975,227305210955813386277000896,20528145916784141541782600226707139,37192960029470452225733,30698553024673011177160,37192671700111676970699,37193104116061560673999,37488324131611509561047,307104349556640688754136794,26861720371111921391323,3927605124642084572,51652612997558112589533,31436639006588096059104,37340461887071689807585,35569556421802632582882,1663987280330666062377869645539,27156868263103848158948,442483380261466868974720741,308308554216915279507199718,454574999820961199659194087,302264220284781502705276648,379621155166037737070302953,272041074776381591135360746,272040041236183747312162539,301055737187024657055356652,302264662988605082016061165,305891440501511969968035566,2951402603913293970901254084335,124297260395039572367040145290895300336,3783298311641415384663353431793,155537931874327154052174940522367162098,8600633083084024112648552952436467,7789386226204146541703005213366004,1312287004208619690570958978662070807172853,10304672454430092956103678298134262,1197918894166263069152842245457553657173751,85080409565416877166995646704291878648,84416120135610193864954839932163856121,253907698650631607918955630976775788282,10527225900441528598110771164048089913075439355,151546758450793407056514420380967900924,85080733846238899944036504130804291333,15612209517943605191394862202922440310777485062,46773628239745643809881306854939173011306607482631,128617809089700860333219428829049656055407378110220,1137445807864647083870656279453923267145172274601891597,305890702577699229794440974,226095842306254599969642255,2268132247813176961412035647248,220049293881869139562469137,1034579369467819038841053241083052052125458,2228535090779325331316591236884,2337514925536680037839022495511,2228535088418015971499210839833,15172975706337559452264304295024414,2228539926335264039821157898018,299840464750361257841006375,15416364608281867225941056737023784,568767850125938106952591614470014138351862868144822059,155537363610271070953497745215089547056,6302295200001666727576123593312092007256021008831349004139,1743228743095197694121862141805,82218566838479671345881258260471207827063969159031,4659310308905810453416311405666904199751199329770626357113,37488324114002409985918,3109858921414614328486222698367,304676758396687728357283713,92816594558893692400288292804522476468774114105220,10348770921576691481564386137699648059164858249,142243623358550576223581226246453073803,82217763913641896757144336777125150494920965232529,1225155440657154046444208679501475969505171,149555107502112133697378280161702844312,6253318209919110816975468567280930362936539140523751118748,700480572031126584740737768648549569604125982285109158,2179001773910124901887977592743,3109858921414632362678088964016,76738991798911685016038167299531282260972196413661281750095801,127826097065967952656213005555649836788164329047121358749512927666388294649555633132804052,1047148402192874046270255760002576580747931749236307424823346620317207787671595588938443724789,34235695218029872554487379331765183999974713210484084319357868588972316669,25151990557182796596947968609949695]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 104199431932323756496948133306057926823168297985628358186715591589345936925302822515675207953707112248396157525253852871161325060881075955251430548414445493412371499915037632634694112097786616987093704252709434036813273698838026006390105957125597671280346340987046425368126410350985232178838522317225334511052856185434107923990702525926201232432178986124727580469403478463929074124548351320706947640888288082526992377871514861740411269650874946028427829240475489738128655853813869748910466796359313481036287564271330402991567083637920048748436271198338728854535745384211553428469705856953266273710626025351498285847647081805085460300757173473024565003564446519177080127759943416532155866039773090786496399063640206036324377059979173887504465306852806648364976487928351824391162634517657908332117380699586800131576654060978208377689050575335603075353918123656467301622121278160933036405898291607325352431687760479695159884121293096243922855424312437627444892222776827897055491344391295896816219401944211073139320412193255660196759833536742581613759275837326050354604545312441452943328015508278696464355112443382150682258225721087627914764471363515069004262544815726051727964277103929478858892697310409495763152011767162238771681571829826292821744098143243965402387907178278021803239651171332252464741368914534906797210479395057591437786810415920830062073665865724637612799382171766131749985792148528100156464955601762320131030491849876502612490501343864028828435849925842540229813249314714666141568743231931322951101778548760390780926005983379258876431509142142942377011572738878112661717190877191306085230737761924149352953459626509682972613015203670209834621387195666643338928634927628229761639752976680899241791287224846856523349395250469216752559214572680574756036829064145531512864290204661261371986970605016101260101943151192259151183555321493055114976338484750527786207233083212847423257007074315669330568936027107467566184888219920602090733503900161555697963777917040061266881161728092819408232242517711793853720662823116949067590215026010554220421562270634669001073950930094469063847756457203291425273164415251777006521853049867640887707569616288453899110541446865608589082261520465371915975745711367582399232725383502862511672971521275308756879220225244458503951645115571973052696722545051093108156872986077798791175748405915101524668650104232480364753805719827579615834851005653530203678023414967202784557780127682561033447209449422770327235713393272952782114506360780634362627385646140769860999040682653877953189184314630066016534238067422453362580793782822861913854255512893212472163114660981501328626672694011186334328981857426831957582453312024636703745436665192404314033601802877356123819188629255440023581721506774487982495754258085413337681644469637833561454821795340690728822599693597922300036082546332200042205016337676250989590678613631314601148915753574289129178099541664160370888434492400445594416624515158462436811672845275871808153051323761089754311652913663490147870534369488316504990364992927112078340146326966896442315903772631690261682288086767712982922319286235185113724766492786900444098153583473660737159331688620074627153986332397976781385096930654822974257989126531382956850213217905592415407061805863298479505102181237182531396268297756067324517646901983855633799377558316067389640346106272672185029035508437963046851600278275699500271555221654426163671918723356781873468952888565141472736917621554512921504)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [284121477454383237738666185,461847149182795861154797772,6302295194155570931715574750925689272771444744966147676517,146890079366030557442249367263327885685,3070244840157428127491186432429,19067327102048428221171213665704370,150907894869622587603185731867889738111368883313077,6302367041941526731216553496115552956296852378969967434174,3109858921414632362679431141824,18256357546161547930448517523708354,214005698540230377072761283,253897638971610222615902247089513699780,82219369643528746965374291884673048292445018921433,149555026223912451895785702149456140765,37365772658945091879272921117957821546123999542613273207839200,1904763609540582135627281904314880427438652051814924226934517126646672001333991935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 66721424121040773219162144114927938126599540567067301026588778705664019400056351024507888317993657645246712528210089580061603888430115111952604155850510137267449914517977698469087811957493917868609735453348737094933424078300146984528719699865712662556427869476866775848823119510135950467874361776090470333822428669749394997934991701519552516951881945550031783541296983633485261195710429563411948746088169371657229010664654440352646863351976881811917134258364757684255718841604133999471248613680513733136610091313019097146493132273901640280844561742385227813732813915669598069145470711837484525841141314386863522390066127030272017949912938572275777848259928394937301446180538633564485196075464805712730911715682493813277705909933633697606738995981299326932722884150936336707608397455759150135157799142505714572082147088459221979026206723728542910465578394698065181153019324177253067450459032273543625559768816888977624565535492363430555367470387987162560632328897850617778680975581821897438800859672109557740090769374713222466298854462783027581244012341233570842051708463293010991186966009518502645710210625301739725219011152313316678924079582329890729326304485563795723440900509067471000262190827367529755501387903560045023061679626312990370500259523371444953557416363629899481332235229544270322071282478494969840754341012129263005092553741968509978585398664521888374404762494887099341758394779897052608557494541802417867844493599203403899242447766331237608423545483555778642368121722472309374632472659713516111602520262522401674673707096140001645924729485609240701623493348387886502541084575675394509805578100976687838254730467507510304419385476158743394035811498858267819039502108397025887887602129398531707554259087168410327450293622127559282152731440526388347502464158732297071235083724893591556834853660320836216988905299643050905404589047278567414296335113195776367281823075001763359734201179672399298558855577133222555103470046547173621780362423128510504851293938115778441938967361676353649826822436456998640509303321889181569407764062618024030733778578290670475689713785682243024774924027912689973199865017155596831645473755366486510527012608464967165496395275514624466649420876688001766547149372425502507559131307691101138587757813025583863048848805234992793976386577748489814634498377015711081686909393703228687587664468144254120238083112879054484609377652735524817111700059096530835863841140699347610708942658896124378008938614338779706333993465867363734720797816045731083373454014973840627296530290921907393043529482287135358836018995096009608373493859833922686496135673213392916356990274516949059164840312159237166322661902857159299560692994526601330132074960650152024240040534345751932525910199339177332490910563345309333458569090683084877665205044410591981916344382170384997935319318359741678077456841759337028380005084894586893178238067411894995803887633717581850672028329902424460289478616025012551835213)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2047298245255517294055790867933772645669397,10304702164991035156725125017770633,305895277099907959672281821,769323143817775160442369645780816837591151349779405552,10385851542738602978499239236573963,430393531643407235837729549,305894244640800547561446159,19797890041790804217986280237177618,299849024472130763049442069,35421207768704862427934,2505892903733876423708277283615,2545474339565615470362938055456,156867889997223168094144632988953221922,155537363630074483623923312809081051940,374785747035486605189782310,295010370147117765495495463,461828554846755158048348969,3080149569840360739476366957354,253901135869125508853242669,3783299521305050719057461844783,960849276335010646989219394831348487276977704111643445,2505855422014891020492617423670,1842265156787323341012868406071,159525534553725716498185918089920781115,2505855422014873001692840205116,3109892780929924519420967066429,2505873560772323853564369967935,3783298310312817347042902776641,83085918465290621703733542857626164035,31803828511904716340441233947302724,308308849382854663074552645,379621450331966117467986758,147559723886840094851876444977413495625,295005647258153567937764170,302259054493771569484634955,25962752096817538851017276697385804,270826097595949486737201998,2387033729982698209564119112527,2387033728949644492846276320080,2505877187107096868479346940754,155536227815159650196889953791322102612,203123447468130090729347926,670544266209352282795980644680839685217867098177411930,33059411971728812841888,2387033729982662174168150743970,91354602577423562093195103583209363889705773702055,232139438260495027335863210,22433835080338885352391,11463960655253588488485776084447516775073192907,290169058301530614695238605,20528135976995314944658188500900817,35421784130494945860567,20528145879304637138533734583376877,6302379002505328230541324877030614138559455736622453365747,757356002857521646982460276262194302137141132602383357,168162514501921735219157373084505480191]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5268886625218763971902864473129972152486679950863032981022169779424000272065373291494023553433910138798426155884397332080674296337202199009419253343317449271267896580840092528409792345679724920044322352338212189509840123428251161349615262320688616845236928556372269409718572415933039114576016861826568781173561552684581271944741309368938759255826152357405843194274211594510844985990785211566923006063460974902656160332698876322601093101814974642557440151956206603701632856738618939755324245749979646080005108204748492433285837874232633802755049300365834805569104516525769797886877557502237549605317961668699425778995473827150975664360919661808292832577626253807573317114603490122125924626159059208709972279228924699292043191380799135065237529108907445362340082896867141444036479729155092679570938944148233480490413182684034151068636219190359138873560972245290285514679185943946965381701106467956735182740682862834293729430208860430383992475340999924473557540299339475980488899223599673545483039623939471742776097436242688534760497582100691868255903157480051547358018060246679813768975342134618627772500251978198131816059963154729650179793098186273462472413339976509211213500439135448845794401054829887588341115296573448540137264211458624275332597999722750171937402451403700142138226536540511636944577678667193317472307885773814921496513603500467284043405530231040106264823506383333004174125518894184550901800131850181335192610173294327303251128613456669643347819260133400952021358154597852446424800259115635727240273784494785621218019015797122644968631169375706332230816820640074888409216976247694471005883906763678403570111832682918252422235688955101834810884173245261754433495321528607638307210678350238883581001120140915747158114922337561750652002352659774740076631229300992529688815031516324666834131799874082758787143995776523630169631662596286134226852113163448123733664455826832353575471407663222169522093711874510079346497696909097137712599474187904410323431231133012651863430186800083611356669686215636035317217954708370016905718210314137536368519021611428334022702625079644396729558139291576766021713118601627744436535534290498945050872119687307758732515680881609851662456640708682092216646823674710030828468120023621240397572554752695612921204535928311333528157283907031462853559882615901724042311630867730935816238651368780573477161947534178034684812854724488869492924775400116070016030863858681916425860218757482851400660023211778555891726701838917970048666159397432614666616083864077535516142797575925993371090376599623555976727279767960506126820116392650402924264752112737997032060052278610333486539354046023870609244009706245034163669446790451291776190163925289215625988514825508066516543238344841221164884818150084136718218406146604311470252453076609741208218034980648845266650418789802882378123486469528895145383885476116143818629964740818571987143491324281566281544475905940409649925361001605954454256926172677338378164590321565416254925856202337732856342887644743482351761220134482864135622401355340789285794631788784120050867526794)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1852161422218433069928047451187,290166990302589733560687671,2515714209122333034088376835235,290167877601823504884571303,290175846847588086878772392,307094019776269566512962730,1399409255699108507573785703976955846859956,15603949493767611492162749754346426289671497167899945567067019375612691029531018140864,116070898748993955215154371,150905753736704127701821282953430936052896224910538,19148783571140220876688954304928971,308310915688318925056416973,2832519253416520878227651763407,1274166735155585137285527123814519420493008,473913974660849086315437265,25962752060549764262578407898848466,5709682299035464655925693369731698959655410913,275666523384999464892767459,30587141411496276097635085271473383,2030448969196167534465169661161,2030447760270347919835995938029,85080409535702689889409533987412516078,3842681952546502449131768650991,16950613574683404096775558293548837881446440177,3763488853161210035821708483826,302264220266753909519621363,257528946850100063522168053,1257898213499792219662293146871,295005499630151179220688120,473913089847716669783809273,85075865770817532749033080858889460987,2525699946428766116524559080701,2179001770811017847712174939390,91354602577429544268510364347250232792319018671359,291384329783294536016403714,2179001772729515266772325408003,10304583293725960377582953639681286,1862055270388235384555915582727,2179039251643928925887216885000,17850382531872038398223483368840459,2505855422015125207673240853772,23285474029140240649479316111662353,1792746345847420716211414244626,14686178065182070543226130614459669,220051213172135061398166807,1350402613336522240233946066489203585817881,682521274089962391061284904197256540263048869684714778,307093872184388361979370780,4232988097021021244839067040028023614251133893949466384533098691534114,1306841153458658967574555208856757248892197,2505894105427653510566792928550,203120790380200595991829799,87700625378628373876232850884424456941198032248107,3476289180570295207458482756909,914749455099658364286264472475621459631406,139579116047406914187329197901857014482057622166833,3109815400085126236027799543090,3109815400085126236027799641395,285341177433676756256202036,374793864827864733374979382,45749042318667342388536,3783299521305122741461758975290,4090308651047897078217332989243,19148912316906225125729595191336254,305892768649057673128713535,20528254874854691323609791990078785,1109328481019049873395005070662,305892768648958714129423690,30505942506474107692912768907484491,28042221911050895465817,20528254874855282574207460954086749,2505875980691043282784682941795,284124281611710407660215653,299841940742315233133206886,93912765660614807138342295341231772401392814398869,914746799889189085788320324952079732972950,3892286588954501474704605453719,3852672507697369305907833478552,4011128832725897981094921379225,502896872974859527292642499590550140047910089127042458,4040839403409636916887861599643,3921997159638240410497545674140,3971514761209655621493510643101,4011128842466787790290282618270,3852672517438259115103194717599,3892286598695391283899966692768,4050742913983030149891693354401,33102556415704730955210029360487842,31885611839484597423848291916750243,7493736459103633999481141403508669393143995813,3892286598695391290495157411238,914749459643373729428114477731924622384551,75530207811355952999785152493060537860115417718559742342929835,33748837860481434678014948645464135419161342672554201268297154,7871399994394492372731457935418596664566610058310437772739,268409573870058940658458054,575683852395041783830199967172838699128156480870012611982643208887012747868272018417357551213834438712831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21738851198653695039062973047348913026357950413073354973500270178940116373709966558295581195392822810724737262693545555867062771140396075041591118904803417554173380507203899449150288979557838482000897866390821532985663581845119734679992904325656948436822576876033450302618766006504283415712621093394711801615351611433442534033471160263776113819773831518005167584286660372597716160797487529332386126909324001813012473624031731078571904250373540866062523910081817106841287838853457259078729840477048716113303735095366288582674924863732899654240411816557021668082381329232367228142988028349195668242622734583065986844351924269193221888753026586419825527459722075644465924660834660363612446938370609443130791839248893499020511532349683792804290225479516947357879462198855828750079017039898421762614215345036212183130943956904426413399374003513346617499890486613187447749696369591576361800644493993824492944666065971634187172245752296067996831936482534457979333328178953549003151715970230918103905622554494784700117132768800497832121879314029226406623563662603827989615301503487356984547268353699661003006012042337586402526379048915731364726338727405100898540499483596483800571944733207652118250634390756510141768726344688088887204654938858201378603404671924832046580662219855855872939313695865020399374412802513509112364239125979029186134388002545134890924321232716649537084832850695869744648542229978035620197908253294220009640763363715843700616879742831122061510797070168803108520691899091703925315402142841489057274967146834003711143110135081164904466471374803644820225004572237734242812212397073046723140168456974280739122430604349371551006855084987630890266953636669234388659826920701782297956480742885708385673735257388551078288441568701890895461014643234819959571110611529419360603982852245635296845454247622822790432570800629624737399826057737656405658524056813675373422620744545482821787793740324563039744232713261494636648128503034596914605868853654495495499825520813493811955388679508396786235554430018481405391590505419687657563706070051320372408718496471586484257840962089384491653139115222529724931764358731018738879572969770055241579169541192569444154337592563566770147252095865346184423206388061429926450371596483049702456686324390857398265773953949410291635714127173327087744407634735666855832198036465092849807276794168894218709218422107974336204608306806095008781768001308602970282777422461530676902780777139188347155520946380539557560092809939019588049678221101765500935775888008492090803109139717471134231755557825923700931987915619816715854277165838849595129700783377982123643338762139877059915021458900453461065203544231055314229375410869342278608006001721592771852384622771507540336462334387460610340035543817575007687886089853553252707671205951519138121449906148426664435944637572594843452840229999060366256681316295974863278537695484488860291373145555985319917938369340841929521985748843371801432578241691193937526102750576823204828084874459976210305670377669431405817943690513371987660869916531070557228398928916939244878698542391330171355749102131279437976093292254968737062679661127886262465754461073008304475584591952662812288892591674285800267464601589)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1862070986719092312114951921314,232140471368281353145556652,2337449635572706761707644034733,19797493857452180357076884233920179,7493741914255329007830958923515170754182454973,56377825827973983313598,299840317266700586930937536,295005647258153567938289345,218841106670827722264288963,2505873560772269786176901357253,11463960651930518449504674724271456569684926269,2109703727635435256167126376256,28558900489821163078004112812973890,2179001770811053883106263670596,3070215825937757376390993780550,26861594019615182004040,26861305789239030292297,85080734143412214383964900943617302347,37635321559668350361420,2525669716493504679048043241294,308310915688428876219195215,1372142135259809598090668176518852121993074,7493731031864753753066833037564560264401198981,1862080660191720613992047615878,2456330566888990515666221801366,696981374102753636903678039636835883294616,11374398296402021657750723041518951373701652377,6302385009279421833554639444191433653629523229151784607642,28558900509164714169720502517014428,10883787349875775530180547668575841328151338912,20852842771282268052897047068254114,310731571539046079854026659,1733325223961614385396864786340,170826487982345560180040133796414955430,310731571484855542249889703,20447085561906633660997556066197418,696981374102753636903678039636835883818924,222469064811362123680358317,3356901735496998160988791721800051985033377891071739037493244652986312,1306841153458589642932355227561362897936329,85080733578840224238141605506566135771,422945898267200039897438115409631285541437143188850822658022187002,120309170709970313257977416943739871229,310731571484855542249889790,310731571484983089895055359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2294755526813278663543204229706542612039919646696171176312275881646219721314960585708707128286675876784819624358285771115435911117364503548294631538333172972331117576783275242324009728555456515668600538452145112168775380608723403734246437545805756417116028261109102764009824243090047646640130532880860547341195031062290307080285216724022542578945713649182723168764371482890137416577097497642189955711034926687745115002737448394594042057732003182867716251039829536826588544303319939939825227691024300780666761144647821521972813688277360319996072276504014134563213789219479203766512393760854814780352822586435444183819536042097109926382669631514496621128526493793136515962568332281038403217660380751093653958411730354445889558894502678355761876563665235280918489002160474629956338094543515746429897126269801744542338476267021410867380552965615846653216850727813313784245981498366207960120546034954240423869991397309668273794370097626721499756854509307138222571284982505149059962080381481173739164283205766332161321043755526676051728447012797264746224536187142863519700659666658820336770190524217120431129155622567625744603139211343820294109173164720408239645234870269985725341110116089398764321443428176600406671509941818891305411146722105076899239851189009040924160727771060729478228122380091376018327591260144805209226681459785374945877676967292023811059576381384630826288618928148924792755812220157601147531700318064864806024957838246172136330490617801664511428057024027705130882585188459907956629563031469065511361615780045247081000785189647482486495950857886817806627671679330369728800962636818652034416615030374031497355588863926254088768788008808852582214447019515834997988755281012481341057101401792655111122739592224143169362884872706493723972340192047645008183761410845470982342998333553225664784246684725764024693290988083722288987082572031420176048537169516266439318992851786633612156980982984235442781782850545695814034795259577494495400557172413946091677241510290560839526322506515309957303477995409654866230672496509896869888240311220675992200694510998896692960413917762517335592567629066962866347995430404843752695979055821421164965158615314668983686123290692470429554993963746600493031769103097872045579734515395872894113566353598340045221344312477240985212081365788102064525883155066530391636923979371227436012575536055360935019297980885578054769154419321367870839192431188996262893090390085082016290811621464365456724425589394032164317988187566744742594181792010210452013595552569314869447250117545593069662325642469182400497168509037646324695148328354317239586554552343024963650774227344537294202191714926710681545806217400824419123339498066221978657186142831229904766496962613351533506001028933228484670083205535529205404085771931819107734753423491417666973616668619871937747468209858733043733547971516216530653904335459110371549709591743406634154780779167993932904506280226578500171342604391539612365337009812519709976486976454600507361997334821439003459073693076108621671564557)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [229721881895335532666101857,218841106508680543764783208,33059303885337755951267,3763492480381408787072150282404,89162127103056275792948871686193329300291007553708,29856974723799454256633254908502189,16949807849846022768095921605087410016044851377,189996541044510503991830391275003950942180790671793056045361187617675797052392464523927734,1274166735155585137285379549861929744081080,2248670961509874850176664857702510758207683,18499667235662476670417514005668037,730416145228269680397309258341300018076867249587888328,1274142142814951492506903841412288171221200,14767386937803673049353872276758791,19797454239742965012289706416414987,307103759260823717947416855,299840464462251830116393241,301049243086313020036260122,36562279137843780641872448648137199532945209481351987700441414,769328626411435174642815921459664647280770572820423007,10385851615274890025139938101010784,93912185841239645342140615412556719638747416895841,4107749086650343783,1663990909469398235086463443304,14273696626683622885529263371116646995229942125,307094609675629017053274479,33059159596418252710256,257527470606111626542817649,252573441568105699873661650736127025523,3783299521305122723869572931959,86237161101480141141905753278516385028871327850878,2371654504436448056326210941748157635375997412659842864686802855942180663494713734,22716853391916786698027702912459151,502895776268746819076542077066179230188908804988674456,6302328118864322917825324859848279973084831682178611159455,164842121790527126671932090932992418214,502896873064084296795560364007159652676395892986552754,2456330566888990515668637721012,2337507665930563710560560652726,2387033736033464457321937740215,459410260377588336681722296,10526986316399397589405209885286940370741240253,16530282385046878003648,25475944474770040463735069931807169,37635303532075701674436,1236260128716436345514581441159290972972379443826336200,18986563948293457484571278400823753,1715106215930280768305070483389440180625875,2248670961509706490331322045985120718823898,1125473186451626883978036085197965059662990455236403687,70159840165987145572212436505490092618910787641833,13871760494860150426920839419245234446411768302,9220067925817678120273034323798981175496781030680702001654,15603942070403397616548368168954887855775638160249395752251391604477589849128415011321,343799288094150917332669232268622763763355104138595835100902811024025566781951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2042265545668444621650780421586132775900896872849415899208095445782953045386816583717806665276198153259441873063156942864896788756434670300267663059329046617550868361549193091685486423971889337187107545587680354821711140552740946931199246923136991721350879749155851568746583992170906464827383742382469745560390089709987454379750268383217675157463247569153472944362277449256693797786400619337479642404804111012510559193978203701574859733168762868658601609623570731764343807302226781531865404279228952187936653698317015891877051047546198643356424822410477862996615442922928867582382908497326836375173526855204117003169968018780852906579871846534437828416931579809984877078960953024478141929286855460748822483584013344536581044869751226781350190618905452952556915233521983523985464915386425487475845078784231741832625250115167514122497595534634706964474432102034415177010839127639079268730694109919778454047229087607363025262833269820199618861037406009156326834479158629246235824411265043884350714984305044323358791515747042587744239589500571066711420104778028146456479901357317843168338968410673864641716986226491271254734022236499931155855446287856500635551270584142494581503605463946250543313406127146164391753793596072430113397544170901052101361285275384518736589712325737870422484919166483806814818879191195363390975245690795297919625103370395804384409083990841416684308504152108984240604330455840089586870437540668548277302430750238788067644997613460670228086215753183280179287468955599497690390126411911593617967769395146525777294306509473096122079343433216483647765467487611917121004839214608256415869873902640089688523232003776417599404341374618940093680240736239226274609117387621498749297535165694490335844898240835108241781719663649196221222103724089244334786927017700280237376970474725958148379422656968358824716233160839598037449793204860788189650005493167836687117547619409353865330594872403817131694827737555215065959497553937533252271181449252669485944495273697558063482200943776500484848362597592474060736908041082214717205201901009921566961937483341601375748822056979401705096903757484371667832715200877779668672189003807111867047031926900912685763981753321276322192946424911596327433708760106169841124340601682324915736242409173647035743012375614538288045236993292060360568122762325914319968290535849664301973268746419252751263247499005769436138749541227256162404179426162907077734788456113415743121779398012591086035948253556427937180955346868477493257346385769525283088426004733973977240286616729865394099566979178288446314448075485314908867590005302665043833034316708852950223277884088677658084394326651500170096819705958200717272516010535193448744397074719648964094355038830904637771207383233938173777184552545170159308575679030236935811171605829898715123596501830829970153159975054837721147275459538839153022172009371841430691677604719318481678483001262558045578014350647846217285365546553608814597845714593631298181137768856769665532956061376114294646153853758640112565962345667895839941299016823522644437062144165885289666248346833627107428094)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1862055270683437321935680578180,1285030514753858680028364045002065166213824,11463960631327484514838478694262447135339586290,11463960655253588438966964406530974220385788659,11463960647278220464257469169108131858703721204,11463960651265904451612216787819553039544754933,93912765562613485465112017863779885522602262012662,36749967916137334842104,93912765562613485465112017863779885322491145757433,31436620998791220077306,272037974534283957713117947,247857392611126455057883900,305890554174958949322236669,160191284693422927431077191344746406654,146230252492236415730088210694038364927,3723869934872273547237672100608,3109856503267827205044978918145,15416433952269241792575318232867586,914762751355424072202287768971996215517955,10385831768339709429784969992774404,8276074915343749669611879468180229,914762088850677948372416124251036289540870,83086648671663730686843616574586233607,33797804233626825138954,37635591797640520966923,2248670961509706489121953486469736703075085,302264220266747311642551054,295005499630151183516181264,15612046167785894008101201097518173192289133338,139587233524107021248928040063355519183711330738971,691536855420246821218119108112420023608115,93912007195712624563627007646152050005587872981896,760308233443901561984200600576387386350048853776802699,1388507593265283681690808335955630230872973,37488107697127642932112,1197918893679505051751345317218886806086545,5149859945552664887924890312402478969813153602025823686898201175827351,25318235167266725603215878151378457496696426370452635682324693083194951520930778358697,1699078000560119940231532329506365231616176965031612422084853992128480066177201611381595218874,168827534157852960643378265113278325706,15603942074926526048459491606744337889701276217111844965974377258724116703721953207295]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 51145397129495388734905092144650829110553339325671292918433713139668318356113130329690053516018953795525023265614571396985622033024817460008392609632744824861822915111525519441576913095031391082030302355993956509268237940576653884779114281542445117269633121417719154693350301980185809310746995079535650983754839497506169880715746922371880650586141005987678486461966158467937237335754814825566661985156515505911344484226867933181248897314513072964021627694094918678080760106572451070406890071458873830953675978353263724596520427977019782052999282305341688511237828093152996212823145716275943751452121633959083943688700336848017059639998372614097441858978664689664894415465060503681432551380152223483516678857127209789380463371659672308926582020038261683008770354585463400260191642579934977922900405511602540002332399322207542322590307780515135353111110739836374921769802837282795714355163753175592242531622735053836282591592096852568294822560212316626692501353420925058191589531308190705607310025650162537596637522513586874160616913674189482805572001438328567184343893873342545632883112879051078413453914322570400873612232256197191705727340184165019563032804685281132170969236904266381251366129490099751453487751253802507664193068828385868217141298969455090904593030954906987744763543565978344262648539443256622821599178448978305173760479264342667196818213899433916100929809603862028689146964481266328179026108915094704313822507717005433145100923363036667505593805419864932556010749621540608916811731750044478397815086937994088382810045907466005537678422089621702516383867471643411133199044230398552577703631681632509541512423091900513316247965164205580461929065434212759937495299761055617163243132071609491853150912556587778855838431415845428977831570882156864153123448892405302229159748221044156725559837023697969537664970936449516145783690671905095374896900092479529549341860033646338776755167213635023816328620557332366148192302113209567420592939718822464767060524434267996082838186378249882817273253423997015665554603379402569214137030637392817798509975602601969535324061393052938190559986709047939795481949384921356687768323691579553034531492941456258789949642403909956484814496297892387640537439618476732241283812894098391451291991530827774859937699220253945331644502585330464317172914066181526282865988622361887989693234092696689139773917759720461760987849726962476041513099161209953116114192449177826488815982035741941361242358084540531601881728626697868759954901881960465207265579159205456800694804278508837244047453717339648367041423908918937024237018980515218357953231095522151251688117905083945745755775576271130298110963889568487889922323263550871909447370891387962580924720552912367059345958796856961145152226864471049218639411009311545580288833497828896435784206554647084150399618088559037210089221112176982126472513415162681311084419838311552969148601078554205740341903916146926691698650666174931006650854678362482444366085608418093574789828161522914985331960015494115373135712107237676581144541)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3138931044100571780500984018766552178211934074235711267965,1274163414519811667784113693526209504486628,37192960029470453769446,1023686345798903406122145866152624929383659,303466651949645713753875697,10884005153190320713434165346983912170620527860,36601619197037461153102,127827493537127978841940116030243220321062796052353356341847707701897101482011390593213787,126335220174712044168555224169937605759060308082948191707072388698323827316904899094914414,15421779811912151701882793386815910969440718945883928304086739683269720886863062771088,718420867595856666042280543168457779468319930977625493,11106762131429894807260706306180412545797727697,220049294332229100688909778,6302381995660458471328680863539771324350312534874657138135,4468072241212073433,164839038735496214628962993873603536348,516750705292066651882992755506507499082215470410897435020286993893,5709671416649352145361543536282044113032619494,696981374102704119302106624425839918327271,51628794549377975692242015097936159424771553273658986319848937,422943084948504376870846587682293018007695914418673739363498862071,618772793472691416786367031609137601261651444444943487638891668991]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 41865038431953261822134427538555395113312806443169297118497616961820426471916162274446037544243327526394254755912021797939021079586704081892311131566285093766360301106513776820935830958090925177981121974909144481476812908686837516856403233527420381523942503105628341661813840592504925307575466491981853762228067756007966326022501601960389445054631400405133727080405691776591622456731138260758090383154400461384340184520273125272040343911341853086288133984678142785836596241436123695236997792049413020857005016553501149068309872637614595783961963739665700541926082955019295155893412393191218332411708043931557837801905911276821612152027717249433519916361475524416889494034878832847651644687279330874262474209582456422233097164097235949218295612018516382436378554016319623279389027977691113505658490737203784578140926119079511564385119932247467607205786155588366165744253660394323623231374988175954306937030572758650372881101987303471890652829912116086752931366745190855219318265042594387169032103735430965200461350201853287840207591372241988747233462259829866250616324713913631879504234175088533349868108626585275534048382145447069001059419792652641636119579955210500495777749266141948469786276570378216440396072157848273614658128814545701624232466741831538330148517793398268325470920029872076802782745952283620877177558416792039751311481450918806011117163663087053632965685708540953449161682759690329160574936289444544528014321091430446951404429911824714596208731488559308357505396155222095841208528211483931050468463930463733951207963163598248687318275437656479249062444284417899271968990145372484875615216636971773480197555026126044377460230281751615566149201898854039313597582918612821083894629554232809566734106789282549975691920906886286158168263261482630482712107724828714600225264190023546172676087363575491550681894536200635324072502276460806930064072833774676545600249604458683344716036982582652983265677225204162433964406340008850909553937707716040505375777939839867210269589133923594029091508095886116815532356768038246703118765009085067496142436483996697566890990836499753974732080223440156274016772872918131034047463991162993552330647826107150100195899530668305694372595636066371222035190760826659469771486233220473782728411686141120438219927810001112726248823829060048778833254396544459078561566666449822215733558284410709034831604379218910727928810360248005153633300221249035574722113810280872311733663363463591862427223585610485606121730364477148783958851967499978831292665426929617013555714718742128756467283332738708152564267905296230924743192419269375306094460196941250879111786757974192157463222450525602654685264016941624404374192883533111920939544652793725859692267302599402130433003449331588061175760070686413132130488927371187978938285132273304969733965202192025735062153860981243791522764830605007363946043402226468)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [290166991725762402598528688,232140618852133339080697678,165504464227879500957793645576750114641,19797979183146072394007623774644063,93910044675689309898355870091814698037124523108233,18986355933256738845934364793251724,1290486331873992910331308999360639852095373,286548627387671304760993678,1328613910220363751044945446242529485596559,93910044697468046644380460010460094636325598406546,696982703330828668123036808334367241250710,51629113476070829378069524637779156418071461118587330823989234,51628868255848645702543912785134255978451288851601492215605247]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3035733146764753577924510996324134522838984321204013802948444509529480977750388744859972797190586167399541533145511476001366390869376166063692285176855436598673992298962269450423767222711962003630253589931453896941266102129521529052253634835124277119008309145527610121486250955135695805877767734484138875588478432880693924345025384020662595078856808398620094300779641522732850119679571893367762576859161776946312129835650770526775418449759472939563860683089856824071826158713154420918982771555742786480852916820289809363777276034564761870712867261826579045370860711954052317986138256615892770143730842384478903938530296705097842745250502695400809108804421968162055660939533308692411387222550372700687080783881996438164474199100070301145896301550128254449356413077190686622637124800768943906522598994992752071073232253693771281406933310551092527181707448660393248911069405177806611724270451973137642412855020622911625363058165143401986324994433094976675254887890921626583721514410072067556943879009415493440854533619538106807622108210572512344181297272187539297413157917590121098033837735731816079902200838844338719952063308857236724613443470243840358612884494867601045374904772994906264075426553772903402400445370836257138455972237482938039365486407882272287101529296752062623134002910587164359660702347009598025422411869563036485174849561758217890940076732499447999650895418071876176940181312219650721336123997137103527297393021486210773803410061403560306654141276540352004453911120782482034705927413042216331122145757810743217559844996493010550453204141718242402605401434754902840914159352047175932322060952065226219167171938367599910224530605041355255098823913929194354696945987677212585100751255933041328248458483340185079975117514523656147506123067612503679773097700874090859715314921123839117980025734601150046906845838181203692228164980278166388590431697518911966564348904705552831390324510373214336222981550040473423731673399248814571671103098238015954683013717702072214278081499830525622324986879164728861670465424894111063358590274390910406350119193690970980794964666936394767859035902300604624832649365359764829586113221523407530783326757210870639006596359654169300843091245880730408183702771477470472531179704817150376776461207253882557538648415891173038636039936262986927056226696540931797929151679637802312078753957610724322017978759557035203522189143397508255616827393456720120850379856571731933312287338802055516949482748567877684159323016093614339703485310490345817313939188459410347734737448917236192941064404975532980926670414235300336863997499756030994317009306738555565076540366778446500452351955613163793661846207060819108419664287443908403774913101927490519613398181199540277821553849672642915084116464732606359594241227641333506795354192042056259644116896254305899694306452620803512009582918985454310341732453625153419103274413252198877390538751065075695024849187709771808236337875172514070589)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [291384920349360462299769224,3723878398533872721526152505752,286547594045645037872884121,3783299521305122776650426034587,25475944480814817207829395441789342,2476164204180808097878546819487,286549955481081447510714784,3723878399419406447471489755553,37634745028551598254499,15254224195458713541794656292776356,308303831273901293109586342,3109856503562993133414639053224,274495966981184685871136544758338824617,30830530399284500837738257286867371,5709671415984737790900041144030294450558183860,383169562539985425053913739992918777233044778777979329,696982703330798934589404045295049274862019,84415957876310391371615899266912561606,10385792145795528748373012304931271,1388518230497209830032462206716756895017417,85080409565408413800796561580231371212,257528799168047884085930445,1399409258700954646515804251835932865735118,1399409255699108507573785613880743710435791,170821376151596831719177396555867236816,2525623775984482004368192973265,228514579263063391565261266,10385792121616717280243838612187606,1862087914927247936883016477144,1399409259268862115418051023706455901743577,1399409255699058988761369719407516056824282,286549217377131292467145179,276870726603950612681075164,228514579497274761444338141,218840368746951182229187038,19148456733208446805330909457557983,19148456740462296943034234454682080,19148456740462296942981457896548833,19067346923597937600145199618861538,15254115247063554687426646894717411,218840368747017152926853604,214005108244463998832224741,291386101679556090804840934,291377246269623190708038119,284125167019403718386002408,286540214645388008198777321,291386101247210526577273322,291386101787642481861732843,305886127100516207978359276,1399409256753843324565243891136996742277613,228513693819347853506783726,247854588273604686532323823,203122709346136952289896944,226094956790470441883150833,226094366440605892532775410,1399409259674510307491084432185400927463923,203122709418212138513869300,247854588057431904418540021,1399409259187732477003444342010666896599542,111663427720848277073769570917001865719,19148446842987497201778520170441208,155537525879447792523003648965841529337,4040839402819269048934044281338,3882383077790740373746956380667,3931900679362155584742921349628,3852672516847891247149377399293,4011128841876419922336465299966,475132640253235043298847231]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 248048528202512873290817485440261866221718781562399152780584578277958769806470787512053834329346088050596681757709619086660606864591928080863427342679131776824950916766692938584176111973585486233657098656479743653900053718505681119704570206301783966219202558676897877187444798545740900866603814916445304286870336732398331236664694265100362976798981487205388948472365120438280055958904347171490422293548711478856651505590155494198527128893759278240379639482029975585787317582692800798105988586440528846137678296628682620491279980936706869888763032236011019006347521574653194442684806001722376688442993222141927276275790110029150725397453218423476798495701268780117929789781751163738460198943047708848603702164594987302546100221801211916089359086966095162855847183043606378163821250243045306595901551970234228572569390120347289424046403465317208921289356928832624223244235811178130692457838365210375307570187200811861313198835931477971952001109792582554654812257330763273067997128065924831318879952269397734902730570103385206046444338217680902342803133691085725152345175630602815886073195549142031345205296180515647337628339115012860520505279586474174579295100918123636818260034333738963464392981266373373597691623628872742241698548797539178557093889824256588341949557764640999017596311529024564538083000232678460237288904873787832784138656200277765873577676207032491386675910883864225883429146026379468609630512600286278832494695615030264846171143797533203222364281517586755426284744888225402240600254741508804836076429697123328080287662920503068843974471621338686521843936408957045779242187862143896209032115642936501563266695767154066778785756348301834640066266805584841205896593508221418417106313801694301308027002031342016942732856057588793492744397971974471922746364324076761199729319582114383154045826073320635941933239909648876610334070294324456841143617894630542730776513858101571273173238920713755609623570651346845661274906275081689742919112670347892562281234735919390791780832856484134164162216630060493864429390809969778241857634335547121912489282309769780127977069046301508898062148590218791533991772024556532734352990871522232379052663672969115635294802507670706535834143831940754341342223020584825061489926878680705987935954003889354825510176967034752752973577361070792275089084519510790522933475089217907493124166104609227174673891470180091443161297732758238379975196711613697782541862584826313858077974203285473893443790748991138845858423159149880389232894486909446966679222109471602727822670479440664807782833142955860390260266060523893251368186036555451337383723153192835845058166592905632495359889560391707896813841862968659861085457728281283658264277546905021648847185578317823925661190523657852002477857671015952999367404430007977411914408690192327018600738584583577221958240027985396998473511876450767276500429484284101615537200057496965987051409787751804447688668610547236382900335822102684584242592593054634556647130410235638361451909428011994472636309541033106885643655887418483785354850724145795842745200836498766527405817286832886470820468)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [470296936974776526600022528,494475453367069110094146050,10527225900441528548588333299004547027050965507,124297260345518342837520397881125906948,148890817993070028127959239688876993042,218840368746878614461753875,146230252442715186200460403279880530452,19067327115347054868698093550053910,116985694993074488074529166565475363352,2268132247812996762419143649818,136261123732725795948880496476871207454,2525681811507373230873046690335,19797493857452180266971877078215205,1372180684170355853009077996305139476212264,14929646208588257314742667519994409,17282405734701699701986784781281835,1285030514753828967048979134728434368129582,164841553952396167613206405324914043440,18986355933256000886086199391038004,20203548090229403161795052094892598,3169277630613869799247730158136,13630789516704225927292148277979712,111663752279013595069138603671012059713,9318075785337579123797206415869654255274204303234647829058,479968344648700631291537989,478759418901152393321523784,484804047999225539195054665,475132641442308505797405260,9612937585881814501907884798376034389366322904086359190094,4040839406213956415430910552655,13630829150130953333196330930285136,1125487801601826444265025146202155021728800568138541650,914762088201947880406532275805584085822035,13631017339982825448426382319430228,111663427819896780467443807188530506330,111663752338455275187744868016048712283,13630789516704226035391739112532573,10385851581423638838244436716857954,13630789468342470758209713135037027,111664239245047244425017193807754832491,28337477656300900821622,2317687324165944296694850267768,19797493857452180266993867310770809,85080734083975371739830841334800853626,284125610047548080298371710,3109856504005696967994166815359,3070233959382329738054484142720,1862087913304042560185091041921,1257864355311836881521593854595,10385237513598046985390305850468996,10385792179651207261888611083102853,6302382016852678265651674617054955053160970253428426287750,7493731031866863123669240031487382227835431559,696981374021574437365432512788460351761032,2773053392567967126222205528713,30505942512520507894598563736070794,691536851607124102752367858209905695304336,124962117752136710376476434688478816914,10385831735697826784416850179435157,15254214270175963456093280316828312,3783299521305122719464814520986,1361286997753582499129567998439486859258525,218840368692960791444597407,33945864616756353706658,276870726603950640061491876,20446471524295478615605792992406182,81091264709727376477944521111415106217,34536232493505190308526,10883787350540146010399906079527353800117725877,914746799888872134452489465996376258292406,1862087911828140880508190337719,218840368746979769531509434,162183584966442626439277456609173056189,85080896392756504340593674185050204873,162181069650534073026924064439304202955,1225141483520017378019646659084720492784338,700480572031191917627500264163303123915611225908849371,11463960622687178023682866355737111943586261731,15254194488524252967573570205264620,13630888574881092229810505693506286,3109815400085126236027799710452,18580796865613716936897161365564151,6302196418567233516680259141934249041830783870281138318079,18580549281233080041559261590072066,406213244093423620266142468,93912810125992257836871298292072723222945827400456,150217936529108765067914929207787137801,282921849910707452722293519,769311086250882997641633196034477340465859732471819024,301056475146855187855190801,2466202654098657617398119803669,5068986695604156985610293319291882385590838188529034312401874422901540,19797424513464658216476813689105189,41633598810010416130869721345511252093511876749915749023834079690203376455,68697714047903646891481162340115259156244784032586,3070162632316232565382242413387,26861594224124881775437,1257898209957602933970867891040,3763492480381408793662777600872,282921259470781905940786025,307095495659912849838287722,3070196483124643542324197960555,310731571484824760218823532,1388515571878800519791148287559465268489070,18580866228942576397764409462893423,2466195398625080387573673896816,18986445064940747984921650468760436,1328611913863093763481911836276466195377016,8564509849893042432369527083070680216254622589,124297503833472417758554493420435680129,1350392644126543949844584824725845723851653,302259497323739918826580870,19797483950303169991664352072313735,18580539374084069730187694526704520,8386092986639604967110000320314188750417832841,1938360026545419182852214529030524228610966,36602538098514862844823,232139881090491989483891608,214005698540157809305332633,286545674935613250080091034,1399409255699058988761369719414113126591387,310731571556882354256751516,310731571052479195991255965,310731276336919580865997726,310730685608763657932778399,156864157726811904642989689170526743456,37487819605291029801889,210377887072750523273980834,156864157558443595196343363675696147363,18255832624522057393555164852661156,1361285670310418936575573587340458848431013,156863589631162816617726950237575326630,124297503813665376834786361691121920935,136261123673297420212918445764219513768,286547593396996915873459113,10883787350540146030211783444533616259338873770,20690385396243394936048721648167851,1328618560003072688061276355232602759900076,769311086206259728508069432939526884479355961312816045,152211859682143577202560456828615142318,11240817081016593283683731529252153904535448495,252573766324358365350327731258912549810,379621155274132930663099315,93910044697468046644330929096831018620184679426998,11062498208452303404258849969035896042598706103,628659079673799080498073293021325624758970891102920375375108221891,33748837854495123213282218254553842053340049021024575268105158,61388644613058663191211546397989634464717189950407,170821376151596831719141119268146326472,585862698844299737564455262205368443316425963563810687899782425549,3464669120166142002060650571034952500127344536293137483784874737544164,56522081569231626291180228881335537678435816609535278730037658286730832234781540335917464850086931462656818228223]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5848504808492652856519451310943159652932592307788811567277552005899795718374439869331683175523856716816095339365816134135556098884055076363030327056600180208907558756225516787857931440765054632661549078859700434411591284117835645616181935801420323339020195342186642910303906251923940609966637973198243748294175252302248600748978499803330537461893692175555595223529819827719676021398009885765579179103781901893698888265476052174723708403474136641695761505469980349310603839042987570734053880247917828290544199746842527393946826754923593745548507377880784922476485101515290592627586728605714744562200482042716728270488066074370998951697632057867388958193699280496405134032019463836614865088538338518389199660722752708213145746098228928375189276380364505108806995528274236944403154903027751924278864558370778204578094996486025614320958191300557342376353745285461006263512122399884520142011001970576720953847578766740972267210643112703010375610727840936274537998139957394499153102975318023882683517449849792828397135572492342411277544974699432860713681890520671388032565357155785239681822885908562326569362486398912010939913159456736370675865442217115444528479151823538424712894266074750877850092240038302238092736130789711948788583637280014743309422353690242289562206922138666803157394710133525868297276032325044010775552016872942134698920865682734619742134893707478536580739439348715509000667741811563613903554264303271646742289260808993327763973108628960192018569854236829936517882370107280720374278880469514091115927105394873358964614043628551100369025261131040125012545713779845517405772135975899935750651547930239910198825696227386399957658000934115381326420409389618372512446299504265320393973174447538502444929638446751031663486093669421130097535676375558460392773956436744688452358048007762520367733741794567494979133559689433125516257634353445991945172185383077451311063969206840174522304578283175586733739072648607394692980531148922465572316507791559029170112974660003850852028099808305629609955165164677065560325260092329596665109343736570961711903513024295054454536376718742729077371670411930621993107102578038395271080283603476176356237448625172238766787341307628273202694766324849441525508072312012435457403605755578212260565200265671603231303581276656756782051990453825592306401170536670147287625819343776140713970211265579279780578847058662719564985621399703621351877979838406214299734242419668570186174809684880570770643253915946664107711680640760668810588554801767518916882533376500450567291966675550693449460264825735371804713148080918253392932464290851953757994147158456807838927372785693947939844703324866324597399819555426237557984207993471337564130830707970590409170433426617392477409396146921492918495889787525095973837022689555793963221043199192989550050740229091653789110639979852800093364479232065218103059490095137045652878702546876156729735685916080097097498947449325873355444545530186730841252691715945852134143542197539664809501874077909573138996508062481618360370022200988152101716063579233510120431510947880022157428036350929396959931497688198546499950627018892982018701479700144887733405219871455736796648239750534410257776881321719697523313619374633022383657798282941237052455571874071446398130776869479103872127333592647466765694824411516435996250536630598532000159456610290321574168935601459485266773602608043416514394799519410292087583061725227852487438743932057115128430375900211148785046827313730674842889256206403236644976425921064356981124384512542867562980526538366012389030560104966168873548229983827815071244216362778919967932562774256451647482143656194499507187338727239044477150829130852697273954)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302196416374757976992715043177118635238028453447724182614,2773092081736095763897082096793,422933242207781006110919242818006576138846145687485976741464026339,1399406599920444523025631717438656284470557,19797493857452180266996096667233566,170821376151596831719141119268146326815,148888302786046992153325041928733764902,93912810332883936924801884077804484451300946488676,17282702843939381463680138897272265,769334107622394544013706585286582515966179978845105663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 616850648179771005517445671524718646937675926657402146655313805369150999039638435402692193766542402723462076922232084331247233055719101700186304851830761058770594881818851629127783237521501961919055462062729005936573900365632028297969368622170418160679911611822830331636625450737319560368855806092565798888962947350849305882740097274507407765556046916822214425729614249560911765397188872353823273200571321945586258821728534361916256263996138533746323920568128798081943657403606948893886842414037835213239169895802827786240820028902444427587478497084404868590596510203397310952296577448844391956963491446387955557713628932647390511505325430765254376384997823613689055219691159963840483508558994479387887066011269794452964007853425530773124167864541828596299666987121646776153861493327557236008412259323674394119889788033319134733901065145000318456318550671447400886950402260637059693574753085473753058028941954429266369245970024008347390756164773388727944147591663025181852213423900034502813012496007255716571804677084913609252544349164419488936432761943849591681261235002442620830363164678960464208151840669679425040268172282192955821046086572746289881574576471452409322336217463208087447452082558772351889931011985471099493636409337583757976505822768071790239188080590274421691998871105606434204478730191112930901780357224806036903811362958255108206325043106201075909546396684852409253529241862929320605103193836433035758494306040751922916073863867896604773942322738308942049750396767050781520364388106617220438030066405529372738970401133515954419599731258037835358491610441442171797860346844731623948765991936124171469823379952592640852921888752737435608604893217495865035131515554095029151359207115285109841425186209800486941380141588422713261959585976932221492226291824782341387368309559920922017484904181672747135103315351639009806299400529072064922808698374791248771688864593236093725681985678039387995935075926168641092638503131457587842978007137724125405371370758875031757805408567637526183416854866172108499368934403510143140133184750396608256711688906835701419398789817884969021321371629905937382637295404314658586610278787403182397151205466815495167562553813360405433041533461503985939434619703486450742012071308652671673377790874245201671426215969707777848349957132582464939077311351713806253004425642817866499312607852297662523669800079327473745578609675543067391601539773246411013962977297023763368941233533665696970411452201353394324682618710123423481875292351584656103551347258679684140082814870883752463941695126046682950098091166139766077709520647145027285098653749721763990233814369115191147105249188081434903072070801489340054378247987448032437832628006733185124826777187457042273084959146980294119223468488433956072411588251803064522626638315216493307927521708257077)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [170826000640022878287307606402643799632,3723869935610359491758892265041,13630878600025299305589505871982162,1852177140172747538361419574928,93911650383789448073607212173870590447024535252645,11463966067205292147613526475273676952480001702,1399368713433881252698384316064450829627047,93911471977827859828622079886942808681364866510504,170821376151596831719141119268146327210,93910044702912564515065944512245012308305571196588,6302355072973867842458200343472300303946290539211070385841,343793215757188691665480628711301452287963250845723920510793804018602193727418,1399368713433881245443204427384410468528123,1399368713433881245443204427388808515039229,15173035123832224987834615833309182,149553322560930495146792760970117918719]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 43412528317124206810892544297027759331901856224113439666487783817507457124264722325448316396051330778255254461047018027608242013971911950085017443184124503124805674947986605992054641487517353050493488262122801191031268707153699259798679651846904546676097594323478856509833970917670009355452953412077954333036965275408570693514560521122760415954502797611590656180942589359971811661917016888444780890445035343505763708255137076674145943513246642485201532268454367375644523519571445141679630208550783355139930408141764314368712819619409957273343556899180729334916036425246303541438310746246049020197259767116589940882766682090139377978542655599458949554895343720580788506816764035657150931067583948403240126251009244084648351423393669177237348033731949246965345159689977901313897286923572602282401510492195997682500157978231104854807130048189867266841678997354223798490503121938127347430144377292526413970284395840711901557051118837004682753504612818307634335843626857179560707184993461450804213995692909462189502497849690717521225017047775833787377874450243973407042443324592795873140209676976494907778569946485094049318752958447560137224545660059044555349609019895072634350381358455857998621174213614108115433558685079836253076415551734441329178665707072935235515873339951384007312843870439788693110852850265876896910412581919958475421948539030649445891435232875073023790238100984419699857143016620762471245497694032107721987389835616560441968820418019966651280173329357324694780371621352922839567719891718016381243854198021180845401258215393454683786178185599441748816737809856208105546324679344641002356498784871272566517435538177152902542693950333701346764853401894137037126795444428015310070204292485561395284683515082126952557626982323057495437265509657851102604107019098954378378598282019895414952227031128835823062929433717117401002081011414187631903803431184836257460678367860146305900961994836887696605438412073615863672749476004501246586740439223743512462771589236402445289554448479770755261949190118536740982017480904905302305837673782694844270255081721921492837817910269484249586989881627311321104172735082381403346914461481155862530534670658795440139503320179891005272893628686310561081229325300557908422731970742219201827327869759923647634111142264892078112971100433892424852027686358104589302058302687792361975848376901200427196879209020460120184373668382009989714035998361836895937243411874391099949562117657514060522325733830835790658529242359174066304057498871895899161833635323200086257558260463827738008181170273511329565247504966923598012591003592557498904675280175834852523996129934831197793467869648992330439395242754961039792670535748247126898133815326486426986198657438030472222461317119066124970045791252531787609277089308370652907957828658794930165755493069681612771986443021948089114841599116906190654553780367931217466809045287947802425536100662467345852472030685318133137)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11463628500450355162670739819402801616547754006,11463628500450355162670739818862308088612139031,11463628500450355162670735391643688615803924504,11463628500450355162670730668898894579486994457,11463628500450355162670730668898894579487256602,9367382056858295949109580398498042062878174575300189630492,51627593042942017347524322963259549484641380288973943120080926,9367382056858295949109580398507951627968715305472144715809,1399368713433881245443205490251514714009827,11463628500450355162670737605252977460949823785,11463628500450355162670739672297166213513228731,93910044675689309492598693342565056157329319539147,957903623085856225783459490662285804745785297293292023,9220262484935170618707179083891611170995979763910165410303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26445199317282824363057994565309276436591359671785093524845764260889042273992081056605874620895431593298263037438639943844428361431511999770616475877972094631871258048033361594212470775516940554955751067784191041352769583396516251760119372677216581911917522042645920770686630553232330609266231541230797869453137603060739899635531183427494246671313345676485869835174113485518114237026706832091075698131984024636752083236320002663948021477536172448798478714699592594535158922074655319613593602807298110215304087600677911925687160217790061099350042647585705118697095488799345735329492502443654408705735788276022532988542640827296358736898700860727667210785728669038246753971184836157050448933782344844731968571547794911101354440272728251434188495822350099459410709721318658613989554919911696290740409507768859874225917549922853828874096050653882684339866443052800880320544800612224913656024824269405369990180830680212861693191605262616653467957882365567837611402912832773870804140148550775909283202497508460930334619457128598266772006845346839961898101292691357555079537110950942363949014550769961558781407995287302546205147351222018629088436801868390433182517420448786918024527706329330256084300752937028002480472406504569007522915152334404743253338928874384310086456812686977911794123182103096216135631682762197269127309201729401429140062127192387811620981550183432623715829760781605502849283946232702893184431423480172991751691368311177210384334640464157359299728405865578161888072998959455487675944095004143341241723309065649751673518126723626239337290021382336396884799198176542744580435615572213345366743549966882732637245394295091294037929732842182539309051331334987597468620533901540995497420481421060703050697925319670163072217318090621785353658293773600225099137979874305944738675629409376816570214680684672644370383657135954631462203122039499839319146206093139002180195924795430353594214430592927016587779540222184755283985951918766272508793566454944575513399835385417205628068295116563502861451213134222380022904995360049004329127857477113743102853272664320417704622581956641754082828074617706766348519625033733843955817690245737699046197358154958699254007844530986510404594651512774182336492840885561201998952860305479299577777479736756344990441180400409330948834772885717961207547714020967693147782269497685078764220686247426775740501830846668430045759578120179368967789319792358018994518885598054177520291703025708124184026014761970700544614270347947213730815828495517730890235972164826960598058974032200827437892415829735909654901567473728119716952584165865509224855532216631281061488722135806329451472612560049362374420410912321023257378980530760161626703754553251852007069334962751529700945175431726939344964249210959457371460719234249194293403727760275934195988448510069195973015655635924032544430620731544859975532622312594148735221654844640244333640524658445922164574135370271251050729262067495880647449319906082569502906482163411365346)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20852218768505472621965468660675134]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 63 s17 12800 (Replay.Compact.unpack 63 12800 224951989577940900816218959327188925724368770997004369498435180213676328845662833194788676881695518854365483704275250871090231251554340519728923429463289453348652017539433513846355242691555058894868566546608510116831256612587400978734080856490557660623738408578118361541791494401181356919212062880641067677262538477633635211855597)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853428267100334798664903418761570474129577224323090815647744 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12862
  rw [show get s18 12862 = 231584178474632390853428267100334798664903418761570474129577224323090815647744 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have bit7 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853428267100334798664903418761570474129577224323090815647744 : Nat).testBit i → i=40 ∨ i=44 ∨ i=157 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853428267100334798664903418761570474129577224323090815647744 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853428267100334798664903418761570474129577224323090815647744 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853428267100334798664903418761570474129577224323090815647744 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=157 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
