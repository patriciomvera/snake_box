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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (leaf 7527046280383705464964)) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44532435656717) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 97316511015053)) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559501) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 46730922074131) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657363) (leaf 99516071190675)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059)))))) (.fork (.fork (.fork (.fork (leaf 47832446984211) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))) (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854))))) (.fork (.fork (.fork (leaf 1253401) (leaf 48930482233367)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252196339615170568) (leaf 84122774184073)))) (.fork (.fork (leaf 119307280507029) (leaf 101715631349911)) (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 101715631349909)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119309428007061) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437539397651) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (.fork (leaf 120409073885339) (leaf 102815008776339)))))) (.fork (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 18143888236557) (leaf 51129237069837)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 103914654638229) (.fork (leaf 103914654638221) (leaf 103914386137229)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 52229017165847) (leaf 17044242358287)))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 105014031999119) (leaf 122606218043535)))) (.fork (.fork (leaf 122608365592727) (leaf 122608365592719)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732825)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193)))) (.fork (.fork (leaf 123705863905425) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603)))))) (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (.fork (leaf 55528357404677) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 30239724199971)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 127005338427555) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (.fork (leaf 8486322024707362447494) (leaf 1400875))))) (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831877675)))) (.fork (.fork (leaf 32438747488291) (leaf 96218878664867)) (.fork (leaf 129204361732267) (.fork (leaf 102816082649251) (leaf 129204361715875)))))) (.fork (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926672416811) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (.fork (leaf 61026184060967) (leaf 61026049810471)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 105015240155307))) (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 62125695688721) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849681)) (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827363070096) (leaf 1466419)))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 103916265447589))))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 136901614280857)) (.fork (leaf 9150449853405433495704) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 139100906021021)))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971869)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582))))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 55531042021381) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271)))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 74)))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921869) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 121510062301387)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62127843418185)))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))))) (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 135804653068487))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 121510733439179)))))) (.fork (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 1826911)))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332690018337)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555800609)) (.fork (leaf 53332555735073) (leaf 53332287299617))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 141302345474265)))) (.fork (.fork (leaf 8302034753247350751392) (leaf 63229100089443)) (.fork (leaf 63229100056611) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 128108474179749) (.fork (leaf 134706081079461) (leaf 130307497435301)))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808365639) (leaf 61029808136231)) (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 131407143297191)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (.fork (leaf 61030076801099) (leaf 61030076604459)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 59930565189677)))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104127590605)) (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 131407411994799) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 9372026984762365821102) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419363537))))) (.fork (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 141303419314385)))) (.fork (.fork (leaf 141303419314353) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))) (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (leaf 141303956283625) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 141303956054201) (leaf 136904835801273)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))))) (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 141304224768189))))) (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953151)) (.fork (leaf 141304358887615) (.fork (leaf 9408965512754617893054) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3326217)))))) (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (leaf 3195157) (leaf 3277077)) (.fork (leaf 3227927) (.fork (leaf 3277079) (leaf 3326231))))) (.fork (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3195163) (.fork (leaf 3244315) (leaf 3277083)))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3359007) (.fork (leaf 3440927) (leaf 3490079)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3326247) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3522871) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3522875) (leaf 3350935)))))) (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3211601)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3359063) (leaf 3178841))) (.fork (.fork (leaf 3277145) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3178857) (leaf 3309929)))))) (.fork (.fork (.fork (.fork (leaf 3391851) (leaf 3457387)) (.fork (leaf 3539307) (.fork (leaf 3162479) (leaf 3211631)))) (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3342703) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 12214255623) (leaf 12214919222))))) (.fork (.fork (.fork (leaf 12483354682) (leaf 12886007872)) (.fork (leaf 14228185172) (.fork (leaf 15033491552) (leaf 16107233392)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10200743947)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 12214951990))) (.fork (.fork (leaf 12483387450) (leaf 12886040640)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046790270)))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (.fork (leaf 100065222246416) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 102264782405656) (leaf 105563317338136))))) (.fork (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 95668115193886)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 105563719991326) (leaf 123155906297886))) (.fork (.fork (leaf 138549069316126) (leaf 95668786282536)) (.fork (leaf 100066832859176) (.fork (leaf 102265856147496) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 100067235512366)))))) (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 102266795671606) (leaf 105565330604086)) (.fork (leaf 12214460470) (.fork (leaf 116560447045686) (leaf 123157516910646)))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105565599039546) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (leaf 14227767375)) (.fork (leaf 16912449615) (.fork (leaf 17046683727) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [8, 26, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [29, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 29, 17] (by decide)),⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 63] (by decide)),⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,46182978195472,81367350284305,151736094461970,81369497767955,151742536912916,310099059052565,362875617185814,433244361363479,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,59379265671199,59379802542112,332092513292321,340888606314530,340889143185443,464034445496356,464035519238181,85771840229414,94567933251623,94568470122536,367281180872745,376077273894954,499222576205867,376077810765868,393669996810285,499223113076782,393671070552111,499224186818608,19596021809,27651706930,23354118195,27649085492,57720213558,62015180855,53959954488,62015639609,57718050874,62013018171,178140481753149,230917039886398,195734815412287,230919187501120,230921334984769,459649822396482,477242008440899,442056560644165,512428528144454,459649820430407,512430675628104,477242006474825,512426378563658,28725121099,28725579852,398961164933269543421546574,58794086479,63089053776,55033827409,63089512530,63086891091,34536232497912903700565,178141553659990,169343313154135,239718501879896,204529832726617,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,32174977212080062009453,208931102888046,195736424386671,208930563919984,477245766996081,543217001664626,490439906529395,472846644777076,543218612277365,543216462696566,208932176760951,204533591281784,208931637792889,486042933760122,552014168559739,486042931925116,490440980271229,490440978436222,481642737930367,552013629591680,34536448719079703908481,244119770468482,230925091967107,244119233466500,244119231500421,512434434576518,525629111111815,512434432610440,508035312357513,543220758188171,244120844341388,239722258862221,244120307208334,244120305373327,525630184984720,521231601340561,552018464051346,521231599505555,552019000922260,525629646016661,516831405510806,552017925083287,31947657368,33021399193,31410196634,31409672347,31408623772,33021464733,31947067550,31946543263,31945494688,33020809377,33020285090,33019236515,26577834148,26576785573,22281818278,66311590055,67385331880,65774129321,65773605034,65772556459,67385397420,66311000237,66310475950,66309427375,67384742064,67384217777,67383169202,60941766835,60940718260,56645750965,302267762492004626020765878,274910391472311,266113224183992,266113223659705,274909317206202,274909316681915,257312835670204,547622564827325,547622564303038,547622563254463,556418657849536,556418657325249,556418656276674,538822176313539,538822175264964,538817880297669,279308438048966,266113761120455,266113760596168,266113759547593,279307900653770,279307900129483,279307899080908,261711418069197,261707123101902,560817778692303,547623101763792,547623101239505,560817241297106,560817240772819,279309511921876,274910928015573,274910927491286,274910926442711,279308974526680,279308974002393,279308972953818,270508584964315,270504289997020,560818852565213,556420268658910,556420268134623,556420267086048,560818315170017,560818314645730,560818313597155,552017925607652,552013630640357,218839483159155665702949096,4107749085576597738,379611858025047785011482860,25962752060549764190518612958613742,3723878398533908715133967536368,290175846595386507745562866,374793864665728548109258998,295012731564574974149791992,2416686261896018120986900336889,2505885644570463920013420826874,25962752021863252519119547878772988,27451673835331179581695,295005647204103767823323394,25962752021863695240977312612389123,311907879299243541086212357,23909610725211147211014,2416152840,4026765578,6174249227,10469216524,36780085518,38390698256,40538181906,44833149204,3490025750,4026896664,7248122138,11543089436,37853958430,38390829344,41612054818,45907022116,129757137703205,120959970414886,120959969890599,129756063437096,129756062912809,411265941475626,398071264547115,398071264022828,411265404080429,411265403556142,31289353326164871090479,33650536567599693697328,394124871286943072905269553,33945864629959086248242,191337842970931,186939257491764,472847183614261,481643276636470,468448598135095,481643813507384,472846644646201,481642737668410,235323140444475,235322064605500,508035851194685,516831944216894,503637265715519,516832481087808,508035312226625,516831405248834,25962752060549764190503219527389508,2525699939344351588937154597190,25962752060549764262585005237047624,229719520423821942130184522,110874169675,86178107724,26714110299565811962190,2476177510334501902959958921552,37635807919851809476946,379619974628471217820340564,257527913381994995692802390,2079954478262363281442927645015,2079965361398734984301899256152,276870726549865660946780506,3109892780192054758674024436059,310730390442951855835976029,111947911519,110876397921,20203726429766389912307142815322471,295012141304800008190693736,114094936425,4209126706414113260082641113450,29856974723800339790458176694391147,461828554846805744978694509,473913975381508598435877230,2476177510334555939557612818799,494455678061052546466845041,2525699944067294602927847412083,115708039540,24339961177120204072243441976840566,23041778044314926414897535674814840,2416735834053376898483818205561,2367220645020199975997378335098,273243506387217992029409659,2060145022143449308805405741436,2476152119350389026202514690429,2476152119350389026210031047038,2476177510334592010144664064383,305893211515041635553841537,116243075461,3733781910583041524623104545159,301056917940763964056211849,20852783344124462227777016631529866,5709682305685905030576451060872606052309701003,291385511383846930658562445,36750364204313750999439,461828554846805749273661841,278084965896596592349352339,2228553225847193157073919119765,3268312835528038054057002471831,20203726420095426365493659035701661,2198811229291259196762999067039,102823137697,84567364003,116242747813,102286266790,113023685031,110874038696,101210362281,229719520423821944277668266,1709784646780773366659653855012440492937644,102284431789,3773395991840173693419877044654,696981374102783336584288512231770890441135,113021522352,110337495473,696979375635865440794415236090395668844979,478750269027835068952154548,304681923214942141158134198,484784271504135513069195704,3723878398533872666537954611641,102285480379,3819501137640591805,3070237586602510439716137669055,101211738561,696981373615926277934134157719443315626435,232141652103999644434764228,267197401387339808018534853,2198811231504886504404969624006,162185370026511246986551563982979011015,113022505416,102285087177,27747218134252147839435,3783299521305122794240196153805,2466236504464184582819367490004,105505984981,8600633083084023788327799076557271,36750364151517326021080,67797605706495997883648211980384342492,301058836672367999631790557,84567036383,3070244840157428127491185906144,2416744297419774144189433156065,85080896402656397139494066357909393893,302266581756288517379789286,3723877189608053071708579172840,102823268841,461828407236833154376339947,3763492480381354750471275680238,10304702164991478401066422056653295,111948763632,301056475002715806500065778,84411008364206417289128929221346529780,10304702166201142054406405964435960,111950074361,3793203041324257920268678074875,25151356591633120091278263918105085,3783299521305122734857978089982,3525801946881099906468214346239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2322799363659383777283154990704505114862176695177052097953865981941862964624577863920855592142754600757678132859748423233963549214339791058366832421819696774341184802626020322029527103567054106464639871009418451733670385244770916941291361271476992514855327371231325805932284964936911506709370234451060854712632760530474027949926897487093980547340596721609535901311911810278909293654317276464043761308169512827000213323703403446459036916570159986791665553012909539508371180502735049699585131279857270157757064160258362234884260112955623107136440184606848515069677700927930062367898630400116833762921639522405441146635680992809270344696305305887029131490425404114414697247039125937163615491195205639838752318770613429845518547152668337728440380045416139586904012710075371572071554573280521678876577125048827813525723877344387046446129185567737241711928206159277174734809076452283511542223704020516743870464893969376954771728487426528999903432943068151032611407487442308455110603287664568676568919824344517008821476935490705505666966530959835215371154141315373020959739836549000284670132575248271274150211079795827646252252759446103190694737650048167981148993427085258903931225353565503644949053665750308296024558302031005995896155269315222144630462933948439235520888698299627369481856751229982101670610250799751559557352117824940941926948523264208144020117091705127199237944078477563400575485533168253523948187302808057983116198742470256938425363957162576298105759310037270920747590074236275810181497678845075005036385124946072573792537085273193213621402305956237663575690271295287657007899355605455568731432386559624579698657975635297845243220383796151368067952974650038612240110468405490919900049422204361883163640959484801171877957276002406822052254615598196027288939427481377372697551229173005175583381754654921869735783408337786974320525652936581910994766098654382476972604787410776989569142592227477901420736930468894184057003225388882454862787625111515221772645971538383187082875656798967055866440455119538979605778916496505156848645936258480551532687863556160426231699660979565445218838213423039363000882843982266551351032379753045262708036449723059100967089041316077084694477709961302257430594036727114414939706246194900090203818553437140142450007786490132434203551550543454244061927003072730277322198806554483503463723674944785024290898669539244462255703126798031445165986356467412162702787458626116220443642481338345066192020711458166654865468214629526639669999989552140355046921830571234538522088498819538592065190939685896452985503156264395015076460376137982119782143477455714136943908263273974366075053284199643716050449617266207359247389737941286233143429765286433503315773041377835780849429234502597085689701360913795342107939842820819463067061488289658017233640676434017292839490269536838434664896342167763506851709233719773735353984658510797493975798266616752840694328859608105006730852297246652343070227085891554284841127687389635990380884371186346383797065218566234415817007249717174660267924271765149922556847105132538223185779396577888108145606999035945359779094672476395669184239121885080984072499076540145147097375148632809458469643342911396978279849216218771314230480280654880351442352416384836047048877394173749999231284003355050550567743293443474997259877962775587138479918115194901339126488630835704695495631255714889001794663502600429168593119375019449134165456657357073870876999843561086021731995121585706766192539750467193923261897820911986936660262554275273742852603077812871442901205260067900189467602722153466972812322938085446537050773196379789535306255793321958444775938720984204506504686012437960640552659212626391661115694847397373226252568787790231276436305096707748933952317196075888725130230001047693614790700043109638221808973015291849193084579678567568765059336781110869041623744478224145275166872128007774878825535588426540196451724308425535428549295000843616954040201571871613805286870652886290850783447482266359435186590657803440700930552101902673013920294533781322144884308782630909138614722939805361675066788761763800559293703446286426318267818083249282011939153806180232481158766835639096352420720793494869445391508983446425841888947917977559632347309090929278234097927282003036680361796047321585046834590871104601075402898634169120464000841473054404253174679338226191441017199888334365504751178647988010439506831378013967326454986131226442784156155906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25151445801896717317554086385226240,193449531919818659144962562,114095002115,102820975110,295012731672674566863458823,3723878399419406515654096589320,1881880445346907620353327534601,32616672055589132177932,299841497570000761255694862,46773449806549502104435078530350984275945695023635,34536232493505190302229,297430878405763610013012503,3169281252668854067275066937880,210377886208024209373008409,10304078169458791172989369094705690,696981374102783336584288512231770889916956,37192671561568915329566,302266581756288516842918431,37192960000856571286050,37488324078818037895719,37193104116044647141932,3733781915305984538622387294765,30992779768966474831232562157818415,16815420743458435572145318164672261282710884919,2476152119350389026202514788920,36602664210315653419578,3070237586602492414317411734079,30830530399284500837764638853993024,25151356598886822673028006196384321,308312391481982579375968834,301058836456188620449813061,3773395991840173693417729036870,70456386216624323759461067773664432714,111946928717,115170382414,461828554846790351815905872,3783298311641415349487571767889,30992789678531565930457468298039891,116242420308,479948568225676996370371158,3733781910583041524623105069656,101210690137,479958604479581744309408347,400169500385016218778800732,70457359891139638563532955323616924255,110873776736,3179217422392036054068375392866,29856974723800339231959038557590116,4139826251733796487500073276005,3733781910583005487027845075558,696982703006230821012279327862065770959463,24339961175909507221069350174233192,30506011840789780536677421982454377,25475914766627096899847914417197674,696982703574227489305465605738508566008427,301058836672297609680687724,455783925748717205942375022,114097164911,2545513032866859723422497837688,195868859424670205243167356,3723877189608053071699988222589,276870283918123871910335102,287750321236769538634388096,3723878398533908688737902826115,268405146651490075718423172,116242879109,30830530399284500837764638585557638,555399979789608892037983908023183257768584,3763492480676610742045980365449,3783299521305122734856098255499,3783299521305122776637540635278,3783299521305122741453168022159,30506011840789780536677421714018961,3367345621852282965716307153554,272041074794409189417456276,253892933046530587658666959617190630037,102821302934,696982703330828645146361929322973008728730,5709655045209009690987849614052521320484606619,696979375635865440794415236090395400508060,2080014525801965732134944946546010033033886,2416735833167861145130045182623,3763492480381408725488492253856,31289353326164871647905,3169340499331282296842927215266,213351479155282403686396023352931914411,3109780340941191465814249509548,30506011840789780536712618435154605,111947453102,3179160593728676871368181158576,162184964378319173067663356096038965937,3763492480381408776077034001074,374776154674522877107835572,67798417171261757632956485501488140985,127895220370994013727906730510039206600894300590780,308312981777792943718863549,20852783334452464924625881526833858,257527470516024240295744195,2079965361398698948907810525892,3723878398533818651929728488135,114094019272,4080405121582948001594859852489,113020539594,110873252555,3793203032468739777818263032524,302259497341767517918794445,109799772878,2080014525801965717620751525415156205392592,461828554846790343225610961,3793203032468739777816115024594,30506011840789780320504639868670675,2416716485041508486718147039956,29856974723799011120428926998319830,37339633152170875228888,3070233959825105641224507953881,1350402613336522240233946066489203586142940,25151356598887265412911167240442589,3733781910583041515824864039646,116241765087,3179184781248341394178352878304,3080149569840360739476367479521,25962752021863695313052503131984610,388084079850297972158829283,67797605706496000835523644320311874279,2505862675569808703868814103272,163514598081719703039442570109407990507,305893801864919384413311725,34831632655246777520879,25475944477188039748974511996179184,111949288177,1246944813012393125806699218289617168831224,374784861591768861665694458,273243506351186963774804731,3624823851101936661010415194876,297428516934256594264888062,696981374102783355927101626065837685216000,83086648750900355681845256572353123074,374784271350003903954096900,252695751842387430690394886,287123632921345234632269049637967237897,30830530401702795198825277953577738,84416120135595684984141948115236295438,489630011036498777707057936,84415795448678549124482310457865507602,3466348180898822679940456747796,9612955464063916838501131592525276676139279777032563299097,3723878399124258614864468775708,3783299521305122770042350179101,32470161148251430589215,742390227875514280096404730438716866830090252944937774,30992789678531565876407674893996848,454574999821002989960434483,29856974723800339718409370964759348,379620269776376397172642613,37192743583977506771769,26043881735241000870702729293337408,85080896283817780883480220993607144257,93912765682416805536552381190132617703022902121310,11330128950173801625771368632074310058232484710,30992789678531565930450872033055591,93912721124491195236667776721170473866610118464383,696982703574168058509959452947903105373057,5709682307680071592390374242083761383137514372,93912141196193105639542660150444198612507825542077,93912542674964820230311062305551842137184213799885,696978714916565614411619260658350283690959,3763492480381354750475570648016,85080734054267234404707669726008054745,302259497323739922316563419,93912765731393539863545681767065675250738410787818,6106022021000711980665077960167174823942395885284387427313,232140618113349487755760626,11463955215391910476400135899982123732707709946,51629088956159716086036619340868391068036286454595402119386111]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 51586174071022542681282416508143639000776562707568922523727266069409752505909066482006547762424410687298127109632904557838396555138523939566368868793836387121732906056234448719984254183966994609371259086166893792044263686530293657892989299484472960366317577684310786223808728924806521775385083452373031055361018504722011615081913505787009092555928386149254913194737485018023073621456558220669453582322564591085108261406836134713097416384750120609690749000153181028719489277353866095500751742466457911240619380422713113654694898483993542617787634360816801519091388075323668073288432993266017504739987789839873141420144786624476235283491420755814759369988559742887432530940821140891799749881342195132682258870963380506593240722408319956721697115488425903569370408058567621795612937165212620151560405031130620855569249216287728595332644953024183938980836904906275238195333988931138461823665633177596551933580064158307933306112680169193291678416592641424447115584368899478718169674648348271734018515125690189712611350521230967739973628493856537035651070140682737005886534166229589617007430759840760662440045672140859135163067612335810280690618464735470596314437447456206575613867202946908885271512860526142922939474964997374771266737090355489170488144043164564172851241024994595405022078889500747466659214810514298620868671058669454168762846222974891635172380790986372270672176684646673791841930764301382757274334022202651212801501085434598771080872628800012292973312116335036295980025209990684052259704522824657747226826860607481059469114039815006596544804033848396027445490734448345654717992289831976486524922381378029024973330366522010321939224068656815699416836668695387946477526557708530937112412254239302464943933495130526076817514525508229261997240366174766202354915815745564844058575121143930154603757458616996624259958721839997193348035457273983774620297045031682370222845355937316599139033117667777063895041977741757737789510854640482285460081797842610467359770968755067084781401540115805759621047596757513821122434172868988192354879150851886011386605857749718296601374429051544804774964288170918650557418616397792524391000733297285656916567437396293859045066479406042773234220721768585519536762638184713993313739785542397550173169949577104618213949448904204470084080270345376012650960941304564847794146456094568239398018052770859622486151706841413872059328176344194800171442403007083453454817655833757715293000949842697566244987397946693457853762810935900737697545119816795545770878074083326638811724274111135950906366098094179220255585099700978590746288387401701354265246907766163660249116932037877220164987955729308043986722022926163011550779617312812765013872729515293627630251630418079750788216889828844961460722443807446431110906565054677786402755929532684859418630059410683598145052077968392136361158679864308328469098282708315292308781115691136438485769603766141746102491971678915100820242773651433456283052993202821290718763295184204407793271580045644919283016402432698075060334970411935108410257630666287347887004816717371732549513824025020110503903176709963608167459431446160874568315649972810987027663996806493460195063243325799353355657244518054205742722696125695178127439656091807779593894391577971376804449611454504175801064095968816332525510414718693211282235782020667360806209301303124152877833497435256415194456331883327115812740698173330659882772169883324152484193801541339348706875361024362974227207342447585369856485680876918304834322808444307198)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6302379020410908815323508666468234012378976316809272071223,85080896432399606458927044153314350140,93912141000183815747316335631965237905876197839987,166172891318783489594643439000368780407,3464771155711914110390761830361601672504357493360727950834035478992019,213358294470769067380616478138125522070,20528274628697566546495827738203288,218840368692960791444591770,1047162329793661482708292044956213303912472494580055517723513524230487295079796257059121403074,411414308572021502722510500581169963660458047135210931068481803480,28337117550869238256858,4576057476125529308,29856974733472189105270564448539869,127895220419994674564521869248765150071068923040990,85080409535713575534610490663407588576,35420667275173707650274,36601258895891119215844,26861378024972473799910,4090286880789503892529685402856,696982703574217576106217593362919740904737,23909718829193849738598,2476109802223759500190170060135,305885979580635431469421930,166172485690399667443894345174160053613,37487062721259958670703,383168100815253521239532163320635263188547134939370864,383168100815253521239532163320635263278619127486780785,3138913081878958368300172452102361378249390984878550848882,220050178208687569570338163,20528274693986792055417306857772404,6302364053901429208185536660744731795740688210985028425112,33059484033738884519322,3773371812585659403318149387675,4540129834176255390,23909772878986988361119,32321614270791040505249,37191986873674107360678,152211859711861393176265054462890218920,85080896432399606458278514808098428330,114741705656808577777392066489925554531383630599595,3763492480381300700669818607020,51629138010985723563827185206242053875199038168623483014354399,3464772798403863801874943235657449987991964695814591625196277586695672,10705599157034764169188197684475443433083901435,9220043980940004470859634581755889496354690658554076206591]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 113666944828993439160745936673432901235736488437771841540605110812996199513019387117290602244004663826958430072534779096620891957353056457125145806931431845519886733264289182543880435485321010849110785546738942954481374373250936462807700689505787400851816816522469412543875928570733089495547796701757801455047227637245044628580074483902769929015515889792456259751992276884001274935268113851971856965416292917137649286342688619726163176561122489673623178463692027377545670831581349910039443626557986249772835246633291591935333068724360190747093756502020092699935943217157195557102182792139206139174904069643487751743281229128699055398595650496939883115697564992600553215109714007519458886629504175838052283194624149607284332441513033731813759331610924161107062912818419053134574287342084530151137674254837139485755181887592622302146440323286610630780804249459476333951985187441821179834401297206797852186521271934184514979292274651972551931451306132588804502153829584352822867783732944614931232889324696981209409038976051483808071200310609365615694360970364465132440455336807177225545179113345989132765007124082706065612044145579065245351531519033831554814296040792391086741029816896335310331893117885308986702622155006916691955204252272652416282559202217236877434637630832162141500671787143831002315987410342863377639475856224858393160375021219042000507893129401509883033003778305037945424903421437295945791686517596141015625854451461517339997581173307884276938469209835870257251616263136890483254210895902770454194711536726227380804032377298481656810049752503003174746813320419009816053667884211877571218616725708575039418299908360094596531252245047021808272633107834520950273539463663021371289021937937850621960304661016183598559544742213899634608035630247310454623258021456818412767017297137154887191866936017084181171319601634377799735026136756926722458788985263651221158456934408103957108994158380807367259132725782226553039314041276614395570885089839258913966125394127428954452565019149197665960497046508389404818343312084686797843002643043963109200505399044587544286076789162287560404260124703653007057400085980014622535645622290162661211813598872210316631027340431141605737267112013210909096291729780720947935314607918329724557638645945284328351263841247854576816397302392030239290204751290425673528372845094988954310959890055679299142258127821934818587390383475011839407453578291218645484697109169580545104192551014254115278338803381360446991371066427044438636506350575996967704800721612161032211367488474680896940070977459306325818759620877455288020964155816762103643504219723078802321874679144722652093804782103465650943455449745051741895676946924814919209339912714651317701551996215767892810446773948844693914001921441286431337224398774693797550133037164953042324835182444152514319530386221039109409704050668231962619171831800920428299242956547856000394834291693684898336231119810878242349061665002773306823989550848980844420413)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696970071039894946381681397786508253992621,1361288325602285287222826672348636333282991,696982703574187872805471228394173193688752,3724005336778040008708384888499,25962752079892577412450068075026100,93912542669496375444315920185219225223943242913726,93912765676948360750547335542401951707558302717913,37191554706249824999387,3793203037191682791817545258974,270826244341085788651362271,3773395996563116707419159271392,3763492480676610709047746140129,37486702611429177890787,470287197922664710911760357,3763492480381246595901639006182,158857918561147557048550592048590428135,11463966107085133817766624711727363916565846001,90989360934443755338663697445925068578473208125429,15701080457594198021227052535199691893801752573,459410703171527897864083455]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1726323381781670710987207685379729283875232079669280160676962962081919873818185835811870145465294814821699004693156483528664573069729283059550395404023686936519064675012044474890826404656319867173521079973544750564413671044652594585950242252837350733441696128491231269013419596682991092303334076162427830983109335833850219176780790497091138556794038485121445059185660999694989764973916701518370428473391442251447152614317887196648315664297646805335422105178275146639038817263860298683689999335915086502402817689194484830175682694526177638228971589551805861591516291181076565022698831590140490360321294016897474710997761455663014897127647026140811059697313693681370702000830100249765968291429731218783815365932876034509043920949237156608552107722592346331888140008842520895087445224311023452450891797808123543845532328846285882398138144018213138570356989269306989632626840003451788575861723887169670439922689026045883541415835717083005196310402168064132233982505581941172429451164168342135572991004409230493248564960647414505703379306572096537905141535232787108263561841829150764131610917465064407289573384930896474990346994230067424478022336219828616113374056910103382892619813977783228827684821004909324146169241543269299200235040893928786376274403600124403401776151013568628632491926375881511932102127501878521945494892125593516050401187441663208090262148834550994415599174826490614370202846173217731337451678446157484077391011317185670022872362938398279474428645331409308458060862001905459561502100591322820234072280316733632798251249216814231480943217150758294812485672265767024766369334122906908528861627175185244076122071196389421965647796912822996118246399349464962702651626066700771025244060224630734879050200150973903876849523434797680540124187769575856349811262350645260849755047915822063965049754758725689153503924728678474323834385112752120361823041523795734352992140748903821138854042796718236280498683423075058630432939338534487011714060098670122796904033562552623660737708457201344676965790663250273782938321404523724117482529903498218474030223765285327045028883728950950183134150269140546782937161028028511815321454107658325742197002791584135490079178182545199967557850843852330149970316132593834704354653481758080388592722065721384122783501418402783187822816488048413903069891568337027736159318181210708608909117929189514105846076571183142633520066144515402951930695259318152587597783072758751946071965123994122223507353124000189864735898930576326619554446906889919144685102020021588867824044017118603429675831822601850784597106316503471637068648505150672117443042121445208863512024781947849779353337748832035231410741193184049491321323518781961491391644710209468019419974626614583433772113222525473105080663201448684762170127739075398884887721767229651019140366978251411860902704135033083583886381730432311121677386461)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11463884399436500945717326126948881556684675258,2505892906980809658449489991867,276872350151616307126081725,295012731564574974148909247,85080896402675740690495679971961870529,680637185043761743939122031412482794526914,33060384698677232179396,30507259758095331026126583596062917,2416724951802412891149093476552,5709671416650001142840272022768066078206073033,374785156793719442012575947,2466254643221563339705142221004,2515763782460643896209788115150,2515764992124333273787344885967,2515764992124405331381382813904,2515784337298990773601278630097,2377097571032919162774279690450,2515784337298990650455976319187,301058983453581488350828756,308312538371269263399065813,278084522940468074709784790,2377115705658155273129506904279,2218658173032152630233998301400,2387030109256473972392024348889,2466258271770738309985568299226,2515764992124405432539136923867,2218641246004390487587191789788,2278072040624234737382498506973,2466254643222374020623417743583,3763492480381408751883483224289,32174472690159508330723,33945288098829449795812,26861594246142497986789,34535439789602838223078,34535655966783267248359,27451890065298370402536,34535655962384952006889,29517817271173190392042,31584104809011551475947,29517817253581004347628,30108185121534821669101,31584104822205691009262,33945288085635041663215,232141652103999660541090032,36159672105764133968115,340930363327552033328273652,442485446296811935570008309,442483380261475680100227318,336094069753274360757033207,336094070185633119124134136,319167042423459685991586041,324003335781555780356020474,442485446314837330271344891,355439244338615427194231036,423142632894712303955417341,423138205676134613663029502,20203726411630140624105970412558592,308308554216915279507527937,272040779628476411782600962,308303831273901288814713091,253902021312832249476520196,305885389230775280165755141,406213243949297436000262406,253902021276796855387789575,19554540751508868847439789883136275,2971186666981249111185874327828,1257898213499540007081870235925,3070244848864345375677988149526,1257898213499503969488221247767,1257819624170995367112986007832,3723878398533872686328894495001,3783298311641415378067088447770,3109856503562975099229216086299,35049271596843900279592537636477212,493256788495342665231178013,493257378863210619048630558,4278468280955347790035913349407,4090296556919147956344774662433,4209143638755366494641562392867,115168221476,4129915476241102157048018442534,113023031591,104433424680,105503955241,105504217386,105504413995,475112864947218479671548205,475123491568991181428037935,106578024752,106578549041,107654650162,484794307758040261008234804,484794898125908214825687350,109799381303,109799250232,109798791481,109798988090,282920816586794549789333819,282920816586794547641850172,282920816586794543883753789,282920816586794551936817470,282920816586794546031237439,282920816586794546568108352,282920816586801150348761409,282920816586794544420624706,2317687329479273182044364216643,2317687330660261119537037187396,2515777080644479513137025128773,2317687329479345239639475886406,2317694585100622522853365127495,2377127796244516922344565119304,2495970040015913428738102270281,2317687329479020945277100759370,30255578934535570725195,34682797512225863113036,4863988760683452751,4863953572553267538,24795270626727871912277,25680894486251025209688,32470161148247404026202,423138205676125801732086107,1267804147680352996499180034397,1198451700629332496592531134817,2505892906980683546669371758946,4169536812676645655879899421028,295012731564541987458783589,287752387290192793398778245,35420883269812655397260,290166990302589734903617933,11285538362108575464922802087229395347382213017,210650096445765718648900693700338047035688665796161812903336483242,37487135036140255418797,3464771155109312343789985072630448759796113675681717347443487607626235,11285527463100621853566918030964964974316493310,494465713594297782285441535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 22412764038314647906111339210592319560878120634763553267330628676379818117568335810645906578691056350210910514301112054078864971528218311279246861942437539913549420713713972714829605773063214844760999805387576623244852322213819239560710064948803756029729522478451425097837669593053095659925592873904471045257925337200391838014589844659085202759659997011698385478070097922629023582082173141943997165718788080592593178514783729293121962647414795850120254922062868893869805540476237481599712303467674400954529634147068579105716443549101765557987344761064677631678174011577333999152995588298693272134590440658255923512521330541071432801037139410887246337958153494527503020526089924639866883037707517963347943578422004893415898518832431671456391592107722315964955187534230567002441941852647559916126663187937030662676285731293839025276373983040645225938073982023591147392480966109803287043515142537684166312171039288138546353977649204237796502096464563515993071813870764242784490870877173639002549418232576682543180824239500634016820798334750753209938108570393985993068739164702797656414576303259793318352097854127646728868048077695414910503752522140481116860577407256435874335021732757763575812022639256330113671117195388584841842058976456229454443315240857673319415956892462151981454387790214673631159499230117010147503304580643191117209301078042200757297088907218915873810626703893030973879666700788696089336743002893219320011739450621401350866344708470453527415509905612614562504136778214891213703334727115667353028239159287376193209934307537725941353435658964918310416254131380929909525402266086659362874757215243936834714450096021114789046004603870300534916464654242593845652576809619992540160153699169536435995920987077456662088051330649333430304521390890474284986507679954133180889520711872224013680916865262552926450104320104225324668501725277325934185971025555679011055092269906417989564855152468412091607086627223813605838773782262274550409655531413625561514934057609892319431238516450831312740868358053161874854078932730434063551280842540098201811035083491376112558382836000971402268850785678690812001738368249173890326613685827028549633958360603666706398444686478348512530336094571879576437177788142197661466882794025758560222497498361622745580781560687039518903319829406827229451381033979389588225889503676464421190032717104243963291821867445315495995229823492682517176771252743359000656101831694892415801941553721967782545677233325025813159183760532023127850963556357700272101257254664604930095458574047857737165913402979596760114395149022005660568723002997311861104545740230606080515167101190249815245059723715759713671353348879095340154206875441824370890116505382299705297021213462319074912276641630186219489483251921765542682186633990325713437296170792892170144247833777643797799622342030719456654494508619556819945758763768073456574641774881343965893660628976145745789851153707742104248715730403685722564573671202917852924738688681519137863727235747386395917541752017855556260872520414072541173313482411785660503240931717588998513692363130535570459245521623577826170341426137151481101551960470241237852012490032072707448818823745927474841122057064270446457664824456476755219362622395510461104119053435747729832628171910561714400678887668746238358675536630179156304985640373097897796747437012821100253548191926278138117754330628764569883771194)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [424348016056649290152483328,290166990302589734903618065,2228560484715782065343349692985,24795342688717003561531,3464771155109312343789985072630448759796113675681717581630668230892144,170825595388028443832807280296320998021,443690829170483356947782323,278084522940468083568155322,149555919016413627872089975658121403071,2476148492572930182314990672576,302264662988611679085828803,295012731618624756815862469,3723878398533530386369204689633,3070237586602510439716138195682,28337477852030614412015,8511591986591874123655154206130335766165825394915499950189779997117954583447669976955336464538536,93181881081058901749324779885971325632137005374379,2099749430075310915933848214445,422944492147350503885765796897109599886347595444874651836853001207,2060145022143449308805405613048,295005647150023189973277690,30506962616218127946426125511302140,3819512132756708350,19554600181095744058267587171195903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 140430356540936238803669172141047115342076949500266683892267179664705484490234619907737907339431273105895903252198679026965152419715193177475026401392920690602323735273652335133748902176327014976472366726969771529763889307330104518166375878380291307655244160255899514509831703415982167324717145638206307741682887565786601081551845486545344956763043065522045805158348975175570766182603107374366704940129418591165234384892676519692590514470823330205277661723865930829867212646623450377786410056967197836170005563008297890965610471206667101246763238083493497053404152236548766101794707858681841200169461666126700859349869464905039455663375542487222503405385896895707598520959080353928547299794887862004276720657847460837995480838580108200058486278195796316738685660799226212609528655743373548031936336448742429343332616247384262630698107568187370057047893013948261782048936122789075469529510646359262025957517867190662489537632066971337787046955493477276227944562755601169562245154184281934624368514562646856237157472802083382174808802382889671657555137267594463095577968659965948699877426709989196148171119330624319999464127064747661866497603392022497461986854733319830178000228430322476888902741827101750047517402085063598007900787248433428979489368448146267369926546806937424193480790372599135858670565949666278131997634205057295694705159675443228070577924870313967823727207701297697193162907881941640096087796487457140217520085507469622209701371526947015082623073983916055007435262426723159025265694105341757274007738534883161019532581583028971302337068854679069136698903588351327608746379461762943278027202142455467354767875308151274610055775273561940691318618975914516275611823132273973432621020591722656296421042513133193301493431697496714283231167574145260719472113353238205613291065198238508389911688144641770402422373135963472161864933731172519722023455625700794533150132371999090859749688678597987600403551915823582938852791009987092894240523464745634790890546868918473550774366846950974041029391272411899648207802074712918738646552354667943167367356270272496865574087245710751696951852664722885370605818609359943723821316716601691521060089519705381033148201892513698845848150038863204205347672433439783709824185858533333181833586749929219831881351551803261596669033971375071014162688622025819887758072031646739387740389174241524931700441350757735855044385452250207869797307475196323535591069494417967091104622639113048180653407306119007001012215499590028244236260288273304950690522158819030539285980380753137268018003553635095265148783193534401742401378449414859431439119124432207352138489420510964453201071622928914273944497356308470768011320123147351291132941358715538424055389386923666074337878570166715605432142453976966952754735838173960924851424254285537935334513403834059473968833128892019307945633976462212357207028757493937601141409714483337875811018948072640053780660723154050000504710140060190214558934894867496561575138895069549)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [25962752096817538851023880478268416,2416735833167861145145346497537,2525695107773648276458404781060,2416739461273719756116578147333,1742405239625746105680706142190460697058310,51628966326580872056367895129041699204876415063256040593431560,4576066273292426250,2476144861072528324441068772364,37488252071820866034702,162184964378319165392880931968048700434,2317670402008789161868189244448,26043881732822558899625518589287546,20447046011897116604632826269277311,5709671416650001251793502589716905819424726144,220049293773782746894965891,30831778316589461103425851427265755,388083340809480362934344925,3070293205897184004040505760990,270825064199759061132025057,2228560484715782065343081258238,11374420065831980716370141727157475114470350211,422944894127087807089392348595537322962490786955670037744663666141,1274170061552355295644902772504630297632223,2079954478262417324638456094177,422945697645179728735800093520882618021706616317849350902451019253,2387034944959824488506250763767,37192960029468036308473,286545674791597047582170619,249913038346299138246847887147439758846,11374741338914445716054173353126377427995041279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 683705304649963206080286536986377867233360786364498474048914969414302270298595958331511752307055906462978414269693122811646644270524147022238912533326902809858824995970130005701892194718126020636000332938427007289753290718761642592005357137289603729308688407767315201416492399777813363732339736765832969040625901356730230393789907118144412983563728759921988993518547311306867493194071284472010771636370557689788734294654879103338939426860896884337370871529221156111758581405170042468084135091545353917851840257126677698374776725786693305582936854409156116039939945875714257229659730781409954090144391112310305961287746752441982565237453461537585580090292575711038523836086365900876623616618570454752242753997793315005047986914939522922038120256110089933549680260255878061556921001409948566457735646787906685193306225486546639435130112443839040829410365245331876931068375496991617103679847638965321357429997304830519437811517918183091595921906127729995268413838200790881612723890152175126593296190070013545743961084905361402049286382988093230663733889620778942535860277724890113255719311245185229849046119571200080718847294013363608612546815871953486897626463992097580198917655412937329112593469998052014437861740201687021737520354865599697188572111495893194753011386748181173673498414980529983647949208114679241950016020874373877816353516537547222729302108210060234569347498660356869623828466711009778983708737510001983078398730038020576522018640021061605199903776258200528330321322188782161309722609123504440147190775289820166931516697570964351077623050375447399130004090108220238562783311891066703109578022224747625804234745220655866731552448119640209616385841993823917154660791750927891760919957442767945762544508651483602980620594070389565496674331436450343365165554606741753452120736588267330324820490558543572991650253855784836758661381837865939042013180400079026841376784838148948557680942492127228643410560348343986206612100428510383007423033903871178699769426003666763549240244595522631069112355756474956680715594219285327838606752335255926322329583315540726614002079648800443867164449342120570885111450263314822099613487138845212901896468781798842309300167249730913349770423343690381188147412993104623757769933608300508983406739062310301627583094743481187153389990502259116502028752562448780664662588751181644393075737397639592611240122867148283636393634083285329659945614441327963894896610328390586663205523398314895594682769139430101000481622037201589051618129765857006370424623210618815768136163564206294435358874882706514508486111866481345888055763148658538026594337071384558958169547593230541005688568927416206697177445973709849414090382898501993680326252641659540085488607109858955482136705236447489662059185405649846078682467168084675501457413279164921558733080257404798580712917082129126010334653361623681996641173809987582230385319029523274699953202002271637201617558258029875044623432291714410)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3070293205454462146271476522522,167502525477800362327216208234809532059,28337549850234917920414,155537688445777277236064237862169878176,2347406355559875410397355843289,302267467019816075650637531,1377629194593401295419422526826369738514143,3070244848421623515705372253921,2416739461273719753907621895908,287752387290192760381087461,63810651965122397204138449283530170089,2179039251643550627919248629482,155536227646776834082517557187716587243,2129510768264001333967905726188,308313128739137215874211566,2476109802223759500195002425071,308312391481982578569748208,383169562539996314090547665756871221550233069853810442,10385831803404903968651367227891478,3723878398533314149815147077399,26714110365535969746713,291386249379750242970803994,2179039251643532609120276717339,264782796933714012697239325,166172485977601756558102564550025912096,34978161647371867463457,2060145019929785945975989378850,295012731564508993519984419,2456291877425353621063954341668,769331549504114271050213204757000494075960124134137637,411048357058066173695500071,11107099725437737976165628989672056635656511275,696982703330749378297483459456909171990316,166173297343346817027320409715485777709,2099788120866915185882015342382,745384844908838492329906817751142167248857931961343791,696981374102783355927101626065837685743413,166172485670591416561234960056685764494,51628721100342416132511611574576264256850074801331199639035804,19797929666752836502499743209004959,28383337892912577353984129462397492736615894355119715813551767740039864235,8578337503413256860119926254814021184133432693559499512979768229539737155026406351412846685626301,1399409259918295420372155219907279434948543,10081102089497421340724027717861088962437980097,127827372120326743605353449349004771106255713506214294090480240977481990425509218607177684,575682485129698914613874430892391652012631174988122271034292707945684127237403870786023435496572635095025,159654480587495403223453759408298995863321839811836660802828448465983374764097151794421759]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 28121828699711836558960160104637987946725821493113419705188478881877540026565204022428770939834963723540325235795513759735679037559994793914847105605484762969058491682650330684041535141874938235651765275906352283893692269981705004995806275087223045973882601256243692333992894328206696938460843549977247125543332963252912115370927353114045111053779398625296923697505407797669738896814586435390484531907642632385885344716246067015820878139160462118828156092015975244616489264133503616848836384575477609297847073777700243878888173137552885129541354785156421343990857326754103617003377686831578074082054584761280745282359249625705857484338837897131626353478035032157530251631532184503987184298052925196922440140114656130728855050815463886895933007750146648695338680670494350718869981515526443118432413512143886817850330743360745117742091515776328923678294555253383100005093682641490227771999337535693017471584810005683406230643677290718382647779790600032329349855609943028099719605970531645554069668822577497046179397767129550980957522711666675323623291680476396556360447672762073979655805593121366260654933276946121694201423256266119356261913094844371480289726584418178129060569851391203729721290980033500764865563554039464474177597789143276616552509721560739980840167922206122383192789244430894814605167708769921463913403087857268695300318760161425040546804168618300872020643403328610711661741645444042189311168547903736602269978959528440675114536079791286038231294414091134784339814196628729976389552468214653302007027267485729601007018276131886286605200464133258713782489318512348570922067683711765176005288565026240004536425395358522645828448333870673842808360196511923609057844412061687013636230891233638250455146345040218216815875304307953572168194425875538486581017292566476221153819766978456385923588319413464792047830129641785483624002322208030473677825243574416579881936545632868495924681588757317832089012573956160148897230086659610940456110982572704218995738620505054782773122776842846084630604078822610877653537427767307304246597200744818275172165594917232455982821790024885084062271760527951410686346984717598648028867509686568788447495691177451459639866687575873196652592771007494472456903037930432698897607911209976369457386304469590204749532627445364509117317656285670355112865949472921214165225429144424280290786344448411879888117516792902657379414698545547560117318430175325842871567544571385282775125161691989722602445568163190824419128247982128262083360957628785508829582308109708949582771688527695868652988117043937839376908668157854494048403875501114685555795898907153912265910919088376005485214198613091222232692220337850389692031526764716188901947085002729540627605590457165175484341608598312185807930240061073512744783237372385248585071203213891087728883115321016756614197679553878016555491778391204200102985774550196502659564359594876342238553593099073760528865193570898024808874949517224894899121215851583446779958556172)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2228558066273847025726294827144,93912096600147226124502935316566279129439042543909,16950613574683404086865992612748328347095572774,229723652998950395410489640,2416730997464582686614689030441,3842681951956134581177951199530,3763492480381300674281539543341,2387020430027524740010880672046,2971262829455368706821523382575,3921925832277013384419533463857,122302606976214152304122268360259019059,305890702469599640033042740,3109858921414632362678089490741,19148892559436573398894741836931382,696981374021624002115848816784934402695482,295011108088942715088806204,275661947511497510402859325,696982703249649489134464017534816590242110,696982703249649489134168797521465664577856,37045314008291889783106,295012731672674566862414147,295010370201160965587345732,15172906370813698856760166757704029,36455018197933184131423,2317670399204721928679705551200,193450712655572156818432353,27451889966313866502499,34831632655242214121829,2159214076980386613862436446568,32764840562511371805038,696982703574217583366856150860193460920687,10304662541236600580203819610644849,2179001774795568621825156587890,29518339723916216672627,914746799889189085788320324952080806715764,19797899952564673418709661704135032,23041728512206245164304390127395194,25151356650877569018342764038398331,3109856503562993133419739554172,193451598171349688572158334,3783299521305176813237878628735,28042438110221288939905,27156489905753658499460,227305653569578170133062021,290166990302589735440490886,25680714168521618858376,290166990302589734903619977,25714074064434744971474952225306577451899612429104711260414351,287750321236831137860657552,33208084954392925544850,67797605706495997293460516603259199892,37192905966481298563478,3783299521305176784648696471959,2416720116099134423836301369752,2436561009897618968197820129690,276876482852898333780484507,461828554846816746537984413,304684728399065841694843295,2129514395926921905593511453088,301058541308287839143502242,25962752021863400093087530717979044,11329998275099413043622835685104440811803910567,305895130084535885419651497,167500902667128020416826783050263830956,4143813095423582637,2218658173032098587038469857710,168167626213903181131345639724951937457,2080011867345974132072969990744461946954163,388084079850297963568538036,696981372966780223431342817348940668379576,2416735832577565334785567105465,165508926764074111992477982047583084990,1344948793871870880750821824228132903985602,2278081712621087464774601810371,2466267943767591037377671602629,222466703393909317098971591,74445774203715787254945616538280206792,3783433726238289540885537300938,2495990589688505296403941302732,696982703330798934589699265315005591986637,374785156793719442013102543,257528946742000473762341329,3763492480676610709049088319954,3763492480381408725489834435027,303470489178662211870269909,135596509794256877749766121605765013974,3723877189608053051911195861464,30506011840789780536712617361973722,299849025120701881922101723,85080895838114635599865756829499793885,25962752096817538851015077942567391,577178715886279451109385750502753301635553,270826097397773511752163811,19797493857452180447155474391048679,3763491271455481086042254516714,2387036148129485328603557601771,369472147038702,229723357652873638582657524,25962752060549764298615998326022646,3070233959825051595825124319735,305894981537693609132597752,305895129976429699126927865,1663987281658921707677504774651,3763492480381156539303864476156,305885979526585640750293501,295005647150023188899537407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 173533504957266588795956352427600339223145883611842555124930281926975600185277524670669242129064209651407000489132869509148035422811942630935351720247996820655582430561660006028754235058753760583940187569371998744291085049232380645961283394265929380619071107956842106892069876395397472461523885608623802246707986708239983722099809802353215494309600644242601007028932104764180423979349627103561247043154868871142935417883244585651727751250703927278969496768866344223058736702456753745287340851598297754708576532965183636062845488941122811056223617960636880103741585038354354289622054599017276945801407743513168279554625494882907592236596703921339103200289595152424464793472864144545337236874841017771401829357179940418378669461818192573963045012775658942275112630035899267802998656329676881764364256763297200741289434393155843720358550831998843217728870418925794722259374669875805039186945024623819355531261422940349176691187334072556592894539373881125869828217485866785967036991415000468738750290938087427977303281192700049195665748462186671698746803208412666616833129659174651612028704426896524160066049336629874556242256610668132824114143847452729502404969749209463208892501747479976176719075579714158416374509834788428675498734489817846864372766969492268996618461633891663938771189488819046448044193175427666413267959409455159159503131660988545401900770928293043545221730377702127888462835414996207226935884491009213679552017607967352520550266620414355112090695328225343012279091375376017065318025374304490998336464933991319902095653463702351360063825438580084404312001032025066485852973650881644714645779903097688078642600080907294494924334109815109669193166258106642883493349572456468815045771135270389485623473677985644014047294783561764892942135920562913349853776801778997389932903498924395415743521072470141711276949252776502645657021151429998969647464651972720875105969374853620687423774284074524902709589458556926566940713793858594014000116892608639962897815547303615509423169845915891116460305002177166211453269844964557467056691494739470852013528039035076733395072635387366013655727358932435795291412052626622182681011610771452482301975579051946459432554460186090948617094838869261492654843277025259184529102707235155018669465032699429941613499541951692252771380883344874237393329171380403899435001998669599990535573245993453281219116367314538214267196406029780135633397047109394771532919375627510156298295313822383241068421856258887303505432061092498881598831643206653409353394995208073832504592549556888184148905527224185177096266598743576128004233866398755228602884072431516458326709207926777129684432337706810063066929487756743492909383125434116721425365240686742160136275538807639229985510567029524231556368748830508978171861057614101295627023575899134034764677500212395415211202406432952499392791715017613721096480690504254179508977976371481112042924794307764574127776137034905001850224874800831533142865341108759650668387280910591520692354446941499970852535319031716126396672183095071597634444765549613853525701757584557022970498560867326414818255458637500001790561394280167697446182697147647121524878811234638548069290981815165856265372174045974926209769843331235317097)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2416735833167915194939288625666,2476167837747515529981718929923,1355848464654430051047490749235955831677444,19554233678300153756698561294377477,2436557382677474330519436206598,3819512132757791239,25962128096456822802563099775246856,28558890586300848794977315641631241,155537363828188413600471696454991487499,2466271568626570575564973416972,302264220284781517201023501,25962742176372263129407868882035217,272040631477986096472171032,37487819466748268159514,37488107906052837646881,35049241881443712377145271124763170,30992779768966032055331598674666021,85080490189924980418096507144166089258,13827159004460654736820486876101890863656542764,213351479155266679680882796648219746866,3070166259093691409269766529587,374785747035484401603125812,1252388662049933446952602922602210836881974,295005647204103770776642103,295010370201167567222088248,74445774203715786664649797383481401916,36749301299813494137406,257528356446190115056558655,16414045439516299805913073099222574590314291780,272040779520321841877623366,3723878398533872664338930377288,67797524626382444011397843746247811658,264782501767774641478083148,2505882025615091074130676818510,3070196483124643542324197761616,247858867972308196580270674,1238086335248711590374569452115,34387757689040325976660,3179184781248305345582339826262,478752777568851908727480920,34388009943404070904409,149555675508627120747522684244203807326,206050948117094091949500404585345524321,90989450219101622767189114682154341345686369608294,13630789516704225927292148277977704,2317695794468569520117130732140,308312391481989175639515757,3109856503120181183866148921966,253908023169185270478725872963636601456,124241020251881724878482384709882280823702773998196,276871759855834540557345397,3723878398533818590357076353655,33797822254624552362619,276871759909884328860099196,295005647150023189973279358,37634727000954654073475,6179764410997087488492465270121025027554686104480881877730,36602663981589582619364,85080734133492976262689068728862941929,213351479155282402505389974711704527598,84416120135610193865369177693877609200,25962752021863400093087526690988785,25962752021863400093087526422356722,299840317068524611945898739,304676020346983128644854517,307093871986212386994332407,247857539806734889492554489,37487243005998113792763,37192960029470452228863,35422018535405181608705,30698553024673011180292,37192671700111676973831,304682366134969280585016073,37488324131611509564177,3549205980934087443,303470489178662207306867476,3927605124642087701,51652612997558112592662,35421856179289668887319,37340443892473248228120,37340461887071689810713,1663987280330666062377869648666,19960278086147424687330798748312347,442483380261466868974723868,459410703171512495842435869,276876482798848542256014110,454574999820961199659197215,264782501767774642820326176,272040041236183747312165665,459410555597559907776635682,302264662988605082016064291,454574999820965605759787812,2268179400643084937144448983845,3723869935610413561351290266406,3783298311641415384663353434920,155537931874327154052174940522367165225,165508034338067274143306388834926994218,2812711000024906160493820420907,1267792054142494204109090366254,20284578701906152033814639065146159,7789386226204146541703005213369136,9087618921352024811390322480587569,85080896363065285472934564519535354674,84415876746671973370733302711711671091,85080896432395979681468193672747459380,84416120135610193864954839932163859253,253907698650631607918955630976775791414,83085512698250258351621328679371318071,70456386216586847059251190246918005560,2052663664323876836022251746954880496640825,15612209517943605191394862202922440310777488186,15612209523925131172426983630989572082039038779,46773628239745643809881306854939173011306607485756,128617809089700860333219428829049656055407378113345,37339633152170874708804,180796912904545092915170873944362459973,9724148600216066858924958178253050954378388298,1862087911680566927916634645323,2505877188731220994898714174285,2505820363018980637602563236686,220049293881869139562472271,2228535088418015971499210842961,2387032521352242677289356567381,2505892904176598281485359752023,15172975706337559452264304295027545,85080896283814154106021377108231070554,691534862065506381993547226121776928301925,281713808976379604833346416,299840464750361257841009523,15416364608281867225941056737026932,568767850125938106952591614470014138351862868144825207,9724077810849355291300445584440702304708207482,279289906552890390252823423,6302295200001666727576123593312092007256021008831349007285,37191987010030463198134,38169241705025310875583254587828748372355050787619003646092216,82218566838479671345881258260471207827063969162180,4659310308905810453416311405666904199751199329770626360262,307103760846097398615811016,307102579389785553017807818,37488324114002409989071,11330150702989952645843465047823348424774460372,10304078168249422613473980783993815,10348770921576691481564386137699648059164861404,308313128414886849001104349,142243623358550576223581226246453076959,1882533338652209332963678425640128877344396387901684789262519806086696544846947307,10036348127343187082320538655409276188305564657,1225155440657154046444208679501475969508339,149555107502112133697378280161702847480,6253318209919110816975468567280930362936539140523751121916,9902565438211332559882379250195539389446366207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 38791010679882296450399809409235919493202505654552814027182460979579202870196615227451324838518947765430958167159585020888174838855327298468150601772547115551789560053256041028620851829876074258831822063960656859040273852361260942009008251480854274568749643381287445468472447017566200487666713164601374185646956446589651477726552557424294555196239016386180098754681375582978280627067038480449894755723962449173162127288280602203377313458278382505690427156511435031156362771350449699807554259113266502610344128099175269896966643856311648361397025481334923629705152313447573504839849470574309802631600918509449039601760524104390436650059151916557364652534273034378425552453489672015050827673850426887939530984258230929761369405997452178607860460885202151467563821895575215698154143576303429892805928799868901922984765448078664733470310616394014867222669149167922090845381647817111458230639779734415729010457720987043003815338683015016701466931128564945866521618339508910476498112080900696436403848401373685167090592549019689868462849620033119557082520483320824031250110563320156477877893228452715215524661135198897555582710535524455819454650305233386605975973726618706429421667731320535379566351347356475723897392807281920223294982347150504840892517018764537626611762409518756535837141305873207147873240072135738877610733933469589210986344982539347431926958554467633947324291232724208176068645054330116453752332358472275492487180813484621538649017543720277327502890874922539847455789942421310875131810608747460714308307685981317404093568873131476757207019602592788192610937624730832475307451867796659561056761093033931030069933463802090980454386053791443982552232404682117398040093487386575325309528833600775902833797347819994385357742018019595257401293762125934215198024729213873958495065805527745262020125071447527144143806425587520143837853982026885962056118479379844036679109292943771791110927289711322922322649491268400365191663363446079263006167459262284352721701539354157658787890891874353011978479501432770066294660073799636991577864032497258888053381152381761263969989622004802103998542094843470206724223881623183023383994103439891276314733511029984990301628608847879448289713036598297238199948679993257223043227925612078033240944809482029933706722160549648128880878252496050913861380482901367082998024754418924866851546971795640046336936228222605050941891373572639791881899122888645583672564859691818802677493101585092382133179809592615497753776674478609736974973318134726201488612992805087346643425110573359419064831695319811205552034852516081540213963956940143549010443202623562203018418364892528128274588496592806066626776533676351444741717538653798255402893736541424196422701082778260863786371194390268888164315245067043334499390941252491717876689913078977188753554120842352410632369528219985074590439685812816286179410889448964609459340847542127762964324137901716195812910953158799790290668829839915901023791790938888944558770905889703319448896319487929883004220555997624144103313842670490738405485524414429021043226537033826635011001470285406000688986703509172753698113925150990199526795602556968184922066320094468359912604644835774497711089662358105601548152821475103122812414988814137853165560841553207047856393730345341209115094293325919925866515889339848379470582841822565720517808187496982005445270077093416870680754786803245416532538280664732974967842495931400640321025682284050506767293405950097410659537759126605923058334721666435384074)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1274163412085565954763347884287455269233673,3109858921414632362678088967183,2139379227073148374307590415604,1274166735317814692673022323490898125792520,1225142812747953741813633900685001932154165,232515310086374532487651553928950692009005076257217395334136150412318989362513,284121477454383237738669395,307103760846235939496830292,461847149182795861154800983,24340129601038615233457584094717277,696982703574088819461061451322748981093726,165507709779868097518196996875014645090,2416730997464690779602815690083,422939871072439804498853798090876854419507703546561271970103305618,3464723423825426878454610358561954918424035742732926235127642714285477,38633489328255517099517408230167167179445573101985552275026253917303752164480547544098755142616556192001556751867,11374675994064712695148110505452161240195671551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 19372313666928251164186348625424599239879892340633027816734838579542226806607380479249906169885640479022371184878533253780175266616895647876393288779245044264420148007246032965599165150834249296819187329448723373348177878601684855931628422711920581339149161994502463345829463772245451718022940577597831265727429181996209513523635736334719085609620062985588507646832478842628156956984093725191760154368000700837425004437989367772953015623231958239890717747274420562721165542451863264190599805558636553140809520889505393022055428783738118821821617510134618907879462608167406456503035064464736939413701092003849084698023385456115493252509166343283811109111508659747328128202660036762285644122631482082373153047186298063873417105297214962293352590898829345403947532019030334631594329942299306796028457226888542693842565935617737587393532428800915003247326858809378647210615322823835853611479382064738732550127769049208873271810459690404906461240784733687382354606961895219579424028750049744600310172924315043078632978698127147683334488817776131965459851174191401578379555220899872023131019649246836408292955894635824171823533140806454199821903325417862436771554508741975077395139954924706406806265066480073749563451105930307067301964165596965266485839000351970262149926951095857387837259597126421101201802970708735147356741074993370078559340030504275065878820059794811992618784224911109961307960491847840541975519037544906448124628176698795439139013923995575899292273428481258601633361190910957829049682007317712049755914875977552486271733134151524007668973446078209933130410938183965804292578750605331709937477141195445366737333932079824255709996386239174612376699139274286334359892321522642161098649505050303176031984230965780920188478559230459101701469277363074783989333698134144336655878161128450403660757542348834049887197020722397004267163206034500649342097456099132486660673272301218129188790031892575460135415127628359853649056323218146548285415332058115618050608829916159539030241417915829569107289084891383950115675562431738659512506635129685620339850079081484108383438109406902807924261220051838202036756500456315923728693811975638742006579791170610335372209448382230631498329531647990961240599580189760999444684848537065871986430441253656762631262975333190389271785780450267203919883466879832801437141295513605746969533302415589477890980659463971309028536484631940534391483845958707769341678654273662085971595829618741659104006899355557352084077753879332790592396346629141618976075131921214144911103522542087038957806380451629278884727643529132726981610719614446343505567770613123566270097477494931575920441711562132617162227966930432669789819545985346665052926974645804087435776500199729920283369089521356185002662662696993960246566258769607892116387882697823211105530988400500325820507294612480891436057950435508671975403563994976221462227370412013292906)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [193451598099274489729492524,295005056854228226041062962,16552139941676952772131134916273715,2139382856949714265776266061365,162184314905402554967696391214505010791,696982698705854903083654755735878830335592,3070244840157428127491186435768,10304702164991035156725125017773988,769323143817775160442369645780816837591153548802664358,10385851542738602978499239236577217,374784418923954293264590787,19797890041790804217986280237180870,2505892903733876423708277286855,155537363630074483623923312809081055177,3070233967941727076852239116234,374785747035486605189785548,461828554846755158048352206,1328615239042711351138387875717699641550801,168165922333026845865805284418285479891,1822466577016127052733388957652,253901135869125508853245911,2525695107773648283055474550744,2525695110135119790055116449753,3783299521305050719057461848027,960849276335010646989219394831348487276977704111646689,2505855422014873001692840208355,2505873560772323853564369971173,3783298310312817347042902779879,285340734711847580704876520,1306833179064121069555352740368888683046891,308308849382854663074555884,3763492480381246611295070234605,3763488851832612105955277449198,379621450331966117467989999,276871169560024181851695088,2505885649293406934004113483761,24502408684908899866776931010029555,165508034357877941549331317120837101556,295005647258153567937767413,17201464286141474253042658635294710,155536227815159650196889953791322105848,203123447468130090729351161,2047287610133040995634280564431437151086588,23319278795876943833086,270820635972375050818922495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 253051129566555307107040069780039624266542891956170149941541190803162892994751196461268453263658245496533053863035550658071009113414868728965841410581886099131069762876345519651236170633861392229306220358761626868927136505987357543336044781150306886620864476686780694050279894178274251706257128973815947536601662615626830701831959703404480564312898763715391479440344279796554081126430609407228758200861069878027150964075147822873831274430037070074690933714570067305511588848663797151959732751531631848108889227464502607840442580515289744601774355233590171478615465660655945891662157792685110038149965113044894930026020177543992610681811849051307190689078607124515212626460646792938623863152503415171866919092543826748263855159497200055855528988067759417645900931980501583215192547917781389709085806208273231989770500758304172605654449536516033596882052425342624312542343446301290945577704485151032989055233822832440989355772943212991795106816229382837313979068149937875419365250127379459353892023458361826177380412294615252114528146402117138740627718655273728587495021611639371321805399252690290701226796123952781333758658556499719480382962613032821471529143174026426285884896840475224348718117069725820274940555817328725803662513313867085039105118587730187710509138932515784619762107954852601848376649084211659900783998495526921317500179517777940929978975438495193009792862004707411740072648476674595824448956472853916716098754215426083538765808128715200451735588035333949477790437349789633200815377801347739656512773147326776426279952782109210843239757085136054886974960164836810533544967705751742564423288470095655146667734174922101967690721735796468050193839299818059921943004045257007033432068985030009180310501224067762401709879134858420556782961368353164628601891904348905601529613351970765703061065244885503675261129867683045580591079199436412830813633388014779333118741690154349762349964411729908324739329101388169215531019380598564872833200722412616544873416196192279915267705008576962592020095957763967782776194833652143693387274935614127921038671469973449700832535338134352099632924771101513477779325168405781108251866038838208700118505362460776417728661696741873162293317431990944712348439769247025581336566354581649523596985135080348439477268749853131659132222648023287925757094741736094094187155393425988099455261068884702201562090430964135927953812123165158286382265776838353020279507478505135959981805573523406934944951781355913849625327498662212078393584543405238618940757325984506888725287531260859303284967838909673250674761660319757712224352708900318195036998864963416772570364031745258875247044059396254962393076964945265501735531011172428429630774263733652076278661228818464606519948333692433140820295124022549216895277297299830725742818784397169960695771297775247536627327002040946255528870081698826776394161345509489041903983857213452443602932195817301757146144830783610460104558875479681629835043135948365990460826487769769644897518988412078262593765361143558308287072852459710524878284323456952)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [33059411971728812845057,37488252021223999973382,249913038346299138246847882733287090185,1355837825962051556914609976451709145458702,290167877601823504884574223,290175846847588086878775312,24502408684908899884795727566809105,1230603282409353191006351039777964958165012,20203696714369596246749858442815511,116070898748993955215157273,291385954105731089848117276,2971186667866800910915966478373,25962128096456822802563097896200244,227305653569578170133162044,25962752060549764262578407898851389,2416720116099134307285116037182,10385851605610567035968202602883136,696982703330798950301011905231397888141378,483584496656866072398342226,74445774203719413442108641271005522003,94229997664,3763492480380958365525756192865,305895130102515090966095971,4278471909355921905637562001509,20527908196028086056361049107081318,305885831952626452662233202,459410260377623521054337142,295005499630151179220691063,11107110618461406980922776284980715780295633018,2387020430027470696815352227963,17850382531872038398223483368843392,168167626213910435128985185269029415041,23285474029140240649479316111665285,253902021709162212166838406,203120790091970217423972489,275668145617477685215930506,29856974723799454220641849069545617,3723878398533872686337485449363,3109815400085126236027799546004,3109815400085126236027799644309,268405146651481248755067031,3783299521305122741461758978201,295010370147117773816506525,28883300214535330769677722660808862,19797969284462789789188843414661279,305892768649057673128716448,28042221911050895468706,299841940742315233133209763,1350402613336522240233946066489200364628132,914746799889189085788320324952079732975781,3892286588954501474704605456550,3971514751468765812298149406887,4040839403409636916887861602473,3921997159638240410497545676970,3971514761209655621493510645931,3892286598695391283899966695596,4050742913983030149891693357229,3931900670211633643501377431726,32129000735384866431295449568913583,914749458669699214114196137807873013065904,111664239264854285348731183386030516401,914749459643373729428114477731924622387378,3921997162146781427337320999091,7493731023891333137299940461641261956857014453,7871399994394492372731457935418596664566610058310437775542,164844069010805937528557847453176015031,1350402613336522240233946066489203585362106,295009779797226828402895036,7493741914255329007830958923515170754182457534,302266581756288501005002943,56377825827973983316160,249913038346299138246847887142071052481,3109849250008075445639590815941,18093989320935847619412965905246406,1383065732876925170937444827495326632323272,84415795567515961177601501204367517897,3179183572322215534766731339979,253898125888145605391393394132514777294,7493741915586260765646334495643692962712594640,2466273990020326920764349262033,411052931922660649335400658,22067737062483081221959263700822228,3070215825937757376390993782998,6302295194155214114343892138236451534579747539919078697182,268409573870074366037436639,31436566948994058135790,169494581906288471655308763694309320946,2743478232497668579598218176759,374784271350003903954626808,310731571484824755923855613,2525616520510814678365701941502,25962752060549764262578406019606783,33059303885337755953410,3763492480381408787072150284547,1792733046039857280826529818887,3931900673015845035858402093321,1034570063735885040519894489866705799751950,1274166735155585137285379549861929744083215,85080896402679373814301015759250827541,90986684550984061440086087666515008580734752532759,2466234086612545340366073211160,90621219933226021120842209127193301064792231127328,259945322245334287285594401,30992789678531565876379096182630690,252571494337888312805841401709893789988,4107749086650345768,1663990909469398235086463445289,37487135018548069378347,33059159596418252712236,2047307549526969234807441359943370072664367,3783299521305122723869572933937,22716853391916786698027702912461114,696982703574217560394166525173456816286017,502895776268746819076542077066179230188908804988676425,257528356446190115055905098,33748837860482896358188916876279030563435303153070324069640526,502896873064084296795560364007159652676395892986554714,2416724952245188803117626337627,168830130385561170621653677934900423006,2179001773910124906287098079584,37635303532075701676387,2248670961509706490331322045985120718825837,13871760494860150426920839419245234446411770226,22067737056437418890038610371979635,31436512846421143693684,66505818245925492641860737593748256092691027143030,2515714210007956893611530135927,2317695794468515452723488106873,31436620998791220078970,34831578539479455082875,308307963849053923833489788,27452034081501942360445,308310325320560923475388798,305890997725591199973976447,305891440447448977056442752,305890112173789270858410369,301054999191141112865401218,20528066654770966602587654449277315,459410260233429169751370116,2169098254481609867387779131781,155537525889351312689712738602470091142,162184477422205975480760238734799284615,10385802025136883935279261779667336,10304672454427731124352693495114121,1208809257594156806626266998314884639500682,10304702158946406058651975116925323,10142413171556249846133802480871820,8276074915343750101992632363329933,8276074915343749669611879468181902,914762088850677948372416124251036289542543,1355841817297328231270419952432262981888400,10385831735697826784416854743263633,85080896432375420562882314982115387794,85080895838114635157125884663571360147,206705258046713362281417404018794932628,84415795567515961472821514555293182357,83086648671663730686843616574586759574,696982702518977619131554366400334152903063,124235132778921410630245824107710448027714759895448,15700938852936934795113574174210047139876972953,2466261898843615275038140541339,92085665628270618446059007491689377335153338919385,1257898212762012445133373876699,4090226434055945436083524839901,380175310703648249740319280444387830959365997758032351,2466237717670549623838492699105,1383055099052919267855436436452613795817956,3763488853160777663870545045989,10884026937243897532069148304969246812118624744,61388109313499483281547761814523914308360536795626,11463966107086838174090522031710536336195496427,297428074212398826846366189,303466651949645713753876974,220049294332229100688910832,4468072241212074482,2047303561842684755108614097231221586864629,2476177510334555939558418131446,308312391463996776758847991,2727453749302971867924244102154047145100192127763095920372560773905763211852917246,270827720116710870238636543]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 18141517591681842556643238916562711233496607328171775465118554137761555755909792905304289050342642058392251140116385825861244673290586680008008809383571546386048640511868412446336914891300442793389108828508751108120915436427968254131453818937559653046343250918552610009865310220941025398316119286486556518850481206465518135202292501305672428125271694090847004973432086284326189802707129107232879180281875505673515440800013085111206345214198223466697922909852466499379274004972831710275006512944044670011774723040350432807684496700421959987697233102709168829580491821403341109638615198628779605152944937668679005485194050573727146791488339931534963322143875618351536093528159934411500701227564320095357506124198989130892291956842781601792580415637525407773142931772312693979127899803283744319562850461608380127713908354125399109556580619611984319510913375740034204708963052739286529231112491747321934272978535635260035819941622991721479742148231273900776711539981281592629222740112977725773003554881515318116684651460938727739009485316896166762441041782672146682151628256690690529440044469787952075110929595414441091867283820622220199782478603592036032847807109390280131142193783065980454216930410835209930580287478008806504428342915371112610678669354728208349762102040349846053186953706416219211212936637288516019746616813401663152351979495475954776592906551018632709164368696189019356298388153749149607408163086106196154352540066065723205295255671358541181996272651365992843072472424832425193493348083324646148318623364547501795453247654195479721967273433490890661400191656520549461721696394612001202173762198025612170344102390519975536614958559300064531035070331054215992957828991736478042579537871889795900417801453301441222778930758416524766906981547537209742562690508933299723012607335211501360675735648656496549274412040238471595872871641617217846969963106384535834040422499671027158081596682749113825318525707779788339197608215297859809119489790940641373518784152455890599956659689157474277765634367760064925796696611930128102948467172844968376887602021533742384975013605827144372794623362427016269964108445076474645757356791294451510453108453728834072761513081077910977107455680870287712632490212207413290126841404717460807438423194498129270788849654931507829209037576473025649065268704872816895614732747071732164330889368854310790066492641579038953721758978138289857426617859364266285004395242297692066980625665101829961782634004887503936486250194880932349105062705396972731084631048351834775832684868459806983909813327988485248693995817788741092395204959096999423231105735411747469224806570673903823867862639424312635300339107791583745806233525870861869377806144424364930985938513830173553014280444146409800611513602809795295516709289890897688643074752300233974307361288246021784523780701240220261424153622331964223918550273239595564950900530379937441999529226498101015590609804357116720514971418589014970639255507677635708244419157331697418871036981738007482524505817164611787097088513143983972522352595659300912218850137894067439288631467481963781150805390604342479144942782830770414251432531948281905268978514250271646356365746617114559829979698986305078712932038378307137500029052079007839898184414836385094047817899332051021952955352312280444482191370432185226112753470390919833033201851728869403420498293510423129722922833837559637755893137006956126140537530803480404269374124009515990051485641091317704800175425801032406179239322272342076878479963042001831392371366511999778822687002088728208885408210819602339242135347417907450625807467761022429885404776489935223766251375087921308920092060685680010972777725110777177451693629128067054060698019266825277)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33060024428309432412672,307102579389785554630388227,232140618852133339080698372,286548627387671304760994310,2377097571032865119578751248903,7493665687683042392767060768374501249753754120,155536227834967902260213001824129788426,37192960000873484823052,3109852884902137712962876287501,62271963551311838972215104402810247482402209354754741644765711,1306833177279249217391015669432535135562261,249914985616125770868377612486201551383,36749859820935689579034,3723878398533872721526152505884,991013915901493646626209377577836809955870,286547594045645037872884255,276871759909884330202278438,162184396074659886682524796468812065323,51629137999010178478624307742198234405896309470305830846081634,20203142045896517683165678238182108,2074519502297913808192951903103863506021092,3525793483662492838916586089195,336095397918854265183120109,11107099725436439614729562174653084868143229687,92814810531944917337106415441268381714096418204415,2971186666981141018193452116833,166173459780896683451999504693614685029,1372167394649112762597458120581828032473959,70455412472758985807693058785398696808,1742357385470786565444790230000850213022569,295005499630151179220855659,93912051797203021624823762235389079044187378428785,295005499630151179220659060,1361294975150035880075801749594855764667255,745385941213488802263410053232795567211959590302526344,1355839157542965337568761215518060987034506,10170315967967754113184236115527076840156736398,1355841817297328231272338485895518146014096,11107056167299712870582996876275898910485261201,151546921076557315087465407751392013204,379621155166037741365799829,264781025523790604961164184,92815345738931340760986435399607329938581224696730,122303661740750168514241605513676729243,168831428420178650098380066081845193628,422945697620602913320868892444400555040554768428943724091551263675,23131687690573963163195781895759165472146198556264248642851816815123768601737939921871,2198795515469357617215630552017,11107099729425665065227486685158305854154615763,469168769765176903583173495604010954794910392368469120332243049364129654658914940953155725710444817311798557653347287,1161605610549153258707142139227150589266763878536591931619305081576602180321529826790487181040705806057111944886010811755855764579026981274528767]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2702278360907275164771057497988890991433056227484501300481554637438247016234803028067991854167852179645405909260545316226725404553571231823267445745641854296498086332764647791496025353687807400255112475119941265295642661130067182068440706117628882035238453470823584426627360649184665924454646005270809126883914025078720426125053934603138345581152203028559381204964872336149365519352023106412432800067134748050750644388824463520202965083431761336846223349084329404850028745459253460477885829593986478742949956373357024754496684462271592228904228044958109323035819017698470785352809451642459154269077081892379159982657858082846067978888150922279706524093096942922900979000802199439171161193601265856472079054437007365690552874176916333651595735394665051223240882802654927651580713899490721435142018427632547916097580392049500767817716372390093989366817841074232386118118342549936953864455141575277135633003650499901747873942012395339979148118503372888000234111578781192391644496342747242973398747513157533326480053374015738547590900206421813768777772696582630337526766372683336497158933861526279683592883546897917029070417067957644450246971469999788510752899244322927177681625343750390435934256782155186651916074498128250375939996794941043684024797613210304815970873191641340772394251207585462211698216630405703973883302801197786989419541114327963025395946732343437408137600660664746755344493552891526124378252023808106754350890609148482495864448262026753969674120489585694543603060414233497381408611026974008622659924097261405802769232244280599413634211558092181147463160454399725776025973871398804477226626712623677294176489662141172778282445668816721216080467585105532032253151868379390079113035241743402826080966198808191441678554537510484812256283085282221865409669144553718781322942405825942801925133270758082563414895918305739179456209690575013269055058857790391138542079722268173197991556339649328018377005232876224793479269990009539709857339896284941453766561091355786187061617318561570655962475282001899953327168517742428329334786918400727613837151208989234133735261798478640452442421960422008136276418847731974357635675956189888468365640368752073502893928513002647638538927578484168956707147513462886619272338915700841011753517737621268640117068112574588849906224929813680493432662851261382944497448956055910375050970448639413991707318460007509599957298372187425080887569757756693010168404198651099380052403987603214047204952333904243175023639722565384861765731569922787945792752617727974930261547775959356840660011127971683000265138286004978942178440813600557714940187578303511838054869972606867308277378652921964130287194693345163311084279346633542427172265387498333860789756299592930568980936071785059663395529645307506037494642748523681069862509905328316941498467523919063251831894888033721638972784477663841612668265891123999969809999663998343406637913134237447697037059664919328846036014321129094434242510375951889813674813064748988925589588232721011765888488264812989708)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [90989360999775974160479712074369548528346035661982,37488107835667181907105,754357002568050955890390266808908291249559867724410027,299847252377682207286144172,290170533932934933614177612,24340010752750362258767647353646418,2129514395926921918788456295763,15254075620891415865506705872923989,7493540445160713799436724301084631473301106007,24339961226687048228242968230931800,61387797015938465480965807025547766553805410413914,222469064559145150310493533,305894243776030252389772639,2080014525801965721247528984259043729517920,20527650699663326245325584716803425,73923269767097693118195486167753230225847151550302683478044005,29856974723800339592255804840258918,3783299521305122776650426035599,33507798548936882687172607150042575,769323143817775160442369645780816835789702698442960338,302266581756288502347181523,20852704053090278261059546263072213,1399368713433881245443501232614252962131415,760352083533354730506885917314541114002526702339894746,168827047380021262749158692696104545756,307104350853815922052738526,19554233678300153738670968645365216,5709671416650001182430174320750046927195123169,232510008790229281021025045583016313280245604262753001880515278828118337662435,291386249307569485645393380,46773717306586240691852218624334817233959721381361,2505848168460459721477325630963,18421635229617928817938947511187146009670987252,1747775317402085072113234623845557911563765,307100218206544118195170807,199392961962955412395102782254962552312,37339579102378276302330,76734430544409789924253441754222616849304919068897402350710271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1358459330605113769773334634261523993442060925762014930022665868710111940966864811369403978402857772891725678596911640076901352547589372476449144081339283043608032322109601735605294365433734650792738358578119895742768330362170106237714814595486479023876929406319571596533912472079737152936002362934505333295295950944478954111257352592408104566384301038939520891567265639486600325256518733612514749983244857370390025933736427741449520265330178738645058652508198843722599249956575089073322330209978147180049749695752045913067016922116591995947689655218486922171199587521442613494078732578577856515148108192545070370123786140191224983399608977178391870391819716943650742202454335386536932665318145583919212683044336323046973222245295707024294370065973228147533293014203590331686360881999602486884402679340450101788589547230290077381927175179902928782402336537077639931514273295162213222860201613343342414093755682221692015221837964584690159264680949420254258877873900624377681624793534277034723132252838246948215758574669207569221975693138504601815740859904389355721059703914780389653336064296632725261887779751343921034271323058077717047475187591617934370337795615897453595293384637199257593568299750200854284282826238452936722929797877866244881140597628576556175143424525271775492844609451076874573325848762302544118746694674730538771447734421746520445206094902845427611494016424465842393809553944356845403352369884341017352678894686233234720155957992424640243703755907763627194776042678116919497856288207811315139909057506653003924350365112838001951149285202570967385911003970167573553735097524340081175036748955528076847435476689660970347885884815688657545760570805230930935436541306229407125604063932744835082087940734071525133210357110902778792504302037387881543167656838735518788083605099004163348553734404499239217624113183580072941784312477754313591528558945149820708782372605045895390637899235113082458875029886341170714201368413400302418939112591686099100180091809218990004806375509732961422283171283186350773775709876554071616701371489020150747919104581337951224333462267970738946776123078047432460910851656559610295883138975523350273772410153821491402767445448828878154518094204775468493622279487519550716155710870214419594401132506256618927449830503033026429725188839250071949307864696949237720116552849705546327039667642691127939104133805991186490514469675740295876862834803337367682475791098708749995328071483880676199423007954566177645408156966062814009195003374619580913046416670307612521276249789345479776639268017311757484469899097752028730508872384495538112571597398512844064012746569212777644968525591221431151018436647589819819429775399728271432271999849785688626898322530978588732424203034080871516864679954196511581427432828033208331755051290556969643592614783104328891703234036150881290121768759885444041649129117629339107618387795635900297764019016546782830010479135966380)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [76738991254134389039796247067680256345210323833075318873894410,25074475112280325379824429472114456958491776616222286837399974026558274509964105756178,301058836564314606005333523,308313423580819617781558804,2386991415808124235677608488469,618743462390627966974150782576576597837231607112241242645133995543,10127113704334950619196780080748165732237146098005663559194,373638795499210437831646643163479223228862507447472984696294549049208690454046,13828062789775710001088009932119039520344321569,3723877189607710771740029988386,302259497341767516307959331,299847254161309967449894437,14929646208587667054961133485567526,84416119897888222538150001747999338025,6302376021407586492284082371558562161620939662001045778027,51629088887299602622025841665249301223292963806309276911414962,769323143817775160441801649177813318805668331313704630,1350402616338358482909352967107745107062455,20528274684314352480884928457846463,6302379014197564363863788145601581382554933468634794962645,301049243176385011509767895,15173035132295148428980419835473627,25475944480814817207829395441790686,1230602618687999198556002313456496120442591,379619974628471217819823840,37192095226146978180834,85080734143383199721626390246577942244,2476164204180808097878546820837,20690553701682943596173550993977062,1377629193944294857409098769640040271195883,19797969280834093634738913020620524,29856974723799454148540266781781742,2476177509301538271429878001392,2139352630262322930508833763057,261159413982044247963119347,270825063190952745406738164,7493540445160713680594480529688125082985180917,28558900509164714061609924083756791,2971186667128732985183248461561,11107023481580862471867529877155352060460543739,155536227815159649901688005416440835836,18256278320419099347183525222592254,3723878399419406447471489756927,36749283285416058597121,2505885652245102110209297264386,2228539928253491229706305449732,227305653569562776970374917,15254224195458713541794656292777734,162183666115914681584691928581572013831,3109856503562993133414639054601,85080896402675740247755807804422827787,5709671415984737790900041144030294450558185231,691536856232048340511687632346929394364176,46408252830416905764208795625849718115499338051362,1361286998889536086218461504771320827883299,208698694095027766174269825507474255652,1383065732876925170937444827495328780332837,4119731184140978553876134229282448890531299539390975651651,287759176754980183470485316,1312278360413147986811328336872159623524172,84415957876310391371615899266912563023,162184315222357522151095008639450754898,3464669120166142002061382615307731161209206133168650823560400421007197,84415795567515961472821507958223417182,2060145019929785963570591346527,257528799168047884085931872,138255939232536870584416698647663751009,25962682755250377431154673724075874,46773449806549502104435078530350984275945426693987,61388778450205602554492563067688520138807860735844,1361286998889377628683178810733422567501669,212686865177167964631703080961911336806,212686865038518680231740483573186867047,369446644592493,25962722369331634563323470496051054,305894244748919932557602672,305895129688128941343551345,275659882268902548737273714,34535655960183509004147,290170534095326230542200692,30107680711777067642741,111663427720848277073769570917001867126,166172485690399667443894345171471871863,4040839402819269048934044282744,3882383077790740373746956382073,3931900679362155584742921351034,3852672516847891247149377400699,4011128841876419922336465301372,475132640253235043298848637,484804046810152076696498046,494475453367069110094147455,479968343531693559997673344,2169098254481609845396737535873,166172485670591416561054809473175433090,37192905966481294405507,111663752279016017347924333228500070276,914749458669699176637495729778561074507653,111663752397872769705580380582510342022,914762087877360002111809138383943109980039,111665294049155022994679702667362840456,479968343874004520978755465,151546921036939606610116493107076181898,34978161645170424459147,914753448057686305576215594573976434913164,914749457695955348776244171627310761815949,15253956775020424180203468629651342,914738823872157446220303259409745052839823,914754112265996385835822847701965484601232,64482508757076125606225608628370696239612034635816880346804113,51629113491057069754206945857921769607188370073554452368240538,4327494385573033275770536954829606520653635295272081449679162109079475,19489302102314626201896044903900212634589029609457470142843915840962987714810483617791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7427774616761423892077467875331789595579643052265736857566484678025183498501452319902414127261991751795531877523010704223502441763368507729637358666809848833039909047820733759029359652190853716666153473364601532960140055725375775632322808546380135215676985637735198268324256186589507412384662385938251379988583990066014084159142104736066703372119084539703491230904504941877112228730655545170613651620695131136245864057172461655250299753958972347043413287565841948397084381122840473515295604237198047986579451898631731415509151905820643508385746421560971561702403674089030965130625979395773018900372609616553357425800558101079473895244389798250398905872595903408779107077809441594608016083288884784520105200872657956504935527640686230026867570763880165419552146404309728605931581902067980197363455303905232598565491509680824835391907459133012611442328916513186355056383667982256543994175528357922578282325724949148252787197350625510209448329260277967288600595519215411582152624969509949214582141670398108811020825055592437651407576532022319226396258944159882020342733316955210952540109949499363940478724221896967157267628761483134947341920570490274904760907736469790838811394417556269057341148137764704176153510860985222083721814211289296959501761021214796572218652912747533916194887024022261644757351445704459224909208517944288843106374085227906514260793340568516846401527387710382440622501041104470179374145248143136733517449953163582592814750794229777339354350024410677913645143518962027006395549893372289221051526498514848035932575706395406583095837158660308316726493459559533740599168367070437522327333369120959601816476551441736604380905124451212658435093478552472964327076034048392805225595869595115193046051663109640721824497394467063849994858857907970083471619098981441049286436846455953303811636541232055290631019701151030048149999879968435418217274513861457019536925326377633908091130556646269026557773041611005621567694715567913552967457791507668030618024532040892343576829526379322968192930615547778246241025672662411096185887357595834689859949610282413863456532352909321349865307127289459702847472258385323350306757296964605994042250774166150023907021189987674553171776717793749471336686846755676912710338798249679216780112459933676653295965940406028915838136849494716539834826957773058168750972683050469131893992884067831012924583499520045985855625350789857254333054441112171690790428552979354378496790419401392234359906681447445986156994320940150456172893872372838003730609869609434690070989451512993886009109892933811238405777864636681603906302544905237513561845430947423930590574773535848354513396801700421474081501148318438312145523593160685966322089550079338543973786107208627874148396440253300451279766008332953927717652855909676265081633436319575045166675554266878771687634660017476580312615680545599480882660776059257379270970255277923051015039335160771886817174875319258817595805360904666089233457614385480343224225393419844948527150559367040609132762471244472966997369964438171496072072594077773776752299757271649046775248111458895077874147082420360416896028739156943086616341246069407331763644802635464343084409408776118667516556469167593617076187922683286965000291527011127348969267974764846302603772105)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [290413232182184251970169601537277902839681441458335506515257888883496352755714,275668146175924032565719044,168162595631566193864659346058382159879,2466273990020272877568820817928,696969406425897053925368457537443566366730,19797454239743702809986264134234124,3109777922941762106782305300493,20528215254728510756178784722497553,13630888574881387629948059094626324,13630789516704225927292148277981205,78749331284332803279887822553819789746561553914744459527696406,493266528664461552213307415,473923715550627485418008600,479968344648700631291539481,470296938091783597893890074,484804047927159147990364188,478759418901152393321525277,484804047999225539195056158,475132641442308505797406751,3921997160081160453030136786976,13630829135621776633729820454432801,111663752278976117483106659851211026466,13630829150130953333196330930286627,478759419207366377093738532,111665293930341797132789188261496238117,117293000137723868678978948822894642683938599874599,13630789516704226179506927188389928,111663427720841018796305234298323677225,13631017339982825448426382319431722,111665456209411159274407334344532439084,7493731025885743187018365816268010958565421102,111664239264854285348659116995899568175,1101542558775807814571194144602913114813672766236274738,28382569432401035280886846384645546054717480989089874571454684613169131573,111662454066129125075743457971095613494,111664320344970261942849468713617600567,111662454066114617965908082420999139385,61388733837823510565617931183775929344444240277563,61388778450205602554492560649246440999398040121405,7871399994760269239041211990767887912113440365157561446462,1742413216941406617474585339568209886457920,210377886208024209373016129,232139438260286119052849218,92451130218840630637493399833571052298086536097859,28382569432401035280886846384645546054717480989089874276090604452679266372,30830530399284500837718460707811397,165508683375167337294772764128053964874,85080895838114635157125880259350736972,2080011867345974132076659447647800379879502,37488324114019323523152,2047307549851606683909311612120307435057233,111663427819896780467443807188530507858,28382839048323957907374902311295762198092246042471292514829034344387194978,111663752338457693482141983840446394469,23041896886558697577210145881337958,162184314865784846490311425783475122282,166170051781438978803560000545224929389,422933242207781006111008620032681701916989666372955827645986386053,276876334648336228391530631,4233205324112886936486071091040287324993330576582569062903557418561678,4233221793419716382593569207422359775691698691058082066488737542353042,111663427819904034612693334119303557268,208713946784002256839533280177427558550,13630789516704226035391739112534168,696970071039894946382862043457019874259097,3921997160671600378576918294683,3109834742898240070094595469469,10385851581423638838244436716859554,10385792149422749001145461331374247,25962752060549764190501019967271080,11285527438509498233835089965977350471377236137,3070233960267827496788071067819,10304424798714567733427097402388657,2416735827854622320783062642867,942905324919530599753175105313943119585617623387484353,2466273989577551046188070645954,3783298311641217184497502236867,295012731564574978445979844,17769252900711872168016198717681862,19797810808792143196604501081731271,2505885652245102108008663396552,4576211425201860811,28337477656300900823245,30992789678531565426005931521192144,261155133904987820138934484,270824178864266266725855446,291380788044465580995555544,45610204528712211649370928120541897366804505303646604577112333400079610107,769331915281002351563942792419299640976087614538133877,3783299521305050683868794794358,19797939515866470812043629432549760,2466236504464166564022811505025,51628990855490454631681223462924322562328015560162367212106133,414715563289964738217910816095817765840922529486989901907745583531,273841414019218018169861493623111299503,1904776274189779725804171583572480947865885289965773224603711420951283287339053489,232516635032932095435177621722833979851991025636477730557748478745049203749301,754357002568148968510176625755590566478533627383460284,92084595040054586729189921534781527575348125577666,28383337887973250633073987748475563201664033209866499021728829763061297626,28383337887973250633073987748475563201664033209866499169302782352737710591]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 489794309537471433223295349475539922874984884369737370009637384361591020826842471971803515594560968889047362881805589231477054576244318068418376412755307867570864294626436392653719839493405140693683161053778235291452790494339193084595339577457991497185093292843628041510661434574768391652041181084273217139511030797444666204480055765890047363154518801601985949133573270281070595670348861736970518664573176465760111627576201254443254403481577169251731081887538931947946884143096003434222018782388678909221790986152048133393896582535075466380243446510097210639415691069464784950257126809438577185008688861537949052867972645704424418969111609897279110534699821876318804056793310898870313997836440200625600156192398239933114362528585889650207007140569332717001959528737982078541245184472608427621061019718246363304704766315296418126105767548536945228809067768889929080820504413152844792597464339091610834626532087426976287154909655825146802120858566948903601180427457710144033880372306787918585887996881146999455270938064705503462285807516831282231996562080064231765659327505154531821773667873089909600306308829848126031923064477494649268801985659811143168281306628044659171598007128514813462185308860755794997575039583060424907087898065968125756538850491774829145473600408203779111152562038749625155842355664656222312233051742267512714221218162519829943342212479743289433991315959843374956553119907084992874994259645291183044579579227806004946913604186663709858948945913329906250565508192340761668470762932670139598044518405511765860079483340723458317010133971840783168677763757656283346856851317590211265798517699628081696415850959334528807310231156334437339709916493144684907217305358028776201649675377446207890249005295698092888439091677525185915730586813466573752884092438161275791842087269252772758604577624201012300300419813526608410367774680185987413375407882184207970133741538081343686219736582898050757560321900827199657554769174623553431982386274581893613699963152572708370763126919955049506417928106524348335826102045098261446882037311662512647815039348725512342438381123108495102972529805711909568790005196441291606959521562893817761346326497814561499912929530189624315421415757465999524268306215718079386064019930388125754500881508916250163917760537936575532371976187756560045460414006518580508153217693707550015810610115603736981993381851627537352174203666114506121638493765966516717091450378855790582699868863496373130539092213924082649940129396459633346541528959474635734034822667663413850074309943160070024838026352718167747266542982286517143160594313150552576126902328869643134838068385416845955413781672559928430092723733845760240986918337066928554974308096532093813718078844324315660232603448954242985491183832933489060202137510705051813978406673821937972446722068229489296109075087736160693946902462611869669279231768353404854219906104194553381050838835655412280357750474891197145520618846574102566045154104521874804343559881854797193463614425557965792501092064209028575358958689852689341841359860718941202503822573030688371497721175086975745563664999798921871665476269527278179208832136404936606378025188452863528)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2436561008569273250905637696292,93912587281875808247032242550407199095461487326041,24339961177118580614623372737950554,278084522940468078199452507,278084522940468074441356124,278084522940468082494419805,37487819605291030197086,36750202129710532735839,37339579102378276828000,31879811257309774590817,302267762221753456221336418,305889668983444990396773219,276876482852898336198144868,301058836402119036642308965,284125610047548080298373990,280504588657459513487668071,276871169560024179972158312,4090307440055771812398194144106,3109856504005696967994166817643,3070233959382329738054484145004,2505892905800091855576773014381,1862087913304042560185091044206,2337507670063300966395765470063,2228549599512852503118748758896,2505867515848834523959157994353,1257864355311836881521593856882,422933242207781006111008620032682026514772696239784559831049057142,20203548137384151657264068176786295,7493741923562439789122951066445182179172365176,253908023169185268706937721962045551481,3464669120166142002061382615307731161209008024076296213192712964551546,164842852066229718428332432609404695419,8118386015683550441657321828761608799919223676,85079273245348761317871070309357368189,134465644376358654492254403121665050555739272393598,696981374021574437365432512788460351763327,1687995946017542724742188712394883097899904,502896507599455649055453876620739255039610147170104194,46407717476387955861424800254378032711136975827843,6302196416374757976994046867360946899781878674762000249736,117293000143174368724841041185808194149127629353866,9023836641491417616955254836820492286915566454601953719185,2486041130340668893880459801490,84415065212564653396971846764115833748,2387036148129485328607315800981,111663427720841018796305240895662044054,75530207811354491364332466015596309469226542411164604779180952,1881880445199297638966632166297,342141060322854506272469915,109625290238385477457649492281969434623558860059551,271419072950181132695906048202813260008460659156549313593239682301435555525538,19488642436583761706233813472476316033770937578532978188176821981626662327131352642498,5709682288401640689646366534165284651285623747,10304583255039596334212659381973961,10142323978210235342823097411908554,5709589710994398601618888193412633170004653014,13381971624003563297959823989270695592199369691,30505942512520507894598563736073180,83085918386032233683047832667863659485,85080896313528341826275293399736103906,301055737060904061247468515,696981372966463275720961035451447728976871,2080014540567569833150925644613477519569896,10304662511008142319449672326231017,2515792797565920492434624885738,914762087633971095331503064470683739501547,212686865038479993867570992698153219052,310731276192857165054096365,927939547974747280655433513662479370962976230299743216,3801447146244125682,3783299521305122719464814523380,305895129976396709213680629,305895129976414305964143606,143608950130991412296095685754019604523105660449783,30505942512520507678364206554199033,914746801106212905890250222463366891451386,1361286997753582499129567998439486859260925,212686865157380271538707378892490716158,1792740300332734803542508057599]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 10088468827618770559346604840061035476323608663856035506331193183569395378650354489497982455314822717173525552493151744624484660862439096010561552410926108730853838923146278085306047467684364097631801802702691812427026531229626881102727076842083163643279815604854656587756196444926032622968761417336082179302730057302502244317815361972219458067505480973685422644090180618996446151249215205313747366280431225273498028299892027834170198324380147378953406052343597503395588072458524250122058203196094518242737357851413985512536738969318137627513122123722134872900950826366656444432668356136327861253903321658016816613490449950438077033979854707666631503589815229550840940995488192693127520855176368566909839295354247279382191266440522973696276334720640582444232324307365478465066460103879774898089666863970983356708118890881751209887031882667774676939234562183815782060742873720155036890462209482501372445430763651445991238670996564796609604989848505526217105930691520546259563215588989260541459214740083793191524230394489741790671450283327762176981576489248498603379065597630505444514278020606200802646299904698357130284088630867312108316829455485344750677499441300274434064350458380645464955479284798051208353481740065645029258475548722649806339392218874535340292475263919778598692738257192380721260027118019951539153661659536330302654837982241941518862755052490133836781411387466782976350328752487755661351903533946625573884227088591398877657178650831437893727687698345883635986819100814051506164826807639410276702435060815861942451904650164533349696880061531133645205154384455991542815160908740845568964390242236749578842354546656166258541446064151912753663738564128252690720243447269974757345632536121594854006912375194551685690397929801783707926347103896530397793485311440417032451165412646128767044580891293256574912903884257073088845507257867954034862552589146855087040627611086491615040669833842206379275488774406584571281171104168758740088369177083383745581650484110014622891662071778574821360735296483699613909146491583421917293507387333956015200890757931451335149095867240544326839989585220839330865157751141426925459541200664687256922930814963045524126961416358345824638119122267378424148857382164186485030135383686673782433587731256287179111717553623729811864270976644431732139164039955468508528749711798770639162673020034269725178383630676907334361999070795744512108730082303348565374559355546733151542157980910862896611348667644810707876766941873411088891814611957609255865387254229139800904051373736834719282691887004224273157221462563891220224948675642589454710934817746457010749438807499663475594387296535480436152791271864492840185031607665373677025082262503935548095838133932574040834092170031616250235841268085807357588132853962362141711934304384674946523535815206908530083302544425316890394433570024038007359663198481714801490108677100177241725804934945337553884690702542861821459430548238135864008847992997075118992099221345062487026063380947468155857126523428532789185913677459136927874017675610584346047532767259155852259923441250531334402948112495062206313)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [218840368692960791444599808,1274162082857698925283409992866776078365697,34535655960184314311682,19311171596153290128352622249686021,156867484329234935945228283017587602441,280504588423245939216593931,33945864616756353709070,164177183591027513535765223579480536084,249914985616125778837641376060657120277,206751110550833501406770198,203120789515474282090869783,422933242207781006111008620033346640383913345461494872621848998939,2179000564984305291657923146781,170825838469883777122137732508514432030,276870726603950640061494306,11463927961561236205707251479688756510785287203,232516966640302429460866152711272665554661034451419994092179296723669040804930,305890112173789277301158979,1306842482686674560739539740471879649375303,2505809478701620937881320567881,290413231359889422370954997688484343144941015770523390393754876240059188425831,7356481484989956371254913154356663005640860063213246395500,305889669397868521534174328,422933242207781006111008620028693774540725719563351446434648175737,20446471524295478615605792992408794,769334107533191559896432844863090935607971310543844603,23041728536385499426359923345765628,422933242207781006111008620032681458528072004701289534215224046847,422933242207781006111008620032682026485081482389783997378777593090,6302361055631221691697617893164902893046414391552991573305,36750364191111018460475,310731423965091309408531772,28383324381666621346768667577603525286194077702025253556544605305308984649,6302382017951302460230340070547091016502378475061633267018,13784822205727014720189267049996135242481030556327604409099226956948636509745409246578608295523667,232516082906709262037223827745303650607704822775549336397283060377795253024162,232516082906717494180202513304555600251924115959871379236617316881795382162943]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 73361397583551824201261881106907556415008863057943744575853040246407474851730137498948582390262792301732170824409656220150281500294939395052361331777827237993967682246399562447931961416277781038251602487548935607625887594981663007650852557576068377261617805086045433049280234232512106298231016476275380175774335996223811479998778216726435117981163098272471043334927519882477065611874879651047562538289438275005634313098129442899964461750576540887658863071983180323783502097768447800686067031607293713907184510461822773709877962567926375232522842630835249869745172920835118386726595090441503016194703320559437295857211099664966176872717154029154674481891025207887618305583559520373248918927372001764878125410260494153238357910870591077709454116979513604464369115037074183350761218904377910782046863726118756638663992709602679524675527583921724578028591526777966444498313187983307900834650383279023311038662828540788620785045701700684090954517027879081542684698847476213335840565320607016521406333664455211859551259896840278272918248374766042751417284645727147629804159866892834975808711525885117818301173144811908190100327740571991883932935604394499429381804734579476938979747217742641431265669357605151571149506499319921298428411889758170326285531754217912560909854321101447373507303489571670040568465321491082906842464445231173585071986838243807755670193335812789737271317581257002390861550311692889245179127921466531194527201013087078767392957933249757844360535784115232449513041488091565367308158309339048535563998746739133518609200389683051836517858594297057714511380064348843867073967144752587790357653133642518619716076570767102630502444667722602628187513661377132204700148507649319217347154893328428845123118137877989814256746950564088687758153151739284541350009622059299858930849156618054834340176839702717722613517601898899477375733214806770757637547487161650930595909311974708254261043250058270240758194123189438006647005782212371854117965118301304867578852688820799814385732810454157420158285652281588067153446258142368768364402607608005489567812011978363573215606355205972247559134496726941983178218825405201992042143138119879793555327804270310319089782528479513676218514523839573831776960017986724097051469308487206703744099655165148118345022718362509593495792861947007174726520332605471179481444329631945868464864076515442007064781267979208558524061198832098940818190479917064161296565867615104783943304391020920059652951750103223105652678157836864148508139680921019662654958320188529411816945983335255687848974496840360153444847726346263246031550647086659613273972350898953695228854356400767889123199142284759457736741342949608879235148479005851603621701487272777803145557129296110957900955671876975147872824220764253604386402315103436045847352678768982306366790924251583961412712237615942372480731064519396929221932254747204822464671299902189021441198649844108382128140325605243269081275122511527434606481348381781919840)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11285522015926404497579239800282440799515588162,1904721992009558270124237173416069638391755667866758684022182024207855769657063023,28477513313932414715351006578980483,28382569432401035280886846384645546050064533976638872477102836783993075416,3763488851832612072969928619740,20040872869175686029030269373396841,1556478519692055786822165619414494404638734298360441445201884270410831882454179509696850048880,769331182076780480407851769444388389376619493786400634,15254164774336532659592070390101884,769331182076780480407851769444387355494251441503352711,3060849012729531906716849300795221796690874363341951836192029078633473209709508492,769331182076813148180744951862834837075736599855380467,6302379002505328230541324471293284337477709490672572315636,769331182076780480407851769444389274820335031844878325,28383378337761056007197502360094907613145409797199049057331614982987462655]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26970489203829070967725706841374211651496535084034087858008764031382901839456061698461093171767709483622471287104912434882243384225593416966287176820895511851487597856294026135351521126241153297199054986547875645761503164752797650589533253175540162200825858498258579321264546568017531143473335645711841851979364832875245822781006992743444105510988496746547878004404100490470737701912078241831451119748634136198407181071466701957117691041689711894995471846324666119758745452077446579245945430174241529231931983277881915996015218555125897964232797390257510161938234416660890724942796046670149008794731950678769297484118310374981737887238725858157136699896442235487307690221008625384282360229579754336687035475733910316025677978250504918614252868131109669992206619026567862238730208851509150374067665344749826053041801111888033936569351324645049247626388885690646550712850989696078935631826477234513811090300669527931578395146309204446040022120852356416857451923187092223670494515630631397257953512155302265058485373425980668396805573794831501616961994511289402679320511262403557511861277744580448312127851851712660695984677666768125132719434421928574541907778666905894282494980173363068325764033685800292523017400421605693783434226502628976849024349692281355053690278494346427708465128139415767698405211955555275593097908980488833103737199709384240620810686775507753199993327583711434771033683008944411278552963970901907548209453622771918935650153218922693776213837074319870012847858229771520877157850721266135012368748144550307250307635029584177395360579973753721039142846714164994289745779122958049615526497958201676819030096128672468185566626457639666823025008972194928764243031381507913180685411155129200284021131761329053300914997665338591191080051190242845119982891363469116788033247831550889690080588883228739471903418220203652345063768650144140133056594693422866946482440592303238228012816638674992622184329870765908835513988182645120338460665230581730146375613161140529809851482866723688610370147236051846818686114580973652208798952747859209116164423593706043137637819660600209264727349554100414188168531501215164185771791744077503537392453099115533647431067604916405606089469515543078834639435150853757642558395918696746750497462765519644558767753238734666808687288391118277591423137209664093031481764646516179193852028988338967962222836484987461638263171097748261164002385402134900221580517206486539403525726179289531261440503957558209277278268169160275097544477164408649842757136207322958292427860590594648930647070824017468106916183378202668519964774088320519536798033199584459505184421000187263992614873943118479597795088369642012972544827925742368697770233579707898782944750970789619513826720592097798611044746887546162481808530100601572997174770903775015348648387916120007001107561944245717173502)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93912497812106992237286592949754315856227570300940,6302295194155214114339239110064645499467922988854393190415,423142632894703492829919522,111662453709572168402184039660689439100,14005782746766082317841933234121734636417857918,310731569737304955201272192,282920816586794547373422978,305893801954967172131600773,769331182076780480407851769444388536085867760868145587,1904721992009558270124237173413073194079878797699528841201174410525977631949109699,84415065212564653249325814590168938948,6302382015756552004982401951968506550973089144932769479128,6302382015756552004982401383971903534469218909929691953655,1904778085980747098566734432140071823467823066841976279721014209062839646671387135]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2579862473989382610074129085855835153643672785948225189470739195867972545117644123607930839665901713890658187267858982255490235156921211180270771670034144285485273757209781630411227611439585525734275499430831349296213135438975764904091329503969248045187247946804777518462259038999424923414859796921077254921536155411471832369143451406239323789887111634272791606311830600499472009848656816019003744039408106348926716601423018271355046196829027156441386526071087893978685486792741424757102826367168132879537195761480176376686314796775073900790980377958272334203285765422874465930673256440223681317927941451911090176424914803874764675193831986720503876990378510561084583395411080552550541709893404371953361389389506264264387859478068155512676646097671682702430628869918192560544588476843093590773659675443885287442230868053999341235053764244908668935026326757611667802574408440986974931994407022098518920292451350749382589436778893960065146547317558114444490093127048588404707412191292695354938521902458396567597220433385515367988640746181910105479204086417971100138393845559060835945412638951800415364105964809218317875609685009365827056617362973724796136199967003852010126574203100289919821735594122915058951870372772854098360570921583305252611921606686345255988197916465845517508064566354887995521277624234942582769599091171415736835300302803606413589117907098820372435484821498637136498169236135952926996309872862818672876753204431359769496732300814078254320786036949284055286784206729171939162368942624003492143756365122270689798820898990421229005994115044786151302015800868250933360611989586654532575106441426706646438024336183513648726018336964001574330398185058144885815881377610395652570248054889150942293774826357266505507215205116953026819098518428540125488973290013222536882095340880450733225756800832372222682823517265966705306914460917642604427160441380638534959293116432533082111201930505444546300146899634423883847062927999078889592791578514166986233058567687187110366322344239362581262802461973573411876772829341682262378458553656385578667316771211437078348659938573036745285573787772543115891801062173040854952128739166981557471160507455586204607772157886358107967925226479982068237220427103916858767634708189998584274202596636113644312857443786383826642567266069387248211251744076923990703084405688170853299073111475213894552349484337006796946692102284152546753636541293465172648408733264790436460260666660389329248115856281066959453054784581711791828661176748211829703397361470558437509529762772510203755136647107794011368862589331950489584242592281081917317365090167913454687415354817194368788580533516314033102365626475634621425442177691648353550682365023232297038127433361447418545409784763185382210763076991056725006600014295348702228239485752645529275793597686069971521618090816984653711512674587480167123830127957957360770230181404)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1663987281954069637048529337083,3464669120166142002061382615313177008632505003551010043465891803577087,2387028900330870629520073472820,11463927955579466825840648553436700576308280140,301056327482821820817914701,1399405268015071634013751044120685619460942,111664239264854283577591484758472506191,23192937139232302581421870421962357704540623332989717110401342224424345596280659819352,8564477174141454544058284523454543496356477787,34536232493505190312796,2476164203885642158507863915357,2416730997464690779610332052318,127823729119578532649842695574523432756407593345220334792989625504472392947750188744457056,2505865092831530471319061576547,3464669120166142002061382615313177007658711620611043922195563341429604,2080055731869835063316160683557780145879911,3169280050826692269940902640491,85080896392756504340593674185050209140,3464769505385169381745070750569729928059324933047960865944078136916943,3464771155711448183838678430533953946416653303697649884835877903154160,1377615233317959748882482592650450575834104,232516745811405615340469974741355533028122793018731042431712658133842092375039]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 20982835122785866776620918063711893286208639495812478397212435477925470297100386500129500863189764492545517360828698253451479677060565583390354337955392579392166337528049414201510756375194442629128099485267584186432251840613780660333120040692726716558522274841180433136183653914463068111746254495643357092684822580250118436869189479492158416320703404386979062530971714853037882032714789947737600751758114947472752489921014645761044878545768697218930010986617978056912229414847905848180663597818406593026579315520480982191243880311409234634939095882327956811872995333802154624623614774259487041218337176857628527965619035346902227323588099084269963958597637623703439400211539118191930138459433602603252722360086184365369480674903531249973590592400225062122553016299910244239056728464430989120027461135579946724068505151720061707824345774815938555973938713460611931093309933666779338716654220772890694300009874367222831753263403806644849442743225818245543101197549944808313889489145398736778537013941110853826410490187314296273403870516942255101293335791267185684999698133355870555603283284205220269627709639888444523195881935722382217348421882970852856921497588903825783233510973584230103593584821278717131546198582294331410092662185518150065095549506865302309868950353046097842443883316434744609382908486806049189781108898999906746479394603459840718449067448777702681437571536731495131672591821755542143817169643349683283683717319633888118916292977359840834332509556478658695584193451976485826169903694084098254091939495499210619275549206637588155803641186454246701976035862061948683857845439090492999802064390655002126537753314035561931279840902401484737067234420128745365988487229158455081924697443737082656118383883715141066544080062123543261337304328280685406953554249509570675403042603826828237436801380679115279712005682032429275537050641905243326347632816982119589585269182829471789809473030573651035628924853996349323955933713889348573814460344474103935834163465159298448931140888586120602882029066420009032623497119895019592203321508614309625729910288038390432149451899630848258172624252391040503209440866073822542881882247521510056519573577465357357457950608754079805638884969503066796585938733412413279800578056352538582952826892346006426570694852409826613278475914745996220575885226402464710381950315046318006055086576619173407181797023473899634898128325088535553313165581637434389499607001932254057841892162566250573980164705062288095573287128537486025845708309370464464020274627959353525851337210195319551447000854889117305752420767288478689986942327572158895976701481448267519116048757551464420684332901570991728620883537053836306847629931112428507317552659815094723096756100265860483443497645598433585906242675778761324119089175936077776390285234294986104901286003882028648211657124806929144590459979955803069661225614316884814253893430627083198510594068408364740828844681928358662127737681756)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6302379002505328230541324471273441021252595039394717776946,29856974723799011426673701659524148,305892768648958714129431606,305893211515041625350093879,2317690958323325808568800918584,84416120086082913803342902408424963130,422933242207781006111008620033346802811585078866402774836164443195,13630888574881092229810505693510716,2317700629729882789376825769021,3109815400085126236027799714880,162184396035040969574486173396979956803,3644650234838872595242509941829,3853654164139115989289470387999907671275585574222716356579472348993626391693462266818188655239474850481752519829904505968,301056475002731203686317170,31436620992189586914419,7871399994760269260824600548079128756849839707895677041793,1125487801601826444264051550917427077841342075304688772,1197918892624690990879270869101635458841733,914759429583667341326782718153022086855814,165507466272091265195126142193055841422,162184964378319172772299240752247225487,2505862675569754654075947465876,295013469470373315278421142,10750244246118282175332814375716670334011980959,162185370066125327062785783724791577763,295005499576070600296905893,769333376827235728346538344631862304995970692205165734,2466271571725911845522662112432,13630957900730742111050651386789042,2525689059306906763283541834931,769311085983246823363531111740816461743631574049766593,310731571484855542249897298,25476509113261584855068110914600292,769333739704645809487958625892846380741653645910883685,232516966653784052517456362278942290841114495378668076193484713880858727300556,31288704642870307732941,168167139366693642988383472170231414222,2416681425749963730719318261199,6302367029883692202883463071755456747535076751454831394275,6302367029883692202879474657581544386220562721746254577128,3464669120166142002061382615307723181297436837627327081941888569982444,422945496753236632006761607198601804496013475765865433186503507455]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 8073589774698643405171419446177015169864783835248340711432550065188087996210465599248691098098359765479709017544326603214304821184334459757946174440510481310422112444527410076005018618587354127921456348142769289300978803350116278732589118058713011487260984649520322449024912993089572688343296176615208523722976703737828312494583949348139766664682900997985130774093642999870563107079268751011584848540715893710705565999181994274226290400875647857016892887661821081536801406194159177894767556119761210425529932029416027136601259905422534816404297251740686374835305213836079543543843489966468445673747450887462886413415375944265240908673063835637107166448228352675602765663558927212319261224386498860457661395468636938958045836673630713951711092173080006397051480022807646756450613639207007104094411562794781372408652817063415248573487530620439619178750246611006139998562596646946732875444097641113562343190618848372032967384783852546002099310279216231306159482546815694973213074486984952023553168199778502370115649701114839538406798403762879757103316490451262181542264220384007678776414670775361874797843173051689562804318762228877592537539700208724151316331129707572212815100892466185921963034612586003631824176038172923042567425461162541452589561197972566408747567157376958038690297507556626117288791492890966971323117385036851809523211566802166971188793827066554541947479957794865018970249712818777821623743960048253255342336319320500989698002348135683358320365619303910048356810271410287436278580587729437119677395838016762057662167053555660889025338912359300008855205008153850770904498475775522417441344943382821002982001618140022801782279573698172661882758975721636194394228019292479173313458856468064616874216135481305548246259140572409188375038117261169201590284024032802522933748538039217511905650996221370616324866921899437921263194047301551848398734882517237613367870807849039822325065675897683003908773628803643144347956340918584332094812423042952289509876802917299090525840820655613469168860247745953960528482772628512486683997568518576531381879612822508874922054143886970067460586557523680441460917633429009576973748497418209454588992964431854892944781290352179442258543872309526777048034951485562073970581687585677591919769031894297432732565244619874912367255476141043754182804112794879851284601315450957370541877957080381669062005363096636735064599043102075479611711884219349277874455257591777441215415149291119551519106530492831376786303771394432096957261314054070952838363596945768808173988029082482217008356441534111542449767073334152379046549973519044978808389234008042905306983015192459454385536662898868266294128915597635399508502611696331931061365809786988770664480160038273043442802494245456251143852824777795381723133412180793863378973838659581965507971864883804367984387399385748518162680112222550033933782809784381057176004006971995348185311635285643776514526014215220076691212073039724062541869779818375206247752587933805491871851020465096475619236660072127542448335015320)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [769331912827599145859310871286809617458564781074300495,769331912827599145859310871286805485387892270134738602,270832296386511996796026547,37488252021240913510069,302259497341767511475601081,282921849910707452722298555,156197920393309750008492733044645707455,1137460423014841192329994164469921397760090499156557504,166168915966501173424446394785768685249,1361286996617747753074191723257927493238466,83564898032651635172882451695413113120103023319786072705351369,17039479116329450884118891165019729992589754058,203123447504174285474512587,165507466272091267113641595444267335372,20203548128916948229182234786283235,1383056427794137215023029089073080501583597,11329998273769535584764367175291858516746714864,89162127092199144363103207160990610260553106734837,310731275904574016638435062,93912587015087786359848494615160484956024989826808,257532193476997654453534457,2268133457181772466007695441661,26861594224124881780479,25475914766627096899858909533486848,8386098439798918176591977126402300734373904129,124962604638914387201404862883817602819,84416120086082913803378940003683942150,7601680777009263527600502527661880221238337168785766792968,3763492480381408793662777605899,282921259470781905940791052,2416744297419774144188091252493,257527913490109977001737998,35450833906236501754266967491269810966585587384495409990180044957891215123,307095495659912849838292756,3070196483124643542324197965589,310731571484824760218828566,302259497323739918826585879,61388733837823509267543718968511137413016910249752,19797483950303169991664352072318745,19148862829530012900231966776114972,252695751986476219209367325,310731423892980938812473118,310731423965038532850401055,299847992139132936864186144,281713662087026933195390753,310729210085410543282437922,19311191453972049745193017638403875,301056917940662783750455076,308311357329288577345142565,308311358338094893876133670,310731571556882354256756520,310731571052479195991260969,305893211082586094927363882,305893211514931659154931499,310731276336919580866002732,288967953919644151844192045,310730685608763657932783407,19960248367123704854113895973142320,203116214722944002122071857,37487819605291029806898,210377887072750523273985843,20203696699860567391509100359106356,19148862845247819802941181348036405,232138551825778662972866358,20528215261982212797415192014372663,37488324008449295302456,20852822895331982613361793806122809,305893211316773275550629690,154209028436700308670416664186380894011,70159572339251419735461977052923917855158019473212,769333376826974388830205893164863664949809897276882749,310731571556882354256756542,310731275904574016638435135,19797919763229569929757807894347585,3464762922564206750476715781346966362762273475592205258906329366675266,10527215014066758554404194714911441975413849925,286549217611318491344027462,165507709819502735237403749352752824135,18580796889792676051060726282075976,18824344281917985924757045023883081,281713514260802380607274827,162184396351992309980552005928030060369,379621155274132930663104339,18824344281913263558234592960069466,93912854798261386812014670453179674688487341440881,422945898463323551264032845005393111346876909335815049427123191732,100625282315879437966322364607564516780966698231838906139059179006664693606936422360950905210512654305,1904778984532772678542363093171837309556665313360777330771818697316531063269146623]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 31976218399398525557147399741861876031521091766908965841843693598079615480043421754988971508424079438698399191466317595744209681568209965730159540262870280041183939701198261016329405942389158694280937764970403427180723098288077979812400102338598072451635424833826582809003560906795562725015963089915908906879711938538964451027756203040340314218548583683509706632961749364463166142246789074038751603294579686274167610809836613261680282161655062770401261429139652591827948436990367718422122029018978021300317754109355598411942808329519525252045423803622865630707719895477376137247506074635894995241572813089572454158155917748521100639804190086021722450974623768784028070608477697858172123673873902924303331841554991931952668138760986482640873769147517640326075605496096986905631173922469631910802870633805301030265627958967030555004480481931677581678342880201283121259289507600457929977368231355790546325268063270659477061974249758889955893110482477296465521119965950824980874493660169273746840263893723350932703401861536124419346791919019476107394859232469114855724966948352019839590763424347938798129416910523052644612038830028575541239780051711372781737768001682059072218799689171029126604191603176138684777849380311726883213489125511897062910720881032412315995655520117298132447311141116587220999083138397862335898485638044700183337763624948547806530884644915957996433411361883768736827819301499114796799577646242320761056643613523572958367216819825099140285312950230605417203064197767717331831549962930784069229183060027800462839962000312512665833116821582439247914441396733238614256259346607130083130732885102890875217956751066668434808399331573606595955308262251602119310801777377295249534702583213964019838094139855686312843334621825271986422403568705417716222460472208729403545468301819139629755159735817427474385298453903279082147013502221985484044768588571017870269784817313074103979493272849566881957843486452577227690070087163152503634434661350412239484202921306766082303182247518766239059663177682020950634325485093823896652933666971883958438680895016170352749144595291806156566710679095477135824424732826010771029468010979171855031889548084470894420113262974714535324891794070773047249692208006108171190438515655859415582950704576251622180400083716049734380289354575294889314901335095022203355444683286082094929879920658367083291409544946954677681271476520685329878969666508687265789781323942597143409111664265456155789356307826363048359693472124466315918869836037925211418853733570162244467612129964072804926625905134361321572489786195596012785320650259459574055343467685788172369152790986528578025171528483761317490775696593188150357018691855166976291650207878447309063928313428470106603182509809607912188414507404717383201420952104176508315814299403247801022604093176475861271494776778206895266868867158708897701060933389836751959037674853466375757664174348242562381509391791085071646878095340436616120878251847947939040325778103529638702375631111309950615150845388249129108311446540411640766756402916425767844129944769915026431309020153687591147746210502774719261570546125200225733202124997274386968960122498637164415800091398261370602843722173932122243375993087296599968)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [11151712112845908795969853706026918036743929953,1399410584927054773677242659348926740840560,305893210415930201552994417,162183097921208625914274398856499445879,1328619228187190665770298213176139935137915,7493741923562440254592032615207009428498333822,137388647656472954622076605336599894987470307344514,6302196416374757976992715043177118635238028453447992623242,6302196416374757976992715043097832443398924830729877373089,679645009766701037427349807628123341694187232456203489263087796403,34388838709089866924213,1328614574590972735514535232119139674112183,284125314881608709615468764,1399406599920444523025631717438656552911160,11240795279683133154227440203766132879909503312,11463938869206737524195806775065088601873138126,11463938844615208295871479085483555697313399288,11463938844615208295871479085681714080917701115,422944691886548635860899062295390124411543681865223474265315361279]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1499154711474757719543469092660884072747509899102970358532942088573567048068524306687574645880953753926386639625512671215394532182564604364025630406842991774858800117138072098435380782370610508078843695654656176973130858769972944880991698955166235944894781109564954058692244211717439101158837579546886239154006061644045088813186816535098831540293027140654812192526325421581059848810675909590727668535999924415015627761892253558925318863256464696699436967814922276818287154824563588234530555432574703381847486852336659366454925570357832315766294694285719848929093411905214747798783967736450729516439819382733581372478176483175981173101087109175590029917722981557792660446258902301256824152657556621564128972832997071227328437983803653757641886816480910516799449056893204606969639450062437340586702592867166780135502555934013726790634516781495526177029114312717219657905319834708456309200232154707046614141015088021281852889545324040213310095794279807001882969561843023339489340122495724091985682201844923377133928275673343360844194503661239754239414199035007535763041579055348522206170993329052295173152919470899224177771001697085884366602794385879739315325296652793470113155388123074813343049392237507350589676766933721436277451894284714356749134687124455345425045872724691763341542860203582619210509683423579963866893400321563034098277380523947999128465502132615090456207154985728649702941048302324175381350230903592533255178838888324641202261136086876535730634003372501940269038175567326092274444134432663144816562817710404085939137784555853717552374993612155753533737469580159429444163468580640200513207414212310619240583371842482215077803375375334332675429872052517544481616615671485697010091420946550882562232488537860603708831966504517858854444275688812604147866992423486064570236374979633258177670570754083842808020503806217278906529863011564980865430918239448178292677079518040003229179456546319418143782660159640396837909493390800713134111945269637156770130423261897726270605697321107204746288027062008203003450176401942337609627361006641604593637711931034171089323042935316167182449475625687310112600851574909220733475775918763841176136105029257331291899981909112535070502484379915278726171304344977916880277903842105624180752022669820968602334830262236593174058544762973926371599697060753864713812652020571062478342665297946041206699382995399182860386455463489979651017786071699494999505497108108096668858879989030023852427671266237584624952966749148515601325878061211813927180164911226686359055762593299541022166728836527184096619660933176923614311694034858568236637519578011018359269890065048422220855184078391068685422165563361599927669932346360193806787784949404111291116176386982159406887997315652901941589684262527581029570302767381657190199491568567271799169148757524837127132211450219443940320465298755257286128983906217708100203517594351452)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [170826000640022878287307606402912240346,5709671412661667801437751461716731398862979806,3723869935610359491758892270303,9220421113397474433061034699482293285227196666919255196387,166172080042206384599042372281566511844,14006555826428095419675884380261888324557980389,51627593042942017347524322963259549426606890559530754345550569,203121970683590934835282675,7493747369409538985392363754530598204315288337,20527828966655760672804066276164428,9367738285459006729930959640316533241213913536505173558106,93910044675689309492598696969342478957026930344795,15603934648854178008391926288951297912808761929094539346884947669629610858000973841274,170821376151596831719141286395256259454,11463628500450355162670739376140419533525762981,33507808469375222360948313726895016,168167139396458611053819938835549930409,310731275904574020396532650,18580846423115005487746970186695595,33649887875509037319084,93912765600725110965915231036432126026333251978205,93912765421052697756012148727376525574524315648992,316485544815619935368934683196500234853575251936970548124108629762516320044118925487260904228009933748563833995412479]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 33897170026854525166366954009771152221925655905669491329905729792616330329817471824850162923405655693462649127188619859535640348035411323632275512482341515851044418168032544447778729789741976588052667414509280749844077302828619918453354488665834168549196193167994761301677694946487216226493727043889175489905225297486048347081740465491990126165340306128996070516021305937104168624439308861163648261148917304948160005797594633696067479788113661593265992583444414276415010966924232114938512712774694405977810617395121377598728835281823356244631633860529046334207707809068198012491380974129701243004474945655490705183776183514465550828569281094227373588799626306412582849313626075624266217059512483643804959549815169567105483329642211645448375322489947028754186335362372620799844927566485550898854385050741626471380129390823243273623071852246564145795017869910384140501216676130348629054683215165399851178109379338842237582586857714328508359855512407128155605272696209791959817763206474617595098202216850372913188849043955107399711611040930072295806447334679917272551458561164460297326569729406452767473023423676427354211987059983133232076476129665734575083274853929795062491978777518191924293868227867979843695595292394691719110359134617930942111875412191390590214617794662033606535600793696014601678647274886087337423815571494366493906422166384817878288176375270331100636468212242495330990327348853649684712279832953235446748047106583330052063887722034010827998187023209247326990270846301356147784920619144895282799644821964278202309992803920065406884844729080003727939832212389291659344331366775733532595706691547713005848075979406152503907801234977907473662598259636485961824112565156570180884080253526412572062416231036562831810086745317243780951942615132776156611699612529601573650501158875871467495124962901011038267724333228672094167515366845092058189807754453206091025839674360915633095545603350759570939870026924306481971317730571510620444763353356134715025797399780370683482665175094243025965906564705963466859861258501701291806887768826624761306167562530897773142298134846802910865106347442615348152664009963022004298080951986076820279281538950016748522522373076120801515893025306515790343644885295604793034037555378930455356542057777054685365031013814576002466169997968210492412564687963861597434229477787508991739443841939624690694516114247482436918889869286518827570173708636711908273112464821438941717696692286374401529630473733668371161557358971082367063729352119117089450084715981452722482922558077898416602943720344400481586247751734095923132120693489620845852073852462140263827880722043615205540592420736976103348960300176511573785986993072679937129966111573429631159229003299580068638676126653350969409028450575556323157917232625276280261538883166526601432716369247407438741668326192893373621320357174914302576336557188202750144112328820273158425407584200589857046692365021)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [502905642118487990549016793660866961559007638581986339,7356541377695819738980985775755103691623070767422282810408,1399368713839539356754212780947582884267296,156867727846904409283745762516837614920,51628377710590860170445313056096864295834630717441001131361650,11463955178168820500917725327663035733878523264,769311085983246823363531111723882644859085069414057354,6302196416374757976994046867360957788378396569038637778391,769311085983246823363531111742024796222569943300589029,3464771150086257665855475046221775676890333466361980833299776934823423]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1939570944076341509057097032543155807731645662204570133366662281460872959240674683013415337385095237496332659591453672399897436243845593381256994416624495097501599141031744181284899384229444873722602560006687730893553993034260195612757234646878983555679622876147179229683909907126882921748437051100846766524270013782205794597534874437866913093574196676853312300713435970264970368417912792010283977027206623082781585193409694025507271712802020866956121271860709486228645078396940324304437903348580233730081804323682034299262479867136236905258570693139376531537929866467805807467361057362479575280495734299105452584342549394192633078429473862475965537674284406250497528171873161782724718477940290256897956775372035889425748725198507295703157626733639291181726167665989630645385830618608779121668251062780737521207857642921151694868655600113074649521697189712999391890940520853926295622560187145622962918670924258417599679088458981649243294084162980932933710417794107302200510507558720537930885902153000259291105658104902538360202122746371580120720279574676500922575331627127481331701731658634222263500670524676106133107974039792767342509530900352089727821305032867760715067692024755909737547574508927972188638772579894724720367302258151136190804895318286067615608770105518460440407520160378682608308165217658730150303108486881174243877750781076208102592725819619249784172402212497998282305233859680191335500928823098615036574516775754324627239602367979630000420533561639657643973167639586911302785804904852658811244843019199052140786025957962689197164319987260587978278583103452261745426840943279772305317136372734309802996266343549028037029448008391166013711031700046672274126025139182145039391160441288207626693175672449750850273129748444072495633295253794303101227710489962148161440542979018321039659669359904601935132892861512198123909233380002235719832131369289108499711075990401310372270996541437023055667125264437404299193070395488109736301266655408493071162329465739800291738222131497355004572996157080233240723882950137222094421628413132212224668603958870563573252353071513403464973309328069491751277733932382876229658062876363773473742040620536331610066039571470279048485152113011503490114713833470975259191075092748820967766090389321354825809882739209885700957978391594905100973452635369416082605153609901990624555608602991383980423058882124764601570716685875820456461093921161828870279619338907101379950887386850039861577317532192746949628584800261962191339599318023710285449902505333051400068290286213997864376270268558013152549397390413106586940677433681085242390460199770394993842858679045816548197675740992987169382367919209015521295576284797925529940106277931476810288099747989497628008718581442333893150886522548771119585209707296181111627630223543486256592780979008946510353560093120630799312)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3723874771756359779454902060567,10142403264407829938674408676050465,109622837559363796483105610109008236492522586916392,152213887982532317810290949103293842991,170821376151596831719141121467169588785,11463802752273826723621965320772739667294701106,3070218249840036750417498556062,1399368713433881245443204427384410736969425,1399368713433881245443204427388808783480531,31879811277094540986068,251482546324095706861848278,18580866232573486287544573828024023,20528096412484591623607811132638936,3169277632975053047279622997721,1361292981308161048572098581419977199601371,37044431161999783904988,36454927985175495460573,36454639754799343748830,230932431028417650748573407,269622780343144594363664096,288967363497640644595435233,310727142806988431681668834,288959099356295622716311267,310731274877660942621230820,20284846157406093961190091038934757,310730538016849450333947623,93911694985283832900099259561422252120281468651241,154209028357474560465782458139817559787,93912364007639788818793505632970557724692772570860,1747801901962248422517078433830919618741998,85080734143388031144791785526519056112,64283823966775985779655476408932832392249867452689054090675953,11463628500450355162670730669241201139737970418,11463628500450355162670733915724020932967909107,11463628500450355162670739818862308088880580340,11463628500450355162670730668916908977996744440,11463628500450355162670735096135486668289066745,76737593809783160415105682624495960579098449365158669755631354,64283823966775985779655476408932515475973032810387404411946747,64283823966775985779655476408932832392250457766529204468598524,7847146480319334201618100147574808641632063880440340301565,5149968574766918017195267497557714650490374727970689320314184684848894,422933242207781006110919259159539044952474837139973216541969532671,64283823966775985779655476408932515473555181297258935628908289,7601947193780791984280764622824672525635590797594409060099,28382569432401035280880849477918303655127618334632508525474857003596433156,11463628500450355222105164315794899895252698886,345608541402852479399521815056068691331928180099458869426517673503870430267143,3464669120166142002060650571029507982256579766794122897157627122075400,28382569432401035280880849478007555645226372537657809197225549212450572049,75530207811355952999719815619750107627414571405373385736996630,35049241881443712250993904023488279,232510008790229281020975918923106966512145809608395817289974835064515014182700,769323143817775160441801629367145913987720138701686587,422945295861568938456551650530666948963798012666326016095316887422,769324239944003158618990282098125320882787291011237838,769311085983246823364017889602736468273690641605871591,769311085983246823363368812849905843656117405221144566,111910964017392694423951183325314768856570661862134494090491474920105069410829227533813759]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 9301372993439429544880682335837126568962266843268989514664873007852222847283435423517055456399066359085705129622247381885632344449425231882536314943600936617181599987158337578595189545269877305761003798546523645505900434424481352127323935921185450494886763226537964290926146394264249788985528848097934137896064211666344333304029465298896488652352197219023678629027378538778640127063308159791353885818493119694596325016274007412655072820984439329056138703306081127073398061305887601126659240104289268398179593724958380452947790467151691311861506988464648592483877667879440775384068108101140005581746229509610204017768032106930613320493701192598177221541016384319140241482254481926509424342263431949337257500239713253510853436806532979776674639636019597016156823128749757374965497481221918362852070673296461293492022263403911404655187532414580972868313039555868593107594345209211272810964327214152121138595744606655576121539019955891221326417525508128761315841874263989500164014752088793756545873949315115790129562373572873500801997272707251112296993397992984593140992130036548156251138929615793296907881198118244225808901374548772588112544327753444463013479280267163745199666498130125283541299517250310203399623432036937252371648599660284279419761514833827707581618580490959692523060995088600063820568792842846099918143160232832586305663731942804202638586088785789444250941986688642342477458224457030299194935872892287042078903858321213225000516973683678712436626846392366804980585799019098353543578106405886450036995225230164546330165951399653312886592534617376244004816033335018214796639564134925140532588578617793502339390441191052786199269799230364724865427745532216467873375909944992954526787127231879691601853246750221496704753698464696773599526014971209013357516075908171411335658645901061876275168936792585321687167776290578832185382618290633939389587068933685101530218419020148350921556246695310243071613762969410539692429101173237022128449094555091802947580387119193879353202132422772704295464628110558012989372913874382867781819734770739297334110993039649581332489374473720622089821612195944334617654018378980238295614266768718420227841174236940381602448972946424311945071296979595153503764910416768278363219154255677204918294038173458114104624037149998755820837988456190527508436308331938539515508397503224861867148916084573934588003080908155067297353643529564868508332846079100565806611863858184656884048985616015187991219301664596785657097763070445987631149785181367324707315701007181038712564887636407137227320702188107279352571408533839366694895301414980718304009782635971286165663130697938543841349999127189518018489464657475789993541376517376246543815663037804333303509670208488122548415621937173219796952220704832556278369994698157076712568704984248638455181565490026516485644448619988020885398020344377676983579941364520096199635525359395229504241471465704794560164800644099187928952860707931764269989940374303329157912413587313014728681682403543394718722259344249418912168449966143326281464614268186583903371006734451786684925562700254195562238208608240064)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93910044675689309492598699392359332627713520584773,11463628500450355162670743656631756548459481252,2268163684311525355670604105964,166173297392877715749121129383353141579,11463628500450355162670739377149261034428844364,3464669120166142002060650258731946298219476521842066285105970601544071,3464669120166142002060650258737388157634219967425734471210758332238234,769311085983246823363368495920323150431931038271031729,769311085983246823363368802939129612425458271095376320,769317663588103028973785724385014370052706572510185957,11463628500450355162670738933418588152775592422,769318028562071725536610453019447509126958379810703852,93911650432796755131459672969575299615195529497072,8578256011031088620756081967999710200865893035603236013525821105849476127124155737893773073730036,618761341979550862070125350227043524236985755736570092529764289023]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1268401346592492162084490146259286574330198811320152069462300078492897596331765373083250157873639548146129423557761660789608070780145564881873591289071588934757933673052813883311606865758826254023902927755279981203746465970631382887460614057247364610517356188534578177371018055756218665417697506913499535508553341249725933168154903930481788789853737994893310715677180374460040677056482991877744748148944144919625051482340544426458580539799661303822293771322870300934704961627064254363970329972244582726220168795679486297015061094249222141009760727109610725853215380044998029610791984783514036783260288061300657729365706627968457942949775321995732084098661613181951384992173190539786451397062191774586830330692916845429853390865102274329321699389687126552395264811422883864379567121551304899386780451368973560170711892574143664450969900297654772242898263133843372584962791627067885696484357153263359275764724600707632610010992876098581744808229368995248950985481364232284372740071841059765359342510409282583216769403235108987372487173946610905600334456938934606146939059872669510928719262159897944641100941969310347901973457321253681716141684971371140062735598973008535796367408809896116338081241464157881361700944269782632358389887351381886528907099235413610226981957564563085588946563033864067705402793979830197049314442242632641805972156026818624466269371983658012635724234529548446730661352909553563735433377317454172031063668788488937637864667773314649088303830777166012770347537219681509104484436307181125840043360916160503670584098516301180063536039283785939246605920486347125677668063003846467184855915174189531643942729151150628623203984817095609903715185102722221024215107398090603664712231569377274861814200999294409836033814775623307168606395966549642869612884142813390490107420926244899388228106675804888413394050417273037010215302515237422449141308396223892015891868812399948561393411861115673556752837672799788395653864685499691411021339461466490092493474539230916053974038940147959792121843617141638292180727902609681988338339771839759999366665584294609015102473141197632104030096356129142101973828586930313407967239142192998201071594656318678386971225090828409448493239277663229320728532427745865310974098979169574162397939451336301902242421236924211807939828117528859821981033056044664576190827292236666347599019106709292194296370167762712249412092423626850400146134099766981937515563004559833883916491179953207823934349858966054290598074340752906357734647285735360095239037626937266537598986399851003837283850441998579476057209445809720561162505529779184665197933186006338948556518057587736628042903242194362694952679622297759158423932975821428369739639270351231107451101523789829156048517380652740094310163703400310544532691695390590715281722859030345127205546287115070404837264977284284681995252521372477)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20852218768505472621965468929116861]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 190 s29 18944 (Replay.Compact.unpack 190 18944 6760074165767810194452373144151196803852284318587374574507370330383158577104354167599001131163647273023027734365109453023266607982784098226012365809537863055513514821065800023041696954734535443613999080099457226045575036362615403470154814427932413770024344297474491307965942166991891838449551341311608421958386304567587322396274285972325772524683765714093351537096396055352307691235554683939195120882293838509381332843146889803133683204386046049072036005565637731800253511039476550907319935017190706954345668420264702968938955647975574013296584671375317149764852036449465463411930322912979320752433693347610592966874792815595268265653035015936549149118871932924686803353944857295182667113855140689243505444294584917740696625497012093389011721857910149723679905244734107239186069466799587317841893521267937051978852934095165527729640381900163392426312645360215559306668301994170572587142887771823181570604133227384948308064594646272947635922958152385821357838938412248436818039312946399967985231178093899667724122797071044576291303976340504)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853428267100334798664903418761570474129577224340683001692160 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19133
  rw [show get s30 19133 = 231584178474632390853428267100334798664903418761570474129577224340683001692160 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have bit7 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853428267100334798664903418761570474129577224340683001692160 : Nat).testBit i → i=40 ∨ i=45 ∨ i=157 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853428267100334798664903418761570474129577224340683001692160 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853428267100334798664903418761570474129577224340683001692160 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853428267100334798664903418761570474129577224340683001692160 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=157 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
