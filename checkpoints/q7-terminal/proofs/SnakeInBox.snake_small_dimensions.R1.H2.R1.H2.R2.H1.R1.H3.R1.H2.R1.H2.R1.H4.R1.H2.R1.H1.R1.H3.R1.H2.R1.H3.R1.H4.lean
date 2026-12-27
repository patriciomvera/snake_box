import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348965891))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (.fork (leaf 7379454317793767399558) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112710479093893) (leaf 1171471))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857)))) (.fork (.fork (.fork (leaf 44531361882121) (leaf 44532435656717)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 114910844559497))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 98416425328771) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119307280507017) (leaf 119309428072601)))) (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407194820755)))) (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 103914654638229))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121508719730837) (leaf 121508719730829))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 1302559) (leaf 18144022454287))) (.fork (.fork (leaf 52229017165851) (leaf 52231030448159)) (.fork (leaf 17044242358287) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 52231030431767) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550765582) (leaf 88521357582479))) (.fork (.fork (leaf 122606352326807) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528744465)) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 88521223381137))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 1351717) (leaf 24741763391523))))) (.fork (.fork (.fork (leaf 55528357404707) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 125905424130211) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412526040113556504708))) (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 31338833174565) (leaf 31338833174537))) (.fork (.fork (leaf 57728185999399) (leaf 31338833158153)) (.fork (leaf 57728185999397) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (.fork (leaf 101716168335525) (leaf 97318121824393)) (.fork (leaf 128104984289447) (leaf 128105521160359))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58827831877675)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 129204361715875) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 131403519221931) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 7010555477762724118670))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 26941189333009)) (.fork (leaf 62125695688745) (leaf 62125695688721))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 62125695639569))))) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132503030800529) (leaf 132504104607889))) (.fork (.fork (leaf 8855234388183685070992) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225878437923))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1499191)) (.fork (leaf 100617327796375) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 66524279021593))))) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 106115288604825))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 1548349)) (.fork (leaf 33539064438813) (leaf 68723570860077))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 139101174472861) (leaf 1564735))))) (.fork (.fork (.fork (leaf 34638576148527) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9445602264933327044768))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 44535388921869) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))) (.fork (.fork (.fork (leaf 8855446076609906966672) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 51132995510293))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117112149942421) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)))) (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 122610245066955))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138003676356811) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 1826911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (leaf 140202699579551))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025179345) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 1859683) (.fork (leaf 63229100073059) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 8634112179769926238370)))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644005)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029808136231) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 138004750229707)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 131407411994799))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372022478413690945710) (leaf 1974385)))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107185) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (leaf 7718330419))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269)))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 2023543))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))) (.fork (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 66528440295481))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3326221))) (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3490065) (leaf 3326229)) (.fork (leaf 3326231) (leaf 3424537))) (.fork (.fork (leaf 3522841) (leaf 3326235)) (.fork (leaf 3408159) (leaf 3522847))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326245) (.fork (leaf 3211559) (leaf 3326247))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3375405)))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3506479))))) (.fork (.fork (.fork (leaf 3522863) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3178833))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244369) (.fork (leaf 3424599) (leaf 3178841))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3359083))))) (.fork (.fork (.fork (leaf 3391851) (.fork (leaf 3457387) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3473791) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 10201653272) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12483354682) (leaf 15301927012))) (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 17046757502) (leaf 10201686040))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12483387450) (leaf 15301959780)) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 17046790270) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 139647641436176) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 125354526933016) (.fork (leaf 136349643374616) (leaf 95668115193886))) (.fork (.fork (leaf 98966650126366) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496)))) (.fork (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 139649252048936))) (.fork (.fork (leaf 98967723868206) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 136351119769646))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 102266661453876) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 125356808634426) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 27, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.upC 19 0 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 9 5 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 17 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395867648,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,81367350284299,310099059052556,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,362878838411282,433247582588947,433251877556244,393665701318679,367281180872728,376077273894937,376077810765850,499223113076763,27651248156,57720213534,62015180831,53959954464,62015639585,57718050850,62013018147,195734815412261,178140479787046,230921334984743,459649822396456,477242008440873,442056560644139,477244156055596,512428528144429,459649820430382,512430675628079,477242006474800,512426378563633,28725579826,398961164933269543421546548,58794086453,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,204530908565564,239715280654397,178141553659966,239718501879871,204529832726592,459650896138305,486040249208898,521224621297731,521223547293764,521227842523205,521223545458758,21745864776,25503961162,29798928460,21206896718,208931102888015,477245766996048,490440443531345,543217001664594,477245765029971,490439906529364,472846644777045,490439904563286,543216462696535,208932176760920,204533591281753,208931637792858,490441517404251,490440980271196,552014705430621,490440978436190,34536448719079703908447,244119231500384,525629111111777,543221297156194,512434432610403,543222907768932,525628572143717,244120844341350,244120305373287,525630184984680,521231601340521,552018464051306,521231599505515,552019000922220,525629646016621,31947657326,33021399151,31410196592,31408623729,33021464690,31947067507,31945494644,33020809333,33019236470,26576785527,22281818232,66311590009,67385331834,65774129275,65773604988,65772556413,67385397374,66311000191,66310475904,66309427329,67384742018,67384217731,67383169156,60941766789,60940718214,56645750919,302267762492004626020765832,274910391472265,266113224183946,266113223659659,274909317206156,274909316681869,556419732115598,547622564827279,547622564302992,547622563254417,538822176313490,538822175264915,279308438048916,266113761120405,266113760596118,266113759547543,279307900653720,279307900129433,560817778692250,547623101763739,547623101239452,547623100190877,560817241297054,560817240772767,560817239724192,543220758712481,543216463745186,279309511921827,274910928015524,274910926442661,279308974526630,279308972953767,270508584964264,270504289996969,560818852565162,560818315169963,560818314645676,30507002302834934255472677865918639,379611858025047785011482801,3723878398533908715133967536307,35421856273850892062904,295012731564574974149791930,27451673835331179581629,311907879299243541086212287,23909610725211147210944,4026765506,6174249155,10469216452,36780085446,38390698184,40538181834,44833149132,3490025678,4026896592,7248122066,37853958356,38390829270,41612054744,45907022042,129757137703131,129756063437020,129756062912733,402469848453342,402469311058143,402469310533856,33650680691584670011617,31289353326164871090402,394124871286943072905269475,33945864629959086248164,472847183614181,481643276636390,468448598135015,481642737668328,235322603573481,508035851194602,516831944216811,503637265715436,516832481087725,110874169583,37635807919851809476849,379619974628471217820340467,379620269776376397173166325,302266581756288516033450230,2079954478262363281442927644919,111947911416,110876397818,114094936315,4209126706414113260082641113340,461828554846755158853521662,473913975381508598435877119,3644784427818549221701916823808,2535592586705838546643873730818,295012731600610359648588036,2060145022143449308805405741317,2139382855178826834701491671303,102822875400,301056917940763964056211725,2416744296976998214624686018831,291385511383846930658562322,36750364204313750999316,20771653705709708026163038458679573,278084965896596592349352215,3268312835528038054057002471705,2416750342639168027681126224158,102286266655,113023684896,102284235041,2436495720376259463441191375138,297423793991242605182685475,309521760167592166357209380,28042366043830084112678,2535609505025548435034754519339,478750269027835068952154412,2535534551181992440463342178606,102285480240,3819501137640591666,2535592580064181918814509732147,28485177916386449789237,2188911340034043460595983454520,304677791720802957804572985,2535609512110016986025940717884,2535602251470738818255721337149,233350578013686264546070846,308304126367774272855937343,2525627403204806843238224007488,2535609513438380717716632736065,37783417958417406103875,2535592580064073812629827588424,308303240906006947791933771,4119990186111273874514359095628,2535592580064073830226040197453,470287788290532664729211215,20771653705709708188292620749050195,67797605706495997883648211980384342360,309522645683378482124132698,309522645683378482929439067,3119739471842978618173023195486,309522645683343298557350240,2535602259293131225968621687137,2139382857244862184151906390370,102283776355,680645826161727554313344698854611398824293,1992894264339822927009259099388007521128809,2535602251470468586882500366699,28485214002356463538541,20771653687573164220604610439745903,1881890119114936044387171766640,309521760131563359674536305,24015571433298488652639064568369522,233350725533615477018628468,27009186215327559356789,3723877189608053071708579172727,309521760077484981921517945,309521760077451992008266106,170161387157184808187556202357419348351,309522645521242299274334593,461828407236833154376339844,3763492480381354750471275680135,10304702164991478401066422056653192,2060125676083438264403349377417,301056475002715806500065675,2535602251470738833650763174285,20771653687573016646671820025696659,10304702166201142054406405964435863,20771653702081897369456455469699487,37783526058004213338529,102286004643,3773395998924588214412358717860,111950074277,4129922732009881355041239863718,2535534550296548722723844034983,2535602259293131203978389131688,3525797111177821447951515521449,114095002026,102820712876,295012731672674566863458733,3723878399419406515654096589230,2357267556681259363553881133487,1881880445346907620353327534512,297430878405763610013012404,2357267557714277038278685790647,2535609513438380695726400180664,2535609513438380695724521132473,2436495720376259463441191571898,2466273982050450724810612576699,308303240906033336071000508,37634654943360616010174,1822452069906183584195434549695,114094805440,2535609513438380711117683921346,309522645683349892941976003,309522645611314291016176070,2535609513438380717717438042567,309522645593277903078920649,33650104160455031427531,2476152119350389026202514788812,101212262863,85080896432399607344424866670119424465,29856974740725743986936139547644370,30830530399284500837764638853992915,70456386216624323759461067773664432599,309521760131547963826409944,2535602259293131199580342620633,2198811232685478125122112393690,115170382299,2436495720376259463445487063516,30992789678531565930422283925426653,30992789678531565876414272769593822,116242420191,2436528362258832773967503987169,479948568225676996370371043,297423793991242607867564517,479958604479581744309408231,400169500385016218778800616,70457359891139638563532955323616924139,110873776620,696982703006230821012279327862065770959341,24339961175909507221069350174233070,25475914766627096899847914417197551,84567101937,308312981777792938081489394,461828407164757958756635127,301058836672297609680687608,24502240263406274219370601326875129,3733752895034952956850416652794,114097164795,29856974740725743986936139279012349,2047375332365407694500056957029573159162366,2276058375216236191106173731294324200706559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 46241999577713328035099731287769376517301210776803004990007267254947437642309024867547611310145880507302589351372505660787475322757333648026809709525757438785895650398370499885316248435048332647047374107668008537797961488688145188826159168969889282220242653559869272073870474231189153346749337856779203637031803946541576847096243893189671935377849790134496331159610014653676311908832757983895929254153892550019209975491347085919955093467190943843283188024065437014952745016973172553386439452464316607720752969128756038730712297468045343163517496334523475088234202757815180645369610962072499582259780777321593518503587471874933564990209802549253644731981691373504371333846652031501016247403795339286982724515843971003244554783420562800222042737341668888086691759054287576292246983469049601343907497255778253347424925819122103734954318544514701229541444441334667840952542055974878857914431453156928133074448204271050373795259574134366045614349957013773847943068418409614219943121067806850279923133912436491270725005202811864880235336948189466291967867804303014117714580874467091163027668833324275638715333087887449908310549117029112640901056928161357364091953789551951933466559468395652019397916118853085691702465169798612930565483372380328100977285819638403617220053031019197870579881277441270218605393337477397895890058612522431735531096214759474095492299599859595725807358018709801646920943243890912733619290047224052628368621788823364538710135297715682482327429524499151518397821491564289030440728875932547351950039033907670321209106812358477226187199666675994707151795769160621140954835837374965986203289053429593495899734553052836970146635155743573777928164198400670977016568879912308030906606834926789760655530814030772430091797036267515826547068680371230063185462263858757552828436306454521196870718149734504483872651797157638309767493533522802180128082224767124759397762807230688009866096052936959618560134203382754467171670236388714704224049131640951324255785672604118226280507495216532958842303510103560474086223689694255504019837864540527751813333969236488163658846872592628087694785312700110815075229153184929835743608387550930033516193326807976536660212156398722223671458223392196633338769352487467316663904114318489678731436389547222407348589255635823603278084759994915160791404107854951535843714767247981524176291629901255439500692046532000957903727862513510467260589868858686323127992757774190507197281651498998941099788959332717674982166139782833013928880153158777767339082842695584881248057381695637067467721299979784235500598070272351984252060112360226595498180537224106999628559239461684238659255659303183826238511511496047425889002867484035543069739283155992437224522540928994952377438531688085069923156177753551797142433605504606451374054750913511064365264353159739053542070682049766969721963164239801963626644491150975637339897520430492906537666814778133811219102073078276405004518117561279831712559512571413096020802466884562675562304630521266908980045371044422732552858887570570398419911198071099680308915790340973534125575084267620413673216008646263384079156836997938269731600545735562239740746722729293117776298833932418601971420885243042714842147645653133385462067661720547186374304814604691069971741910673592179459823770453799304616948689497779153126911761200581212385306449822915018368669019371673704632743508781827739320343925847288470397244993908035276539794674395648969694797047961725248446443529647579075756351963748169971425878735743878262530634939522499332268438567055984042387307326750577350302815022641119332045290849110849552623071945392297038681220429368319436120498649904999291241895148550265050380157078033925680514914053942455043838600965152424297463248112083907224862691622880630047203895519881474309924870674242809558482671928126244867977572735336495079168820195660832418089947840408340955583575575602408389667041403506100694201286783819384428892997963700864221332980296692860715940178259960402527125295218732544030763860809893833910356156381463968262964914480837439919881648246941824342163351687225531337384072326489209964342450662703436092435218047518040755729386680694792426310552002053004206585529879505034898527655315421345985747926293381060435112699913131321868882732443950903695113367484547978592275193213643567181942195565719515419377666)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1257898213499594034883698889223,3723877189608053071699988222472,3723878398533908688737902825994,116242878987,180783851349675411066701948989110227469,309522055369566930322854414,3763492480676610742045980365327,30551285380632888873488,2436495720376259463445486866961,696982703574088768684406086027454928884251,3783299521305122734857977958941,2292419178002394448254877134422637060821541,3109780340941191465814249509414,111947452967,309521760167611944681116201,113021063722,3763492480381408776077034000939,36749337333016075899438,114094019119,113020539440,28558900526089675536221329599468081,251480184924657298249781810,461828554846790343225610804,1822468994867658184605565194805,24583548243775866126092999677252156,24015403004543193405155310282773053,29856974723800044570495402229895742,2466199027616526871086307971649,116241764930,3644777174263631538332431290947,67797605706496000835523644320311874119,10973278924680788437394341763046148657144009290,34831632655246777520716,696981373615926283982748220930853237166671,111949288016,285340734711801393967174226,84416120145519756447639098199015985752,3723878399124258614864468775520,32470161148251430589026,2228553225847625515833628430948,454574999821002989960434279,37192743583977506771562,275668146031837441188991596,696981374102783361978372380764608531010158,116241961583,29938104371886057809117016161915510,84416120135592052156078966266611765886,2436495720376259463439580762751,29856974733472189105270564448539264,33649779844097590301314,85080409535713575534448343484636205699,35420667275173707649669,36601258895891119215239,23909718829193849737865,83086161844304760257265753474571833997,3773371812585659403318149386894,680641837828594145062787109152332346167951,16772098722737419833344466591986353492928369296,32321614270791040504466,3783299521305050712447506158227,3763492480381300700669818606228,102822351510,3773395996563116707419159270039,3763492480676610709047746138776,32026394321216353145498,37486702611429177889436,470287197922664710911759006,459410703171527897864082080,680637185043761743939122031412482794525345,30506011840789780536690616122512034,304684728561435151883965091,3773396000105323967916474634916,85080734133505069652937873131429991079,10385831803405642649062245852811949,304684728561435138729611950,165507547441354644490225427633044853423,168830049533276940273080306284870898353,168831428945128099163313685046291468978,159524317609178515307772718017175753395,168831428945128093703005348648877429428,168831347765967241821629983347208491701,159526751795472830711303333925246079670,20203726376568340754516906354545335,20690504207055980844691640385409720,18661936430520442461904341888012985,159525534603277172715781620458923365050,148891629596503202179523200380665729723,165507790949137520114751208510147138236,168830130712437795253580801733503357629,11419337388782131768578852618687810928102740670,148890493642899188324542261534932996799,159525534603277171682691824364916708032,152878826756484472553645046506542731969,11419337378811461238906253910370959416062776002,1393962082374436048494609271986727201411779,11419337388782131857702072376112005965363679940,11419337386787721639638309674150857227445605061,165507547441378823597490000123641074375,3763492480381408751883483222729,3644650234838908650420291539659,32174472690159508329164,34535655966782998516429,33945143970446965805774,27451890065298370400975,34535655962384952005328,29517817271173190390481,31583672463447323906770,29517817271175069602515,29517529023204852634324,29517817253581004346069,28485177916405778617046,36159672105764133966553,340930363327552033328272090,442485446296811935570006747,442483380261475680100225756,336094070185633119124132573,324003335781555780356018910,355439244482743809409618655,355439244482730615270085344,423142632912737698656752353,423138205676134613663027938,285340291935918021595534051,406215605402765844656952036,406213243949297436000260837,297422908529495076428681958,308303240906033340366492391,279289906697023172663087848,1257898213499540007081870234345,1257898213499503969488221246186,3723878398533908730530352501483,3109856503562975099229216084716,30911660032861337989466484223644397,35049271596843900279592537636475630,493256788495342665231176431,493257378863210619048628976,4090301394983969988251246465778,4209143638755366494641562391284,115167761141,4129915476241102157048018440951,113023030008,4169524719433412293938318611194,475112864947218479671546620,475123491568991181428036350,109799379711,109799248640,109798920961,109798986498,109799183107,109799707396,18986494603095829599314817016533765,18986494603095829599314814869050118,18986494603095829599314811110953735,18986494603095829599328011692937992,18986494603095829599314813258437385,18986494603095829599314813795308298,18986494603095829599314811647824651,18986494603095829599365395088282381,155537363788561036077586974402335740686,30255578934535570723599,34682797512225863111440,4863988760683451155,1911607933317248680211500372758,1911607930956047395790865961753,1911607933317230637225688568604,37783417951811477476126,36602663928806581244704,1257898213499720155471990952738,19797969280834683930489893802906405,276876482852898319552910118,1252372048728524237747890074849412514452263,128285836818313146237825747071519888171,18661936430520442461926338294584109,35569448322215824233263,2060145022143449308805405610801,3819512132756706099,2416735833167861145145346495284,419653483228870525880994187362463234820757660461049793897819673403,2416739461273719756116578145084,4576066273292423998,34240472021809630516032,308312981777792936201655105,34240327906621554660163,2069045076716243007198417714402828033332038,3773396000105323926129932505927,37192960029468036305737,167502525477800362327216208234809529164,10437957580782038702062492424499558237737718606,460619628919076135833965391,302267467019820483630142289,302267467019816075650634579,2416739461273719753907621892952,27156778182317086839642,9902581786388643357450388686020540997807248219,229723062631075843718976348,2436525944407211570107343934301,2060145019929785945975989375838,2416739461273719729718365950815,91354468772952370909614732456954192955288095167328,2436488466673677744489534296931,165507547520611821815032796233883849573,85080896313483610685307660606423372646,160190797717480926928280161294508757866,2535573240645593299669373326188,217629080951294460194755437,2535592580064181918812093322100,28883389355890008650011861386040182,443691420259010822885675895,10170294133399294109311005329425288599973434233,24015403004543045831202720606360444,148891629596506828956982044268189848445,3723878398533656513547049145214,2387020430027524740010880537471,291384330143556117121471361,10304702164988674459872449950356354,71783180135054858235495241966531974022,304682365432396758633714567,3842681951956134581177951196040,309518217960342649125507977,3763492480381300674281539539852,29856974723800044570495395517993869,244588337076039802588686110220977738638,2535534550296548722721964987279,2387020430027524740010880668561,279289906678997778231399315,680636517184281176642360187802761217315733,299846662153940440689709974,299849025048558531348534167,128285836877734268123524004686199395226,15659892200618480588128821477774237,2535573237251068082550569997216,2535534551181992440460926030753,309522645737421678457885602,3109858921414632362678089487267,154873642315726341957680330342424777639,2436553755900015493231129433000,1252388666025691821964004261329173351109545,1252388666025820576191161550460074185069482,148891629596477814146457034254863438763,2228535091960079097015898346413,37045314008291889779631,29856974723800044570495395249558448,2535592584787124932802786137009,295010370201160965587342258,309522645467177112707240883,309522645467177110828192692,299849025210844260129280949,11017853186503886705130168161861869007839826871,20122596786517113258000764537803708,9724235716490818332319175163776609683548804029,20041001625821284946942812288062401,34831632655242214118339,19311062657428357257328349210710983,90258253303839839888426337582710426826555411534797,89892744090035923056325632742671453853312190387150,35126023839124121129937,1252381353324494715233743418663492824732628,297428959638095568348845013,2357267556533577324573147829206,29518339723916216669143,276876482834883922386097114,696981374102832883206426034821534257517531,2535609511666376301565629469663,3109856503562993133419739550688,4209092854719988327434923807713,86238945400686714621578300019555036513540859630562,37192905966481298559972,259947093583189105867264998,276876482852898333780480999,309518217906306064357266409,30992789678531565876414268742538218,29856974740725743986936139279143915,2357324384901914691888170341356,93547479465173179813201703349397052142226677306354,304684728399065841694839799,3109856503120091105275994412024,85507882306230341152499767319681234304940149183482,9367738265731277411833979673708073549715410738048250156028,2991065034675804242282220557309,2129514395926921905593511449598,2297896001934774965064701187071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 18977465855314730916624329888219131715218481280479690791745801749014260478102972136620064093149769862006182458286825893686402135190896987779830572779577077889451156661259938142946820601920097723365802469280825160020590112525263968356978140628550058790071478716577375459009753733199192364807053855074202923775476816401703620845171119485950669729888627957381861430006474708411287628683407843215233623128378877027609196390698000704857602032953758658720586137291559399811556771872842968876778229720467632578004847673577832648704638518610630956228083358524847511101426152696443672475842185541165480953508128210285463661361391512350675500671342173638314570964073479748669067559898686698494779240125829024114190959823963340184567528073724682590924008743011254888504008656278640728060942589798251829387347772635138661030553273888904990932652769374051167907582085852320176593462359129590729791543636582351443988990348063861669497397243590794198685731256974181515014648486328067686052466703444965457097778148577602100432676916513734601622216072722058331194839899911014610405820377738537576099482605535342796825661759095176047358052006232726849142647990218218381806102741407019598204491335597133490055915767595998150480798217573116099522308544658875835347226853653537638355183047524094984157680824303054423541660667361588993970055631496132189144390046058051498102385117598286358338266782161260359723087465157301578070618029068308256350028667572444399620841962831462739550629260163000991082872807239868719628097664154362989766207623480471218900426645631031294001325401154264227078379292773913144279690420900729515504014251492337228546670066417272047994885629781657512967532326144483142007737686971582388911229048606276981212302597254811773524862666067003779760379376729215156094572356517332544374581804843815242623138138247923481729061757134718447263860337890864648204930208105740514068209263277532548129706148686920000144901723342565486584338161468210976484837590544767258619784696501053034835976356635164087081461151515608588102160641735056319644938827685078319261042565526863842465235717768554228413764081066764966675197112371299572268719952021186829205286229841662219378840544150490002761551623596548514608043279943467586955356673596243948433055063940334164680549794234967263156010866792448445980706745597532925302630981172156287034099641180862006198693855637097051970026251460837983746168331298843601647651177374629733137101134495865673352051888838719116551735852825441297012108527736856999944245360589429208174837782176214309608496688972400216453238313006077117708960883904132113495326531341184815973684648704347667202982994102023743662327886754201627107700783118144521899558265356843896813790170154718435509676662567514025515830162645731951299254176951626212591326967659180599655888702925335372195496638465862613460911354667672438624202934575211698614596322600592981962860970443265010361859008067967337032092309061787328473667114268804347586884168799324817803870643856500797685229794321172277935153635448612527636097091032652234692663317408406838700631819952296990477766570383136398203038012487099368910126569696914593071152314558407668148274287611938216005409165214612227903580503792832383265629936805168621457849113581649348585410604074171417881270259918514761617573337027619677870786415411383141989635152553619941695559775523065545778204388850325932565850701573659868459076988605182268338924822926586686108549188292929497088951684200338775549097430223324936965978926509295157759011621508583326611962843502585801533150011229692275259027189401930011735766281265005578239906125285470165346448666295422412550296590361675442621978871436002069291537015427224385088258220047269051452231644142158148801287490560760383961925789867749993922470878810157560491376676832197301131700120368892958104850080976467762694779441744100044175152832232177666059307603453228196283013723389270761797282919100263094715289325302862249672431910145459927070521637003306343985004537868397629902273108532076566550574523676732106998684)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2287990063768852693607158780928,35421784130496021435394,4209143638755366494642367697923,29856964820279730287453196325000198,229723062631075845329589255,301050571432054504695731208,92815345869616387280491195725867234010240357372939,36602375944750834127888,34093618750726335108114,15659892196989046401797363313808403,2535602259293131190786664993813,309522645232919560387007511,11419337388782861707530317337555298671304250394,148891629596499575402064356493141611547,85080734083981415483268999769270227997,1393966070788699087697145232134205311947808,3423140386208715810,152879475833205870664230781615355860005,73112570400034631188710815706995168295,93546810415595301507847283046921218163527198053419,165508440025858918225336943618960266285,309521759789204022328333359,261155133526676654541411377,222466703393909317098968115,233349840089919731243095093,85080896432399606900892277393736373309,1393962083753798357867950921107170037208130,309520579431856254428025924,1393962083753639901542922608613561156113481,93547211899800235693705226790707063638581078266954,309521760167585557207356491,11419337390775405626993057440220058215849268302,36602664199304428950609,2357317124706043034587751715922,290175846811662643952751701,1393961417436008766705761641601685162562653,309522645683402684265075807,631635859755516942799583184777927449515106,2466267935355065087440246281323,36749391391605303514225,291379607651042834439541874,128285836699464857542183266775499150452,2535609513438380704522493203574,2416735833167915194939288622199,222468326869545973668156536,2535609513438380717724418380921,309521760131583148199023740,36306507388855183971454,2535592584787088910602568504449,10437935796064415783075040559724644606934652035,11419337388778967445266288116994370011265635467,1393962083591182549468768610686110852060300,11419337388781563633315683483290395035752338579,34979170576848733148308,2228552017807249618943145874581,165507790800559327367637569980688110743,165508926803664017832559112811427009688,35049241881443712377145271124759706,275661653210286653181662364,281713809660803582755345566,2228552016921805903403476587680,282916093842033505268503713,295010370201167567222084772,30994037658709229006177070963365032,74445774203715786664649797383481398444,3723878398533872664338930373814,1393958760278230075301446400603344334886072,3723878398533818623342425707705,10142403270453787094221273487938746,696981374021653723560518189300762537137340,89162127075863596990073749336167712664852327175357,34387757689040325973183,25475914764209097524529881393632448,89161814849089287120806805232114524355602241164482,478752777568851908727477444,155537931864420007403533260752867169480,243021246520722781740602572,2535573237250959996159244408013,2535573237251068084749592990927,25475914801685945668672159140975824,253908023169185270478725872963636597970,3783299521305122776650427077844,196735561181581219042491285537764316378,2535609505025548419637296731355,3723878398533818590357076350173,2535534551182010439466004026593,251485055405562098671293667,3644784427818549221708359275756,20284826335851861729320266833138925,35273525725333334070522,15416473566350498960768513977292028,15659862480384950356288294833657087,3882326258719940343936451810561,37192960029470452225283,11419337380806195658606187950719647494717445381,307104350061043847020549383,154873723475100705540079158270573024520,3549205980934083849,1911607934645792555884334421258,18905483822641029969115596524754188,35421856179289668883725,37783417958408547636494,37635411574486292731151,309522645467177113512547600,37045295993893917234451,128285836699464856213927621475864024340,1339511587485447807296014859634287121667349,459410703171512495842432278,276876482798848542256010519,1344952781555650232559834728479050459387160,297430878387744801109087513,291385954105702490733384988,272040041236183747312162077,1393962082617824963738429335088492726326558,259946208121428378947196193,513811036672437910421017890,279289021235282238562309411,233347625940143951204357412,291384329711228145885451559,1393962083347991709469889470350593772623148,302264662988605082016060717,243019918301084286475343155,454574999820965605759784244,251485055405562098671162677,1238086335987392001253194372406,2337507670653596717376547755319,3525804362961725590651708675384,11017853186503886705130166833696295694846530873,2446459694656197445091262076218,4209143639198070324804252407099,1393966070950869232843529886020803120207164,2971128636475674098945734382909,1274166737914488049625441738996476888618302,11107056167300686723364091794034103249045951807,10304702164988674459868046803375425,29856964834787577992600490628912450,11419370051901022926415013889685747889660892483,9087618921352024811390322480584004,10304702164991035931339861804750149,93547479476062880168659717073070248187461528851782,85080896363065285472934564519535351111,83085512351595613066579389929799947592,2047375332365407684828060050250197219022153,680641838234351290371258127511000225191244,51227231791569055676588494636759436247115527906140597530531149,2416744297419774144188359546190,90989360939886279692042479752368604810493464024399,2139417916241367092773257385297,2228535090779325331316591236435,265987294976232021960332628,2535602256193645803446979040597,28485195987986680091996,82218076222093944546669809026034490241086238889346,2535602251470612715264715298215,370277297436941326187321754108548752526861181788393696074467644927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 109295096662844343156577985527103929668026099654335162181543689020362392857793578709333592434376092557800438142578529182676577413760389658248869149033281584929162121096296619471946477815721008227273253370902149947965694426959639241093283082435498810313800719147450911666389260186954616467864123225247234740381260177860874541730398960917181448395891707268746697334112874588755306932279195086786836686303008577658536417221721801030310914882045493008445096630813797487172555715358812865373493615670569904047947843829748464504093282246826908931938275545579459606120976401283637314890254640196866900932190460134705498091030624590428208874225554921956889972225647643204371838835179132930882233347415843561984860376991034350712293327152104195534447659736589381088231307362357191118541663275939601292561651677300633171979145434247079109651203413706007908841820810136589468055754352502616995797318106132474527815982366413315946505654836314076559299866217548553658039881180504977013374458293973254844269373048982619555844200654115026853662885467503651668654374971506492690261030514802172777835179053424329651127420827864984021120256447349870789704842139946081506129875351097584365006117765002228241085591923742207259747881311640081012759408547319010255920255710614009781633499781813646649366691388495763142193823589246716425231638307431751830708443677993472396020630353981201007386978019300604990376124445939978899711382092175428345156658086440140433594208280189937454731617705301203794776038454622524142083100640926942344174211619826935609789628740112342304676968408510234719849229906955390809040337038860504693057223656997829432996738486065491093949266075958618514646644496837551937017671960601442030426096262999320805206647868993697457831115239365938374098592992143457901006281373447175476255218121133903981233280559299972924914281528409011301468263336896310999110940431701438258798140814443748370855081610732007260696660037445747118443279143166691638796006746595718967579838287112442344007865264156572214143269509103556480368048189229870893845875663718115027397639526303280313531361763347923368950879066887688191669660150407325494112029298225095453775157562432168974680223076603085493525291715314443404536744180195084474192441364542133213793435324599337113820726082167249234459955977373596736797960380815455643549722466040751145478879914561943595641952131428967327877259288262933483902130186135179189927052300693235628489030903036344729505093659610871831398482400659633011241262403755726911027604256373072929501744326068556248024585199545416227939994754267899601897919959407675773259523048070034406487097035645021301330178490127259239339860510911746917195631587180902995621825919323263662848825857404476957914063718241568996590260506653539531821739128885320265091386339828087418682788949472685168868401305269570565452309544528855665852209041936804698876154707869582221973146759775280581993424790385925949135731792956217428228260784715712083648235788471242053523162700054582834346600663005122348529691247208695028154214126991084554611953024472429904452019438607998947289192966417954465974927006330419452166442949281329432973711002524720776771550667608926779738353395834492076465009198296084386831788564819016755527142520874924305141218405423092952680796001993179096007329195091560105971849740352399572683430038232917303416989320591399117641076233162745229313950858401663658776589130889045482808186086067255481595724676769792413667984923641453466220627773078131310906035321804113568383491609913970656072546609857082036650659674966549100796443312743252964)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1881890118967272017599482238473,281713808976379604833343034,24340129601038615233457584094713405,696982703574088819461061451322748981089854,696982703574088819461061451322750323267135,90988022693711253791940300044806376002923936749120,253902993706008952314042989545632241218,10036386256914969798641717955001019684138784323,309521759915322405422929476,430393531643407235837728326,297424236695074984881854025,309521760131528175302448723,9679574333738317499768422232246047317704709718,308304569071606643158718039,680641838234351290371258073467804696745560,268410017024282097609381467,285340734711847580704872032,299849025319003227543574113,36602663981590121453155,87700090084513048278169760478232580912428976051814,3763488852275622205095306237543,1101550599175946048341196394358428996023211274939143786,2228535090779487476296339297901,3763492480381246611295070230126,3763488851832612105955277444719,10304702164988674333771660383983216,2436525943521749829174854391409,11107056168630158108064251486982997676341728882,31288920806856328877683,2003751407858846420722367051300829188855415,19554580372846190014905901355570810,291385954105731089848112765,3773394791769709966293831423621,11419337390112333092230477030720374681370236552,309521760077484977357624969,309521760077484977357624970,2535609513438380717723344639635,11419337388782131857728669334529410158460278422,84416120086088964778120943507185505944,478753220615010640693237403,1822452069906255648387078723230,11107110614473560575845757856131031849397524128,10385851605610567035968202602878628,93547211801765015379881009575154979732865578079958,1355845140529606680952472286009100484777689,304684285785520993186748122,2535602259293131206179828700893,2525699947904541684425098729189,309521760077504764539868903,3723878398533368230394339825384,4278471909355921905637561997034,2535573237251068067155528161004,2535602259293131190792571590381,459410260377623521054332655,139590177919436654624849254991234444822585609557746,93547211899800235612575588376100381942792073123577,2387020430027470696815352223482,31073909396492041102154636983473915,168166327991116395027156616780703209213,17039707665120274088873382851348301961787217664,309521759915375181712627458,301050571432061099081242371,3723878398533872686337485444869,3109815400085126236027799541510,3723878398533530359980925163271,2198811232685460106325556401928,233349692191672781339006731,2060165574029938664904874792716,1339503611224640976504080513083081382500110,3783299521305104727055732283152,2436499347153718307328715691793,217632475836940282111727378,1366728858223040957082212790969943344158485,70525884537758213689979209900604998254212650506007,261208961063905136542797910847510419224,271178171032292013559578841918857680665,263202803057582518322155999557175613210,258550505072335312766992674846194407195,261208961063905144512800288966755096348,70525884537760872470489338226480811110005930596126,8609116764863874738583548545815385764479309599,70525884537760873444163853538628263602984644187936,577748046133440525747405834013269395496974661709928225,9710831668233078002720773340950954381754640097759581869858,577748046133451416111401704544287857370879061525731108,3723877189607782855722345994021,430406665797251917004543782,24015492194255641885658020816918311,32765309057824266589998,256318839249705473468569391,30506011840789780536712618436204338,2386991416988733892787251746612,309522645683327902709421877,5640161338799407417585637968764799468465349869927730386743,309522645737393088470423352,27156904261108635735867,309522645611279106643564348,37192960000856573122366,37193104151254522697536,2694010198065142935546683987782,304684727534383512554182472,152879475833230049771495354105952081737,78929697532651571066292712053463943081236016797515,85142016144388307138771652497433004346213895116624,29856974723800044570495393638946641,9024387426292149115675112204876121785485342576423749031763,29856945013239101721368796059965269,577748046133440523752833624062887310354449090505938776,11419370059213399496001552987979977873665169245,297428959638095574791591774,404841531388963736728804102642736867181527047652430813605077325670,37635645818847963879274,10527198670543530514911231032647218789401368427,2228560480287986919146734950253,3763492480381408787072150280050,263867417055474969321947524836744107892,11419337380806601623715747925325772025671325557,299840169602647393511806842,70525929313513065459015064340986761139352132786047,11419370059211858032870465797338384709231187844,11419370053230332051838344369271252937969637263,2003747420175334427696131740544820294686610,85080734143402544896157597950016788371,6106039983222637630526575465018493460285446563071545448340,745379728850084994408735960610423067323332092745095063,2535573237251068084749593450393,165504545367422643918882056913446115236,1050917575945906895256488459258192941684655,15416453767772203485967539201742771,84046380532783832604013536520834795346119651628981,38772015054227843649396281637201787796187377132058395256428471,252571494337902819915676777259990652857,4107749086650341307,128285836729181463409278387092004149180,33650104057087244507069,270831410996936424983107518,309521760167611957566511039,11419337386787721639638309821760891396873131970,257527470606111626542815175,31436548886215157979081,8609116764863874738587175323274229652003428298,11419370057219314430325212340777417562882971600,20122368936631224314107737525557201,84046380576342634431771120744464159432493317625812,10036386256914726271057846626659549108294522840,297423793973223808626890713,20122586822542685313593388487677915,700478013600352760747171196088531838309007907257718749,37783526016212301486048,1393966071680818096291487108209264182302689,170161386652043613252557551607039530978,2535534551181992440460657596387,11419337386785125451588915783378185317609248740,93547479481514708793371548315826519677632528390130,2535592584787088897419703752691,2535573237251068084749593450484,5640221203002643348080994673363485807562058843306262665207,18256308061206286343356868947580920,307095643287906451321395194,28485105777428551964671]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 127366568257638957463387479499321075262688198565777455279084010740610727723477269790233537026195803261204850880342605032782382841561774367051068022016117487938020536889729455901788645071187029242832507366150959557151504329309002569983891691552942260476617207694555460048982011230254230065039791832317345992258924994367773912269682661679344470030863191194682745279450198338378367579977682146235663210816410909731169210512237477732113150857288655560631465792383018546069714828924550915187445129283447802956756363322770311338615460170983048762552451453016952670510753877240232673765861532597950253746598549309023088178491825886520418482921146763798662178283798593560356980999499674554206677857541837858638307007322313457547774060619831700894001232446269813768332380595943350380694924943994251165068168145187758031213054252929993858344000131132515422581324768047818107413116043849338546564316066217600170287655866651341467485086000771188012304515075178255069298875996185674521290097002887393272335010386467858904449255378873963462897290229638791911244612877085409578582155494459953055722614769347764904207057880109541801510245525213909001657355295138334361280715227302302910945402417995170074208765263143327444291472803810573473066694937671060843070314900992728557409850096390368010294876923017480318977869449327762738041233921608248128473403768646002836574283051008741197455712113409760658597502522572010276812957471994436720294764586634161540096389441232149836303772960252267627742694936314172664590580201195481396399998669114484447361605766345215386655235173865510069638700892977487375312380347930373771153767657360733467359333795898355949828878749947147801508991172672261024830233356636067326950471034645716134580019093372762547153757535298739122615467088109850623618786320606718928602778875767530567815978573083814987619792315990828600430792059240215888297819040498632049694347679503741086962950414054915948250342242266192596299836105995431859708465570895713998659578394669957589081169366934915430606366784475357736044870540892583413054529821832076496694074771337100529455477794772324967110149621795539346275388007262103616799334708494739506189402962975893912716114131895602515573115419212298639783012332678578591749182985843886401517086135034748111711363010231048854022745706644446911890876352416113585173075234460224649087356154069854269553922896823371083091809031474626941530757634145148862162184403169456978853073084597772036351984550178546307632699244009942149948540702237117775840183161635060627029201977391558776558883294385194898613463692507078550205555135599018872532182419075519857103466596602266083438512835776156930427573156340487638185799925146659827032662577524110394104228283266003200318817979910688796312305601838590250851929304311561046647986319184785008172634238543512918731583442430186488004981065901559689842063621370224396480705604510370799097848300664936430349446973498313334320548092607205052112052858995149257274978726090957367118929983039342194380245602150481732935551709321853272377694349540005217269717627094507138226193873868867540175762108794474694565407924926396887861483378258115504201669116667617008935607999046471241561899516593949046342921565586170540854073590972333919981987235234517806126564047346527515560700626904222433661618196078785700629927744116069372225156444205611158157684439730408294532927374507849682197741352694157233272718396055874911139620073193988644354017386220186698596301231201848194029362910233361991436881572657309995609762720090628166119531394166401884869595660519457199000829728758172624)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [35126762546024131368968,31731696813386354169865,309521760077484979773544458,28485069849815329576971,33208012896797813872652,2535602256193159359715667908621,287751354254497071139166222,272037974948632716422617103,1393962083591568830289144205875172135802896,259946208121448173377918993,309521760167592156693436434,461828407164722774384023571,1393966071681323180664104391631863128135700,309513494891216874286913557,2931588309728621241824291493914,2387033736919700929538910525467,1881891329073755308344841181212,11419370053895838475753362831503742369414125598,10304702164991035048625535794321439,10142403264405468647333385704085537,30994017786378045936772819428775970,8276074915343750101992632363325475,90988736431895140919035151441702034585367416018980,140908553385004486398664453036908517415,85080896432375420562882314982115383336,85080896432375420562882314983457560617,165508440006055502898292060618570373162,688496257177662038279496822358984310115399154041231403,745366208889482131967456631880010859074355889981495340,244598073751871878380875456609472976941,17039816640556232254009918674562183241630750766,1393962083348110551713660848895368311216175,165508034357877938450656615112505956401,1225150123988847053130232333726294220609587,1257898212762012445133373872181,1268714906936699768733835825725331813832759,10142324030199653918879105344378939,11419337388782862024447803836247268066409977919,766340951867956136271361983675140682282259338757806161,307100217990371337154730070,87700090084513048278169778612415239216425133021272,1393966070707579383026588727747493750249566,93547211823564354835301894111180225412892351666275,4468072241212069990,286550102550648480237820007,29856974723800044444341829394274408,308312391463996776758843497,763342315749736204951536435087470526203658163178838123,37488252056408374024304,301051014171944261736044658,93547211872565017781327252965672354291485907753075,3773394791179468282695953193076,766340586537148298597101183440631900065860084142053493,36602375751213432477814,236973665295006919366973559,2535602251470612717463739013240,93547211801765015379881009573383065375519425173625,170161386652042403441258144264275761274,299846663072683562106493056,2535592580064181916615486478465,170161873905285388972324112294699735171,1285060426521840917223159052494453521684617,89890959818081184704979883614096154475989154011276,47410410663440937753481592338762964092952590096958732770089104,3723878398533872721526152501394,47410361614591009132338457011244754543675648329376156339542165,6277865082087426066520168352601077535370329951589616752817,3149719440887551175503970307032294046249717550501345526020536525649047694432409786,1350368717779191276314512898828292689893565,49819812287027473684830956295022900958068490919010109104986303,1350368717779201196761264432038791815502021,685510774841808807534519984016167137338826215931910345,11419337390111116464571744428970725658628593867,11419337386785125451588916373710033274527160526,309522645665344290794281167,577748047337958476761337573903832899754386686178105552,2535534551182010454859167209681,754362849689942451040737989270737969937538491379783897,10385851615281973592885236000528602,168831428945131720480464192536401549531,1393962082374237973251882426918875694766309,2535573241235889101223127455974,158853131328091180309903112977918728424,307104351340303661748001001,20771713123199060304879221811943658,2971186666981141018193452112107,51025923141399394032307986313243296630233903972703110424041716,10884026937243897532080031589239174628882159863,164843095772086630362388716330688977144,233348511491934867213949178,259947093583189105867462907,20771396152520121184184271115098364,24339961226686310358480019850041599,199392962369014254456686341409119443201,222469359995307095705196802,980108931290323318917021862390945226201347,28272909926673525169678450884326154723264421209709766762612541910621657364,766338759481472419565292820373069327100767413409847661,2297839181240535336194228263278,24502408619624691962260516243970420,10214792218503052524503221478316333175498479995,419651273272110123481983268031013834105910005748537655662265112965,6277811183731286583873687783493614867825565951968744479231]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13854394062280085999079860038883520613105128567160979806599101628686023721599915460884637215892021352263437991205170679505997507725691496600466936403868709101058879098266500857362910981924531130105963434257482488629581166909259496495220369036329263231908333945949224714488650689176247074157476013274247588989824146722479501945981206714478162965318159743330797352657216411283984995467128289459458203410601578575357936536297692547990166837734661253514687877908487502354354338045431225896061863280586979257129786241706970686065149656438893625227371785758191542845976881686099344627786193744316862803911962329042943360462363874623085837563839132963301341449004185161901335660810788919500344058962633709597395521224474417315044615528327455872385559806202412993827601759371674626913306670167659590834276226945011226542608878555165202956947227128789919947000119872368451449621017240597781568081081217238899748183313145670345807666915633593423476651157505042682726673322208986314471448595793046727410482196262262967463678783536707264188785739194114472212254437390735932564850972057845229039239898057493250637532132006021376520982653217696547561337404987769719705891242524299074659366085364881492818033047439174398703656304356165159428512599486038061044506450825730153503924391969897490889198947244228289458722047757133851409171870852336123812749155251902987648766422237473094150159767545960242831459265403157890976121639849665506735006223971260142944857882118900216352678917348785282800513255078059753594495050415107329981523855075289412702651774268487480680774862450716970960160304932098207564620897109707100084398347702656661181583674798006464452917651626609811838801688472122575372710729302288000837544513530965693636287513332743981492319159546225591015927207668870437211718364539508863384836611662214276962629963592507146166849815831979125736818445595113129068009096282115303061254512253186693665815726498220917934160037620196454033499268506069233006918809595741274439545187535736477318340893205114741772499281158882525952779168459706346405431240437265760286058256673948664952506485068862685598250676750145935172466693373738595058760090968118668369427863130666530717564250052618215051547675415447194119241276056604309331290921430889997995430774360971607085667916568701647002050158379293450742748849115579584895713724833145034006544216646114381133335970218286699908604831868581957916575090867121779199606737222595244171570740165592011057139430854517411574966385987197555440476476316397056017918429154797033940406459338880136542991729032515682210347737079018379714416439693364304568376101884513450411871759929135412327224853337813174478192919304352175115949506745199572710165269722725388008699868247200865727968499665048306700718073568626840270032498009361748760640616745946591333841905623000916796293713749692123787918732053587391458547879938612774841593897239292825298543060537497762977312650451455567589861118003146118548658199621028993169555051577717069092266413562184032992783941048840087808552175591303324395407224965990246754192434776259372563663611469730476618603841993983724549314073808018103762552142615412599213494414103071509402633302028076236848815292589852171334785553170191003579382379169392213247383005803033524888723391497528536554969723109919462)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309521760131525973862292029,10884010593718641281322754211402749761900124735,93546676393319466469789848525926819444827467717186,309522645665350890280360515,20771574454571847336573745136376412,51026168370609812688210221812433358246223389124701547501361759,85080734054267234994841383487504128615,2109692848188682590625582422633,2129514395926921918788456290922,24795018356953785473645,2139382855178826843498389609071,29856964820279730287453195519695472,5640257123424644067599226463432416514893310332439371586173,224886768011721136313637701,93544713905961930206393052197448722663026653043529,35273525725333334170442,268409573888093162857536331,1306833179713197771608288668665737423493968,168831428420176232246686773836221160276,745378997162613249224356667282476146770200881668725599,24340010752750362510993420037790560,1938410545323262848902126572510722506496865,11419370059209261844821072349575809740668803968,15659803059261144665185629627652993,1355841817459736111682921784454754697091999,766338758901653044403740245295294590044672591522077663,36602664190497867602914,187008108596612294040679578305326778777376106428906178816299956106384053043344482969754623]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1806114178851371392261770910545590793281405359868831290748544066128923234265399706999492051855558153867121605649894304436386019300252999261171760030965377672027294835648983643067123099965148000171241977103686744897728693315558970131582462680665860821716281571885668972098897291151502035917230363928217259104699599928200214095898739602888852387511862920232285743495397371306264150584794572933102505366491979648668518298790057671711619073198929487383641324891571160273139237641527430713047072787578698311658934484421773718654749402164135617169083953730827896853884010214253179641961636568341251934115057012469751506594829536611238691474415555590774447970533760768255819190138105097668003637497997937565766100625953587759828907915250706630403286539393706465051037184735783936587857617255271029864855985995227680572496290201068657601478478667926664220641492022425477310312804902985278572511258706166243348473924251340088937840711119516662340063553998087911816227316890703399606218667166381959427888986436075962792553934060631726689833309343888686735580396722567675428506939118036687655458423474771687501401345562591449161018519263980037534201713871642618917275763935843392573409881543685066975054254980619744381193411482325098614258007041188386778684321984325469449463250434581385194865887795913219998370853041038651555078453097048713387584050287760223507679501537041071163160486122828009746166082886667461291125649834534186842455895288649022566004502639337225679792445204873587157667438846487654571641197267542757652229289599131235171249300729919814000195740809863814829246393185361190033647374220901123257275655956878043853626753687465888432786222298605388329644657833202321884688105554294271298038719431020482911595660106002383483746109702827727087689947267542560395462496361528638371982711252923581022784955521534850242733197641935395672815178171238198821245119078392863005928350004436931687005586174161145141128830447986769541229248673888240176573752134025964654741866260621544049716188617772285598951079423771467254763828964854387336139269049944760037853700012874139833398131216354663472852583533932341841906288535372711744149003511493277220755794953572868343749151831630651823311173853111190685444330384328577026836529092551715917186142398760054919573135485196886130837283807964735745840980597770889096884961628301380895644288494819173415864337677764511587829415539143790204434046612524917803772427340093250535820661992096464097911594806778947637731170177708534508328252906792073569965812209770339712785549507587245463401446230661348390974628561300531152650804949009066273579034692459875701925004203885123106588083887232445754996055000763817266594991735385221057056180914152578765700029370870147757548266177925410259856605438570285512249990991350006252066167559183493447180780193089661445701010435770446367102405194138294120436376784827552716107646598855523600504317913381638071611998925057821242796542590)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535592580064181918811824888862,93547211785431461767656156289022518557243371822191,1257898212318335824243342089374,2535609509748077049690008296689,102283844850,70525884695703738159657523467330583373310105918737,2535592584786602444881293974852,2416739461273719729719708130633,2297839181092961383599183142219,24339961177118580614634365438303564,309522645683363088960822615,1350368717779201196761264432038791815503197,1225144806752295842206742576503901113687395,170161874024088945789219328237215915369,1393924860745101127123729172099833311698282,1257893376615039324939317615982,37634672962157171809648,1241493646080764595533048503130544547863923,270830672514492581113634165,2030458638093624928917679938936,1881881656486462648809960185209,31288920815652421901691,10385831803403281015463050269531518,25475964284228668315058909844970879,301058836564314606005329280,276876482852898320895090049,41523507968177312413699257613957157756780961867895352890747544482066144644,5068787593771644581750397657915638330858635048041111767371620926299526,304685909206980292867923335,93547479541407067397508916782310811628786624667016,3723878398533872699523302989193,160191203375587403560079452066836782476,2981110748332759654290761325965,1393964741803785204058317686691347079765394,10705577402894659213642560516234433380270874003,10304702164991035066639934303804820,10304702164989264179208858186849685,24340010744287881575528233358892439,3763492480381246631096749006232,280497946928776286155480473,276877220794718876200476059,297423793991242609478180252,3723878398533818643129607953825,27168522686218143547522550285422506621131170985436821314513138296513240485,1350402616338675437877422097699664854392235,10385831803403870842890248682511791,11240904201946239534567874542024647284098211250,355440572648317116497337779,7356864657108652269365480748969000631875487073963955330486,83086567542020479491331627350391299511,85080734143412216007620714575462931896,33945342142024709742010,31073919316944844212372974356307388,1339511586917520487831219611675756857007549,598938176717083698697919056325898242923967,696982703249649497591336151901919766650304,309522645737386494085799361,1822468994867730253194719403458,2139393737577238715814478749123,2535592584787088871020418604484,279289906697023172663287238,2535609513438290658918225649095,279290349526967332749221320,2287946543324916370087401496014,3723878399419406447471489752527,3109856503562993133414639050193,2495990595001978371718526410195,30992789678531565876401078630063572,2535573241531235180188105874902,23204007592447390921342438517284312,309521760167556972321349082,309518217960358054099688924,11419370053230332051838344221661271551274261981,297431910666723633908620766,259947536305046874896702943,20771574454571847336571547723537888,2060145019929785963570591342049,309521760077513567076326883,3723869934872201469844639751652,19960000754931576289883107172818408,93547479481506733425396840030547934115828732665321,85080734143383199721572292067951681002,2416735833167969238120587763180,11419288354222492359633786066380360885053562352,379621450331966111025307124,696982703574049205384822085774369082187259,680636520592132038016979820284234238828029,10259431823184070565563253126317350788567539198,83681094364546184953987670711823884335921669742079]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 128593316636518358893091460879804852715826300732173633073116372950274973872335864516541471068093269584122397522966133613033298754632128217352834638440937706152896368362879663560021142228741111927139762786410976162251870473209221759791688818220694914716822555004634811408033886948650796205827588322405782381772120682670411450308035531377473644741783762393680664084966777728895125336723897640878803307990155535763232328211851160797492931111843616222673956770585728792962933806608271302915423761757495276529380031872339643321564238261383095843730686282726902982173966808059975710099811928293444835936307528535705786946850197120586418518939875220221461599244961796251467121090926732764506213693451545243435919181139029629718739083022981885852996507412698425718171084842609984981318632106100830547963564493792503408237307749042952986687400702020141482663789196423669133066169663089771140404093834239632864146589669142824193191857976175099557485701402734647551337432226201764112344358943753210008074485681615472893326015898567354768900541574464683590207423964827211499768880831592181381226481376273480644573178005650197445501230513574085332529723924889516925125317559739231810327324115511556275163695467521198661211476382137204130024677383721674229568054470849160676506080047428589002804383666843193679190107462519698625022475648570013056279866963615455659467248282772536834865421276442928805137325708238763506455855173746965700112260753694186652527264810701794309464393113304574960491687652006371940771294202343042747404292770807436903882539803951211609607207007924850921107508746156666177333721439210213879312011104920106194196834745459933657696206565961884384862514204644749826993540330686638440889826882659288974211750783495213395677861766254994980562513378279339206091211202385647138402328693488021325859617787907922330686765763468491772398798248092614825905466067532158894056552308348925745263400687394813051257796458669083104156968190761367033127662256663200509550173251693127694964442457309862151684269592683250830576147614231968595912030692217999244311180783356363520952395548488026045629346789347826319279743072443414938909146120711399791845593999355165231246934177188443011380920755527564690173311281425187386414788799760979792182544011617231655653106962182454263877428933311457996520348934116883356474581036815912185630464377706965760550186615204429548456275433204964737859482789276258351988391918017377594096975305874890668565808740569499315325169330741361187576123334196403033367099363175838315992644207916674431551425868410980101696368790784231799550247440966646919890009086685114543437286051708055200081402005842965607485675347803523666477184501261895869392131782404679803805677593484006239312688571420237143001153383835441221428964053379605635460409713679691701161298765665299383822002424320623091559705407612757276113738082366163433090657981104770479268140686897800750281014713980651308117833751425257903092249084608897253949694387023778690720773421052188418217861146725288623969517377725422580409778460811175730670250987698810383415849683023711926281615607272140918747853683509432193156558814882816105118568770518072892656178975121208248701)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [132938459470692205475640790089821986310,299842088442344440032009735,93544713905961930206601040632044522241787652644824,10304702164991034832428563350659038,473917517336552123994415071,696981374102832873534429055931778861932512,680645160006038714742878394504207683461092,30830500685095894815816458561822693,163510703383652418382148116492952477673,28485177916393699024874,20771653702077174606656817006419950,33650104151658129170415,217631442927400348351373296,275661653156333624854224881,34535655960183509000178,8609116764863063194577540271069946075953635315,167502525477800362327216208232658149364,271178171032292012969210973965040361461,260544347066012685985980517482797604854,263867417055474975668240035133498466295,258550505072335312176624806892377087992,31885859504871232488134510601445369,37192905966481294401530,8609116764863387752745280545224708387451838459,8609116764863387871602032902664582959348719612,70525884537773501678150126222322924255001789767677,2134379291164775946569547021124618299940862,32210378058529659341058047465365503]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19159851572571136200443803066215738105897103854312432915996401143051351416330762984515718759186056846941979302590435056223422419574701083619894774231834555556295808801050696148035463423581177165950516372401648084706215057533578379648320418762296135426143268550901049265692039600623688892440885625943499172162149787090434825911228822499948436454788580424479001102596829591649939191921471073537061476253848738586683013948061305254105626987242365039157406094569451821945737561843636675268446539306957367777761826638546569662769026500091688350110329919892305302074830352511715272960288367223455953665713189400990987252776947437568981747675996430841211977442064212834781457324488549081522078321601390791196078431864937962173178456583353072710416364561836948258077289374015384626813152303474812911271685653900563532933187573034254458825994893152407075150182814035265247448582348699698084720222043594783832006620473323648102492060605623727538183220802105189693865208468047007601529291728631971079142148467427863615436686988890649418520585387498805796173893216811244337716511670277649451928845369314612857105111310202261099467805970406881311170544679505601683572312921327075060205071530487844125623587533436252483516224356900841915566474304183963711948000099516403145526732692503642121951657289215722137395757444210602934062819772304172624944038016836388738515824128663932264061659722654650031490031479294708910283277660399929543041006115537347617071672403464271018074629818775125798479696572635735533828360768961022062851227117608053740607316027040550543387718015873258495937356213785772283752333852494255477482681262756648206385133487874378070896303867329565260618026207034045801061610604344314815342624971821431709882818801771736877627723921106082402135518823341814108430188260925645437590252399674672261088387535157833115539817923352379489698140009221001611564965553770184052907899595298999422908344580320865871512435182680269570050673183067970257943466580633039877534018553666763735260761876954148866549787646206997973084652361840986802240409896575883150070213995830848788747437138792603010139478470679738598900030779869623590147883639547043643761777680501974030535708384203948414603045115357260840679577561136367455290857191745051222868807752390634498650421356130868562471516318437187464485879695855092983820347992206901342093155835929532111037663903124235243587995283415329601922263414844978027737793428465534958618980179468024193084725722493568035942208677460137331742710205194509678727880274769480379830293216630934725301835078443679261352998613485174651685233106930472942054716023719004984055479827315113021961494346100755352737625219109944547101578726265538118796758574659417032443677536516971255122222658181207187618794754166652782383246982346010562142486874239970703532360058393892064999465500971144585692693307385072509454347117441317594779766316121824041863295373279780428727704793472363585374608441880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [47410410663440937753481592338762964092951999747087558163996672,27168522686218143547522550285422506621131170985429566578985804383584165890,304684285785520993182588931,163510703383652418382148109888631775236,3109777922941762106782305296391,2535592584786602442682270523400,1050917573835823143868442842327748064714761,33102804081090333614405634859081738,31804729866456626707273010776776715,32210378058529660115751955802497036,33102804081090333686472026063773710,32129248420115053506122558002044943,31561340951212806734252034966036496,31885859504871233461035190986612753,1050917573835862777295170032059148603629587,8609116764864929404071060329873390640213434388,260544347066012688790227907845146583061,1185404256376108154629000632145168459174056970440056854,8609116764863063194570284059821124886507626519,8609116764865091683140422471491536722712829977,8609116764863874738583548545743319374348361754,75530820992166468229150737194949959678331539642590218698530846,34156746505225290970786595963871263,152215023827184312238058231641702211616,287758586387105632583098401,8609116764863063293626043664528009568589717539,3109834742898240070094595465253,309513494891214673652785190,83085188219282875150287780710198845480,245252951054120384636087392799660187690,421294165672380003043006216286748839741621762299511245055144140857,252571818539477336479229078406765649982,1393962083347793634227014636972597518671937,680645826161727554313344698854611398041667,199392962408628334090450975320923480132,11419331910365458239730512714646273174756008013,1393961414839533476529603602862093891149903,24340129601038763005572956227248208,37783417921032668586070,2535602258554342601146195550296,8609116764863387614073023012590311724372074586,696982703574049205384822085774369082351707,1393946130583821155288763442581584533561439,4576211425201856610,11419255708385106629939661323829154267172315236,11419337386787721847617072862852946267375018090,37783454024602115383407,1393962083347793634227014925202973670383738,1393956762541548225696975760719725536616572,11419370059212913025183821868122957407338504317,10142234890049179077453326530683006,309522645665344293210202244,36749391376205698670725,160190716706695639377156824317176717447,170161387008573971344169859480213397640,1393966071680818096291487090194865672822921,454573966659204268369420426,276876482852898336198140043,276876482906941517497278604,280504588657459513487663245,11419337376151301485308379136674537240237056142,164842852383184686497463024529152024719,156867727846904408840717657774124081297,153552027870888401300791450,421287938689369804277015054166959882098888303939523822025255461019,73112570400034631041100810131044081821,170161873984474865269956933383402168478,309521759789248006552527008,170161874024156646963391422561766744233,309521759915375184396984491,10214966463680302749065745340443648791373029550,9220070921895320828753752098992908955166709988091059544240,3109815399789960290060316156081,11419293824663554613981815890931343795559211190,1911607931546343210544665338039,1312284344210976793752421506467714578391224,10259431823184151744720478968445928520157896891,2337507671391592660293560705213,3783299521305122719464814518463,2535602256193159342121871712453,309521760131561158234906822,170161387176930189171688992230809018569,17282524590242769544420203588886730,11419032459223868433416933963680799179572420815,2416750341606096287780224245969,19311171596153290128352622249681108,11419337386788614451940479583725704714811875542,309521760077517965122773208,309521760077478384851755226,2278068411928764948962929680605,309520579377813059704201439,2466275192452190033510361866465,2446411331277012322624852336867,109625200910156179237421476558472503722410695106788,307095643360032216690860261,24339961197672090489566136931361000,309521760077504773130821865,301056327482821820817907946,766340586804533987164796664411978525940260793716842762,272037975254912675455836429,217631442134659054547116302,2317687329479471386635106132239,165507547441380032523309614757916057872,1393962083591657923282509440619543292158230,29856974733472189069195587941081367,160190635537468533907214093509017084184,20203666995344106228678826122682650,233350577491257711043289371,152877447354556181365709237652513497372,11419337388782862093811132252842173325406511390,2535592584787124941598879162655,1393962083591568830285897506849610100515105,165507547520611824914157928586044645666,11419337388782131907258363705987757567362343203,3109815400085126236027799707940,3644650234838872595242509934886,20203558037277688427427978528039208,75530820992166468229150737194706570763088457701488166134489386,8609116782813645553012751701301865512858951981,160190878975901376937419048862671839534,1272149491666300455630629935343632341795548090330325299,89891896503827360641330808548035126883194748150068,272037975092747905303879991,15879459185294083261562702769874759899877089593,276875449727126210991497530,696981374102783342633197795423546388783419,253228319048638126180440218127293555008,295013469470373315278414146,93544713905961930206601040632044522090053437399365,766318296317640132250771883570067865754355694707319223,128285836907467798952291855187393126893,8609116764863063293626043664473975169154032113,93546274979905892918573298459685585928284250841586,51426750328292212436159064229608648512101447667839007133704691,421287938689369804277951696375602125699752784816381455457993368054,85373316486320963627592572030858925219156046358647247042028028,85173994210787012248857934211639457967079837880821411579601407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6099996547272474592825657749552445498882584878126906874854728560123967113059732030593353927124106385816138325685207152816902171197195682142605928267027965209574716662439969598574400090458372960529048021404433707293111370590483241914318789127030658720062648119005447472873239692032609142658333944247159759031852374502622300517835146336681379804165230492607145234610118488160647315708859640955634099128963492023989309536017302151829968726901755072576905011608612710280867559768851769918450430217293651131958105153082378568418730239094391196407273569156131464640938742338132433446117956183734935603042315733041125556647578847207535928323662363338986669750188407550552397001000654889707381353638600950872720142699645953700216076176373905508992528076256344465391600559730307486307662816666530250561359375108117994332765566162998039657311898030198824425255645354361478637266914274049268455456907301807784102051313965778626938987892424301188660054014274055593713432578467783766097663655330311459694533586723892252892839369945432142659447612886270839848783795095516136157029784453918306574556400527641275106252305771512306812608463773963789945525971489861382350621643723097777568518937768386427327842607840621609371484390736574399221302303724494554191736322185988807185955777120105327914596914548435989052776179274338991845468799416843730124993768333713515931363400419062888891554427799349947113642111342467969632633043734969519866714395852126899862982249377618330574503156242027294858854360723328494502114390942387479236166143221516127980040174143342461788433310636223680153588766969685455232271921115688297570073483959492505901198515687212322486796133889761520388093217632810367167969850500962110371684219408543734986247776072487746149228813698244348586873821163071193504682106066571229877223557231330310265874874443549646897368554334753916621474665648092859699287871038158414577922006426938061826454756495479768623168053721029000415840962635596477249739862297184446312918033135794221051160632951462663549101398835813403077147215869934636777079985723230164917736345399577027445226990072526939795476720953015362559111244437846541743055524643290400600223208557243046032786303689802777360346760388875482747138504915065919931813903895224809162357733582003815591389291668717199077415967818238025936775695953460203331706921845947466251800735318736666043650232412787518619228753188328685617776989195355224647880967358524216906226220169446728085860836096076713050699703939565800327403513343260767775304862426839365066772066001328211328405348730439584794907386295122741899540975099672823017368113614418027639510879487912018792090805592034660177636864537968301924899348040504673151535600339341928005462921277783892897832307182173934765098580307061031307277974406672725834559571879672012240450513530787592161225721499121060156622977791111205817575184013849739596613513465346363680827298756288625940309644921521652120502676339602403688071480358374883464754242061248793661516188543949046000657011714001847839785107419321212957958801175689783741561160154100667641231972273409237296085517129361405202533226140174691764267934071011741721282108243097474032955930987782371125715742283208958204779603328179535678176930933410548218483700254090119586341823792296298193718376154060936238671413734370554796687116595539601630607641810754868489554652236114598819340655425093130724499076686979618367928679976935229459115898201019547889699745038464881318346328166322188385084890503471682)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20203587762345888685882715879907920,170161387008599359376821723025989313106,766318296317640132250771883571276791573970323882025877,20203558037274736876248221143933846,277154422952948692408208216586257212313,217631441774236927832269724,93547434880021656278118495730239442890108211700637,19554471391804572695708851207873443,170161387127437976370759387727804375975,93547211899800235693744879561279934490214854697899,18175247745013814934872526713136044,19554550636892048812991008510452653,2535592584787124941607737533358,2535592584787124932811644511151,19554590269110882660295559316382641,421299791328806577570481658576296023351562098408949221754020471733,2535573237251068084749324559286,270825949229275392853550007,290175256515766528708846520,1393962083753897417250201016161032365286331,2317695794468965883063828095933,309522350517443509487969214,170161387008612657560837483946911081412,1393962083834957706843500938327117570646981,170161386850117646315695227488653943752,85080734143383199721572292067683247049,297423793991242603572077514,170161711725225841940848548637893600204,18905483822644129094247944122147789,20203558046949685280155370631341006,11419370059876877995880946336563618546846409679,170161305839356538904511919130093036496,9545807976831171804191335983721174354896757713,2337507670653596717378963678162,2693845784153945568554172949460,290170681885427404486878165,1911607934645792555884334425047,110354346587033774409510710776866018016647541662682,3723878398533314187198811382748,75530820992166468229150737194949959678331539354351044574618589,1911607931546343225942391530462,78930589584240907655444283997894333518089465504735,4044309620419920203690843166367207256990257694610938230272469135893476,89892030270184267787095710276778780961129574835175,1393962083348110551713660812840183013188586,170161387127454901332233985939180495857,18905473890105905359223957774541810,1285058431381505601148952673763064305820659,307095643360032216690861044,165508440025862547954346967268968768501,28272909946427414636898626491732640264253749436442057733723950118413444095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1798772060659727059588840579170344006310297892613788416702739578439526036498685110511282883878973152968477011988574657388515841418447602088167825612885819109373469459993050684771018461915179516757765550200481043021046931722673247049743126347042016041481355020781247440871578320336321448589271113259296073755662675265100529618354221637285661289972311643275008259517009584486173365601012009600809356358227327879997932635206361984871204648176395263472293215320850675691491492013403238635240658050215322395899663532371016698129887067822447226203865095585458748086724913529325424816223642606012777358300207138753442736599116988097547071726531725444563499981948958200220119007353797265890271825473898890685066202285283094778417087050742958467597359623463781866267578803940665852479709652770934815054852483730376996681756926339042930990874219154061284356679745920573910337934351059658861656236352733853840267178825797470078953404791855979555191517989062654630515270714726107332228477164855456493298431774765883424901264279522218722496843078451856001587562207644366886580491962339878892382728911473264140025194642535429940104608634384435827703501676102899086829108739756055130196424752776191119913189346896387352118886219997886143241214657111649172514769643638663710585327182114035299726913649518828680262151451738403903507967016601765769949897562000995773300136042082531215378629387679421199404933454490802416513799723754745699115643765818350524154046518782270615243361773193325514739774605197540581981679225802301998323674698939020466297276243769894401826050700687925852994393170258279513548369199591749466884939248577655947717506702497260068482377650340761714957775059534694826541968710124382228923671005856733056830480883076518404516285368190063849367088220966769282886098984617410499578727030839106923421571667777460282852761132476584266980492367441059422503410150650034934446038249923713231390666384022006632735322548882847484839815897901915530420393847944607315908824994570342066238765613953444434413866622860213290360368155926555967152425163496908363008677938965382637250540442660164954433804817494056094262139713748101458905297563554400582653906920168150717199128251440297853862551372243783242009881650350308232487040298916231282197978110871961499142471067833749030586988295088361628158915902876220582755792393007035229256866285397454231956912831052277631528436038113948038290554552954607732368384612780630014639201187116219797969317923557583912561635234313102747266410897935626812429084667231310089365847133094812941016605153895444115647935873066125572280396201243539936268428615314253110366341506809847398982382311115035756974039889991536012710292399885976115998380783872772966752933075546927681901710584417054300778208728060623779840526663668638454868411228432173039436520360971949787267611552017959742872251136279010420750853733937604372890689399872263739998640503570645192210908032985356245895988176403270682078656640751632440645448563166005385220097476478327024101237924780018520010479135930576988435810288)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25475914766627096899858909533479946,93547345677040861750056965676846865817939165488145,93546855033423904722652967773346675214616754791468,11419337386787721639638310116908743771481875602,160186253972428196825429833474640061589,3763492480381408793662777599127,2109704938332592719011907380610,10304702164989707567612562447836548,1393966071031889932534679616381987587761544,1252372048728524237748332796707181006824842,93547211611204231204745257472571709569535384659441,301056327482821818400777716,11419370057218016039193091839976371554780587509,2535592584786602458077848970742,19554273312933297342194661053572600,11419337390111197633862929608523273081410168313,8921348997653296038285825223485591185694270972,1393962079453531372617859288434260797990397,2109683177519869329152853812734,233350577509283104669246975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 883070659176838908944954592966554532523995216343757822219895367929097768734769427637605450860445992733265188331026135897827186680031744203822336996428320899424014887934651740615296292652782544618082144986939008547250434503589565141644590310393737358819495440522353268791816001096314588231701363192355536660561092399042185601510293917021741103303229967435279169361975731083607233376039590882990093761541620370580083594047783209607037521540154312865893138863891525846471816997519225064751588531027771298007110110110409668828790059579414624803011453039580239737723295470645527601812662130096920656205915678605492348986154504993825318339501769177008430546948146247865938728337459781477144351345464180812214070047556795880717019109998164939066533316818791131076022356585344416703822591235222827686518396327775738506715505286426155873671664865294832618334254108245621108397153687659937525523676213390901129822531612947757231186961549708185372039638816664935687746959998739051483473206827107089438354318080675761731178269091888693986519680170693010223876244746157038131246610812121813907420755344814982659884666517701017058857912739219368359636488727606086557788134456915747681872931997914150254614260471158090586939018330008918931622051571843604466667640448966891053274282683200627921856866663336694902761838881266638371969519802727574016767050569677554587197481813116580497290590345618267582009940960434751941698991087616999863947690610645128925258744864125785079188443156305155489458912668281582425661628467041352213759474537563787730986267433676640586534161258530909546362693318314905373231014899671822306724236977642279919816436406662206769833761793052784341613384483757356530966146130282781649488059865002818719750729987748147852863187457320521810748552320064117339932351718661361647676227000548664794598573004865663791620501566425147925743995420147289967668493706726325421390014689505519098251844176484293631228579328407828238969367337146957428870098806129117728893371317575589875636552905461937628503803354535594006985755765012339844347060705877476735686855648077048608914153932342857122781865000244214189256147745369341283424451837399513144518344648007728045871712531395389082415482909152460030240111163745789214743968303750111953358366978832684857750047207375538405050410457336851255575610738559069545174694697224957066905018358597484809554982622852002797773862220128802048724724824677653889879126420349122511528808353652927715523006344319201544511931208075342222777790805227789856974743341047713817911436418420646880329059790316439071395158951465346310343649539788169422022005205972651014826885132174656542870102378729588857021356632767137928084188237569790488766602450571271029341145178254982626747225728700324721170885733639336153633913987964678278863934113825170196306028410256025108043312555065052433075703159390489095410817789285668254079192402618252605979105175447073413226247461222746536)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [18256238726890466736287540865279501,19392311187655202949106124497495566,1393954771863798629099556804823471238030863,1393954772188554867245526324619407890458128,1393954772188317182757983531606627258607121,1393953442635802844183683901016410957686290,1393954772188554885380004148836384839968275,1911607933760276782746869310996,20690424970430395295039698874541589,20690425021205870266866062050600470,20690425016370166988407545351775767,1911607933760168696355812419097,19392311141715431255738278020261402,18256238722054763457829024166454813,18256238712382766028614491480663583,1911607933759952497185419568673,149553809417972216945201523176091821604,93546498161604384784243884554892518323885425960485,275661653210269060995622439,1225144806752147257967595585414544366380585,1225144806752216582608614921041627731076652,1393924860826260476100754496711230620313135,1393924860826260477308204522730379223377456,153544414111962662896218549429485577778,11419206704399982932204769117817666430601668147,27168482239712106732239905078083496839497022078824032643578378994553628212,1393946128717581949999426392375108558267958,1393946128717581951208352248027330844960311,157531205673294849398385101029802387000,11419244822008551397452556215634566102593971769,1393954772188525156684583349392020745102906,10884010601695388578732380188586451629816555067,1274162084561540199620773567007596337571388,1393946131070648485244087167326119721051710,1328615904873485439421442059105321315083839,19229992473988068232471172058064448,1393946131070608871162830035157322949076545,93547345628035547885062048193451252603634851423811,93546632004189194742862242224057610094619938924100,577748046981102991459787755772243172991874136953988677,1116254449337516274300335046663461903410760,304682366351142075584095828,1393954771863768918538613955696873659049558,18905473915493938227229499338663512,10884010597707948059530710901487542764375254723,24340129601038615233457583826249413,1393966067137518727365478035983194704488141,355440572648303922357806798,9220070921895320828753752098963204438853481396179547334351,3624840776063483376188650923728,1339479682118910323157606522559428776568529,33832327020623619624602995055175390,18422125197013582177206058525826018613738776290,3109858921414632362676747085539,10385831779219303918521697246160617,18580935525779334989997342729709292,20771653687570064861296078943299310,10973055669537131685249621952792345125636941551,766339855072482532976529553350535220854244915973367546,577748047427205023003914432243163213318788889802352389,6277856092753776915602206975158466405586597070276891420423,1241469718678251212529507054290117365933835,70710006859389497402454065539466937750621625660303774531462924,93544713905961930206601026119178492012331667990289,233350577689427089764394770,577748047427199573833258825210121630698566169419753241,85080896392756507735118851717140031258,1350395305665283495510594019418558080526110,84044953268757573032165130985194580586836497409825,149554458494732306290311559776452519716,408134146558921001085195263494715830848084647047627939264119351092,1089031860065099614048562973619233958274869,1344952781555848307802709453770654851147575,11419266602073876103405785797697671434514081593,11419353688436941209531749828793308436510451519,233350577905599891205924672,1393924860745101127123729172088836316211023,28485105915985271596888,421299789955534909508970613164041406078037383156476371928459159454,51428197016056507508419264301034183776096246640416543807940529,3451287890363539121673223144103966156673029183721722174645870899144684,12583231707360895227070807753841841918358749136519572924325676822210777601444639416256024013481983]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15394707946913876264848169474613099574514394855872124001768722072771800765620680170515826752554972719768920269153633419053393700927341200815347819954812829318362251691696973637992074754458684610068705810876114777293900566748374742121736544791289005935332094131088926399097304222231053189812799237051213324868912913363691169015892351655828710246017451770632745982318661453771542938103554214890524303110214691024828626679460510586850049741062262646092346353561272320271190654412483810392942808745409008084757477255057012616009917756742613837196824468195894474655366572905462491077177809837307073087880081553396192443990334222531366709716163313119484198681971711873869515544269264610095331631709096874869660429854479436158220904654896784505408660983980743300949431849228775609531922720870001392819575727409457075900701617791245476703692665802414401542851205331273474405417963935427270897779737031506689183730574306561087439727351949637277055971164797119408041745607526652022287441624619991585130114970108332605385329679970342642501279934087784920613536127219325068694070630307982767606623873058303117750435970924068064041056832250799596023798042872973299470062113614648046570310762949537732042210734005623341257684282795705147923708896940000553179108566397162944899765463907832911136740442903781034215154271993928837402574389216339140219698721860677160033116977611211571485454896842754605448135447052599123197473493210958238738406122829326239045360941800858763347229017475400886184559935064347844495917542341597068724481780422942009382373409532926222115427544425839174218677909382495702008603309506762469754642445872178507600816648067497514377465357004611687313021246355443144551205980391689469484114824589468541981493378944825502954176092883518320882090466102513342308169394844493483110939053757963526901246107487732719450685255948273311894562656690532681244462671015638700557247799474427302604263954733802327484317068535488990452825021122749553092129496019939314321478485312639872634510860319861279335778199869781238785771076623475436833873534073558608793796760507979375395176943843137763884646176404955818085715754402389227383897434551955697036147633023143037430600729073791584095591534344043086223384315563245326105945220789765788891853064998602831265099975060559224313820701790156204959714218159672640200628165380840115566379212378739526088186171641379175482727473190302720947678571649704066309512907063768421290675440531251061134366697521487190980197145617877484928414301586105898150218034142386302432030572813884874558871212494939370015684531541172290808581120252743807850343217818712701747615415193833551042360856156615944868911215248219834442951789861822621633369229824872823897636311086105420061614246088938277035540217091804461365512335584010772300083740683385047690952181572444893928894727981962151276182089059699223890864011931673971972018435520200038509388417056823492040351483021700115832088083044505241181275287675678463535300513102687244003392817767657604542523758053820713287353290221214523730893617325963329075745128738117104557917807530138323750448158068017457339538970301094142704012563700636975735775814384008776460739391719198444168844883730724948302969417981216067387611900289621045733617862565231134358919116905601361233699593494462250966104683444240927952717849304399814)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419228485793886784983143386135911310259005557,83086567383549647795743501768631691393,1393924860745101127125942781577794457872515,93546096737299116873306459424013843380126925367428,1393924860745101127123433790196589335586949,6277802215958533402790510701529332629853930714005893458054,93546096737299115169544435008795746510549105944711,28272869501571301630111597890924548242600032513837884631578898475263633545,766333278002991226080060674250040637308030381163194507,766325604807097691780537627000361150744558504175380620,11419337354883329004485505062551558861144631437,170156843352673477432059586505910200462,766318296317640132917333171098621627172707530039535759,766318296317640132252151206301631857975379184827410577,5068874811138348660612673050944498035108101079171999064649205435476118,33798380764743577282711,20122061934756659734875443620882585,2535602258997640941664203483290,251482546324095706861840539,1246944812444485662949671534051214898112668,1089031860065099614048562649351264694577309,1246940825003966461280384435142349456812190,1393946130908201041528902426150349229926559,766338757518990508541229415406369677855353719263504545,3109852876490368361157455423650,2971207226689284079517284018339,1267801730861713394579092580516,421298987369334985510489283855843057152539079546845088238680844453,30911660040112826115123107255888039,1125496938707924903859562873183811623164521189460977832,9220070921895320812417539057171302422814889493149101893801,6277796229646711836365518850482961014882277380050398914730,939944325635564363345286385950982874678480431673157806,9367379064068630342418467639269871314281951105643422591152,2486067724937830946259812886705,2446402868205871066287940708530,2486048382124717112193017587891,2466275191419100237411523373236,15659912014913106721701168292702390,1911610353382803443085093775543,1911610353382947558273169631416,19392271527634173799242138356689081,18256377393099828173483141771176122,20365906453040333704707359691647163,18256377388264124895024625072351420,19391895189024461729843796854319293,19392311141715430931410935128664254,170160494513226768618407951787957561535,1393962748367726925683835542137441751804096,1393962748367885382008864070812628839704769,93546052108583470298631505028543424952387518245058,16633487482925178004902758762293444,2268180606174235228270086072517,274511057093931018575781399849956976839,473915302970537581479012552,6277679483434107963396991445883438609209511104486194686155,152879475892635455621538617119691385036,11419032459223868433395167099092113932324088013,11419032459223868433395157654287090598995732686,11419032459223868433395161786357763109397833935,11419032459223868433395167099668660447876655312,11419032459223868433395167099092129326829054161,11419032459223868433395167099704698040988641490,7013465913298625055980046605240095601848062985462396430547,11419032459223868433395156030721368746074089684,11419032459223868433395156030757423929224571093,11419032459223868433395162671675362461505857750,11419032459223868433395162376527457282153097431,11419032459223868433395162376725631062141610200,11419032459223868433395162376725631062141282522,11419032459223868433395167099668651651783633115,11419032459223868433395157063865164052191357148,11419032459223868433395156030721351153351239901,9367379064068630342418467639279780878782844543803013376222,51426750328292212436148155919817761553056286720337872663521503,76737569292850219765092086900979964963825947345691039652817120,51426750328292212436148155255203813158860945672744579949308129,1143478889656815227346004350496810315162801765103347938,57454312761742336458588541790126962214007169496201363670477027,51426750328292212436148143951654077606272582421935371537918180,6277679483434107963396991608301246725854356515612087593190,939944325635564363345286385872402696403522937709996263,939944325635564363345286385953400874017767466774145256,6277679483434107963396989904093492561311218491921728153833,9367379064068630342418467639279780879372726029593070708971,421287938689369804276925693295147589262053580698376454867073673452,60668188850260317009672465976107361633685430000924945952581869,51426750328292212436148155255203813167325197297460466223458542,7700023915606543264524586073373735646638700866681842346223,421287938689369804276925693296476736128192827671793101016409319664,54642171184289103476390108125122334284911752965002632322361585,5068787593771644581750397657899304777489898158501454434976207127455988,1393962747150782349464735316700606674643190,20041298739893784579407939915884791,11419337354883329004485506686081425633978001656,1393946128717581949999573966327701992777977,11419342834628662621612379678203432795817781498,766318296317640132252475724855286595010959678048217558,7405784771760292603719783444349043168174472948112421333463,11419277465186750859877886889749823821339830744,1143478892110087761962633671952769678238642011410704859,628634168995637049995289760066275528645983036510437387223287900660,51427535001929557950537930495067711923297029354113015968344575]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19810372708776288934271634766489809970408900681769161662931945540202821693525978301078433870069905136586392277442141172905399187367580817051652784608180894763143705570866379806072798936347955414507295207345035105346855423549190025341245853707707765932203935589008959112188240568695169525533195720233206765976867347791387864803881573147525221849364711629490985039416418022329494986590603044515727714194295348049346242334777537299813511230630320167451967873073127732562225998394765200333555768632471321580123358673285331646111898642384955590685724462776393655347590595045198563004309938785169101668285605506221458351807188681588817623386228906847781828839839812532875114248822628599294503370406681804572544399782491328405314594019982746003658433054096940769288167536062948526191941782550279185940085724300179851127318747249003963235406480934419085991636917288881378014948554970067892340585540810700800500975829971343985957106673046195505816681581194344685214556036139983223970446651486941026538567783567759153264600504721526152051811901826010028719435352255368775565469030516091351104390957318089405728570428476523844376784858343507635750367665815224918963750933989230638620138794596301898954349677149069669548828502905246689743328270037586458685434969180335217696365476325266264580579190378068093393725455351122639367510366810339936248223394879469918395976704854850699430230182514590227749159799241334429616072640207209935177416609845781179743160896753498539636939747520776392438561303361252010294108207573895634863233467565682114274888169975124536068320359589202705667893562868016081940671838088807901907372835870347454839284914533251175233737562588133810236139064577578488688583527672759313626781441038792283630725773568262949046622004153384663091061411027555996547872568632279377789130903048922922390422329675868801125023915793198532206270252042929061216420380947479306987211718608822907859621076109279387699984986734066658591974419189356256624220354682788517962250632418496716219807863324325066599029849525995109891087897327668726795462696714673470468798225790039983733022510789445538858859636674459698763679309991812442573878480448608600536564666501097753341075982262074769578798144561994903899613104819564949004709247409079576438010972617606205716532274325473885223712779732515721200337227307288517050230725092193599794690130080474581024182425529911102576486709735990912808758760348654049008534972796122517854765867811493771906728461693138078111430526096695285246658004575460459836839740893929239995687767587222602565827721342896615545645148608519765569134271614896708987962445076012743202622442147784687614542139174012210770624540724907748273606924858439627606050409593507204574906603947973423626250480005241915729815248982063006428637714243980278273810895128484345452177350644609773367735661673876478896555990771432267545102202198635235602608401823106042260257537580313421027981593007482737404425055263248709947035627549366835767122198710894606633359321508325431481795760588807591776724704560636673215407359843978346462063930941551949052531753103324678918747271301415863061222032429267510118214697096928688061435880168735967934240663253602046491343781050921149652617426604289375424235606753368560972703130067530823645653379013565590496491743371732731937)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93544713905961930206601040631748851784911106255639,6277679483434107963412280164171643510943538158441877384170,6277775274271797111302229320702527517422837157081384397804,7725356751401765022909679574168141086160740330497769620301704983997624268047442626866449874651570364799560703]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 777576532052455024924143765612029455494078021360029187663926794777986034144435170773802348509254643126687672038144153436251460219820166262076413122059319290445059106285164746324003198773123744775401967380509972354768184865935883938574819108435572322690528696221330555050384343959571820546148233220579886189118753174011595285208635309400842052611750581301951424721140601348118203345835556255692067133123750124677996903985017683600784335240595752628704916250615016123676511385238136673287326513749258607225770965698136007354491866478884248850213240005580836647516951747915796376398210674357279860062900841257571985469616712376640335700489980151103569917721561205458852442581946830103569812840354766453349121803098946643643510348699319292088065284574169558284461001939295883306842836647162827736947496035229585412611972395118859156619888730560637667609870590161121206409875097273601179040618451557214189857484876114535806476891182381754867036091969731908087641813432919681600485811045949726847206924973158358538866983831459895716026758595064802685123427201046343867174886063046795960918621929401524903016707434826418329306039578365018981717968544064829066297492904152323639191737566856391178023232877410905559679484378731443036351409088108157679776047455140555804103165953052595495210209531101393189818469755058630905935463470833148886713824932710438380725080478030162956530835940857652197618464376693660318181749960021356529970776779813265672502000343344541051036001922436766700245852490053984447035165847571163365729471711628520369752106324229363001039580076971546117576842180839745517987191476008644482692419463629732170158788666099089359334755582956340283819964598252891377354662693842286521418883248048911100716954163664580644648632935698323921110789975883677266158267978444522840730506245361667983023209105492176517290950886659207232560468273676830153768657711747202368603905993766163164633115171433928699084116051637274559671618475983113904377716485269527990286195626135504056220195590861894279980676021638426079517129824685834768676220350189472449770587050762288115951022316075028168680089386217245526374577795074551006696505244210350212123827894668241321881560641953941458174794456519466302623697322071861749898299766214685719376605342423280523062636679560192415829327084105718699839306490086224003472486775731034875600173564237199965806227883034585865161346453988672647272681857331447877959077486169279880187489346629324697491474702099857425510357833428758144822286233918859255559646737690841465830896285621475292501057656028517848405782047569299025264616198889023055397064795704192312564922611728313026564980159963647102068218028684768156078455339961332617449997269066217157238830444479181537286983285101543795063094001233858569910527224270557096)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [170161549465921206990912193606161411297,28272909943136003665049723957643147884206702124046782130606729205296573739,93544713905961930206601026120358146787567952375109,1393960088207983238584406569785154504109382,51426750328292212436273399106841224885263228687161582826204557,6277679483434107974303311613904238551789296333149791759759,9244779420799359233749801743376642979415415989470930316772,4233132914681339817566998294349920014081288724413139477827980217167334,28272154982345256440926824689538990758013484665700068324990456936056106480,11419228485796239732693071893536387888785796603,22828256824807680603254925776731894189071162201623724986984811347990962283992826818047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 243277295284782134908045838813912294208067706518944670568209947203375395430794456636562030385472055198486940658546044060902941336361640630164517896334467648492872741388548659522480706820843136158072246352574227833256504724448497575342510343709579029668723459540024678615859073529579877335960880881502300153357688391740439225799730736801623479363871366485307614531441481600317612220747039689115922695322642433268658660870616385972561289370041825922177905797269377346606865944827091625301637149217220826195829772752014544313741143736670688485272303827685522410676419847722665115140371421592235505039223824529613247658000956936147524095515275958448067375974441677390267376542991219734285652785627772256893239454617156427732398938543004824760310364731475461995783401350320471123229450804433820504617779571860948860056473821163558425553134008526310617440331697716305219051840702898196158762802039774516343207284557151123408845928296152712802992274865283474095419974512853466664785610405634930297710320321056280723686286259087333246127811270790256552531939270765506324540862862195653567051416130348124591357318958622822277804499993544187448081181695415933197126595157489213193125003282949280685826062247216269771141789454977264956537834978236522934949970195239356394957943386514308334277394189051826763444982982704806724640214891559452362807761241656516351109129103904031630428892398372632110005350624371663609841653824953752368652390898320161438517216176953184563286919325594795960387727278306566888945402817792987119084812399263170087074863342788574860951178662178092161810847415439177947378584013925634851518667972525000289063622720147930266594068299752549704955803662742674637849297489513215142234328625740644783843685435287449082739723463274562010881889617528235610366416794022350152551232137968370136752093958182909679806662280717510900554645953912089213319756722218498457000654903630496864896235236281771226917524191227714746491424383691432694948233335619402630102055317015279575501046079353111252570025175924052629660601642136824634873986307517335061470326428009387629463000294922933352645953260278711324429316204308096570228048567004508258861496891957944884565275171430844993379685016543747568374532923460280443990241373093850877633276306754396405649150124551735875094062342638771748321986057441710688457530795808942879979300546410883147529200334040336605401447357816907847720977249423385424379389030516768780992566233807407277043486146743640642622666620641641053974013912744192196446247830159790725056399615518826964852635209210555117407556103159922849238735647528264107610230212347603296823081231198047781440453004361655389380390538837231981981898168827204968486781493863422339406384346977401451304311967895204004211525928925615669013250397)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [766318296317640132252475605977983827181604459441991485,421294366539635535416790659030678801314695584200849833022859947982,1911607935088532428049457229776,46051902816580384907201327688391787667806574931632653785299744842966413273,421287938689369804277951685467292091473373128702683941645293498355,421287938689369804276925693295147508290829174436748170960234131446,766339855072482533642847531147272698078930340112936952,15543018718504482862239518792723936204669013415303645072930941793944422141389073330175]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 370570766938697163503324903442972056445635315079359532495207624334826735259324889381832885353710535461967750285295923094923770777632668912364394514035163806983576709608314632898629941748762495812594254429260709909730549312679003996305814046588905920631715718750516306426477703167504923146732773996487236526203561727743048514384922884962976342852458840102103777996974543964178714113628608786197050962297985692598273238355902644387118539332551289985088070449670838134100185598497690107787683939439118464102514908693625926343457321549965625711696304967159522403870254755960456335236949169765658130714422607072438835091039386812232026903568728384840157926199196925482120424516117408207794395644391410260488807708637758430378953971605277066689253027620925366457661168010993121672668766821199099040543277116574276259079563106709703452878856479599279450462311643993068414609634197416081088193277055361368048480248841773284763400229181210776278358046199241929996215924975947130673111794363172084379403892205700611205887521841264119502654795709748494152091965623310915045242167522375268599746299235723285042190332829717742935482274156693487977896007230356793227887722083218135873935120258887815434376967786753083381455540759576277620136803840232926048532635198707467665915983166021662804982322672648354624252210699003261860904891862482584989460618687282163495628469814314939669554754976269057558483787983061104965335519820134076674398782271910374527950160815271812775407261673377954527605483026843458954484927027352841584832741134676796267603894754337899446199963178674068697433214907664892896344352288804825718876512544495166169648180432056440587774014974468184363283401334641568603302630530870003857925290629555871115581886830283413895116339806835952785006210899326417703017598502296337255237336908931539391008814943360602897138025471659020365595785353822530516912948623910363980019542140239707037720024124009109971570214006467510053625211126556473888167217272301535395274858371078012989697647553827257339144613621015250497517828659032401060652272380716427873251579135273986413633783034954868227162536225175874955160367292896736743559013603480928129535629660346964506323389373694854790893323816454197504251404156196959732710271682132474333484263879355641388693290617522328221760838404536218785352016497396259103773266580199726171010714847519011637625628769432153661083238513525133693839517554204636145134904918493116989414487095653845099134873687188199601865525260532425197459957593579875226880871402165156836066692259905326496268935607031514297859904578643302956751029495912710967817894622093829625107818817954481685596082776675906783810002289204260535842636855508076447004899373697828404748916546209218580877517368349233894825581790785367240647488)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20771099042074399100593211243409774]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 367 s16 12288 (Replay.Compact.unpack 367 12288 22809034276919667660895026872825591054720357813837712304447299453385159692588152780661199059475389882779154709605501089067879452810097257672434258908440416068257238603993351958598383601509432140412797395729860531755582303689800499646392886148317745422982698491082608129381511429761470758762722964776794194030281502108802833660671619794649596734812853519409732251775880681247555695121768572288340867826366731194654222543320293820095182434636605614592502627215213819767383091412005120146180355099385535320378863240528920449592495151743022397709673862423199568928503400281203579068174736423907306303629773144637473122612400665764377205097622801317393100618398901014989788276201872601054471564374753601396614285281417318234618560736726371825243574031927312138665469414314841161295233118450496877796076732187317851442802601553166780805368256135299900906171055989944223414002989790168383123858660623833036847144888251511735834835233780874569046901358165506966303851023135908473466929433101065562386697176681598560074572128905609883934264992053264778348509950099120876866963995388816845444628299977378302956684267506911933158039930391019681360794750297312884590368328771935323093873388567323047355401239911793276511750552311270269076356574089001346185155639885889574798903467391482284895519214335499347476832528882086912993562418884077287907073203463098503066458695486089702430360933798911267833853042306048842464870211818598685426679953947264467461722570776499892365672536289982973362866638415658895665966063714174403753443445772097474236513114201561501292353136631281642531156657080702067880753738185656035395709402734847595184945230400721349656663716667558206968440970337843385740077291685722372632988446602623844297692179166948713513911146274510794341045916676146780244455378070923540379732510322118577591376428752561812341373379592430428000209971114742124822610380270250449735953893940127816292700074697520083887151250128864167602250587664097176046092174634546669761816003233236994725776029292144342387534357337787750365539147163035730839177039325791560204)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437020165875509636178889201040687138038985178460437413363712 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12654
  rw [show get s17 12654 = 115792089237316195437020165875509636178889201040687138038985178460437413363712 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195437020165875509636178889201040687138038985178460437413363712 : Nat).testBit i → i=45 ∨ i=52 ∨ i=157 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437020165875509636178889201040687138038985178460437413363712 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437020165875509636178889201040687138038985178460437413363712 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437020165875509636178889201040687138038985178460437413363712 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=157 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
