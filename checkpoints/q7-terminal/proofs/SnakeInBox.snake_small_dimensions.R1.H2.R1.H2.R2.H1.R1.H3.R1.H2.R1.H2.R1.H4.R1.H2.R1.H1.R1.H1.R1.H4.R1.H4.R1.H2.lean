import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 13745036271621) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 110512261177481))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95118293082253) (leaf 95118293049477))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))) (.fork (.fork (leaf 1171471) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 15944596496389)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 30238247673875) (.fork (leaf 47832447000599) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 7896026202252887867526)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376)) (.fork (leaf 1269787) (leaf 50031738724379))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))))) (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 1286173) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 88521223397525) (leaf 121506572230805)) (.fork (leaf 103914386186381) (leaf 121506840682645)))) (.fork (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 52228882915351))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 52231030431767) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326811) (leaf 122606352326799)) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 53328528744465) (leaf 88521357631633))) (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628540153895)))) (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104984289445)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 33538393350181) (leaf 90671650296583557193433100))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304007577771) (leaf 95119232770189)))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304007577765)) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 131403519221931)) (.fork (leaf 105015105904807) (leaf 131404458746027)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 62125695688749))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 62125695688721))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 62125695639569)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132503030800529))) (.fork (.fork (leaf 132504104607889) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467)))) (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598867) (leaf 6936804533563976614036))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (.fork (leaf 31339772715033) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 1548349))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 103916399665325) (leaf 103916399665309))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 69823216672799))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 106115691421873) (leaf 106115691389105))) (.fork (.fork (leaf 106115691323553) (leaf 106115557105825)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))))) (.fork (.fork (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))) (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 125908377182341)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 44535388921925) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553901283135817486237712)) (.fork (leaf 132506252353741) (leaf 132506252353737))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (leaf 63228026200147))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133604958691475) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348761) (leaf 53332287332377))) (.fork (.fork (leaf 53332287234073) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 136904298930389)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 8265118743802991411352) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 1810525) (leaf 68725987057755))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725718556701))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 1843297) (leaf 53332690051161))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123709890961569) (leaf 9445746397716005191840)))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 133606032564387))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132933) (.fork (leaf 130307766132901) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092)) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143297191) (leaf 1908841))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243941) (.fork (leaf 57731273498665) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (.fork (leaf 8855486620552901755048) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 138004616011979)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 138004481532075))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 68727060930661))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 139104396091627) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 132507192074417))) (.fork (.fork (leaf 132507057856689) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))) (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023743073))) (.fork (.fork (leaf 70926889525345) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3293443))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3490053)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3457297))))) (.fork (.fork (.fork (.fork (leaf 3490065) (leaf 3211543)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3473689)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3162395)) (.fork (leaf 3195163) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3440925) (leaf 3490077))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522845) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3375401) (leaf 3408169)))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3522857))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3506477) (.fork (leaf 3408175) (leaf 3440943))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3227973) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3244369) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3211615) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3408225)) (.fork (leaf 3473761) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3408231))) (.fork (.fork (leaf 3424615) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9664782352))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12482723847))) (.fork (.fork (leaf 12483354682) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))))) (.fork (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107233392)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (leaf 11275427880))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 102264245534736))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 92369177608216))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 100066832859176))) (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 138550008840236)))) (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686)))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [15, 9, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)),⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 23] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 0 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 50 1 (by decide))⟩⟩,⟨⟨(m.bitC 50 2 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,151735020720140,151736094461965,151738241945614,151742536912911,327691245096976,362875617185809,327692318838802,362876690927635,433245435105300,362878838411285,59379802542104,332092513292313,94567933251612,94568470122525,367281180872734,376077273894943,499222576205856,376077810765857,19596021794,23354118179,27649085476,55572729894,57720213543,62015180840,53959954473,57720410154,62015377451,62015639596,57718050861,62013018158,178140481753136,477242008440881,512426380529714,477244156055603,512428528144436,512430675628085,477242006474806,512426378563639,398961164933269543421546553,55572860986,58794086459,63089053756,55033827389,58794151998,63089119295,63086891072,34536232497912903700546,178141555494979,486040249208900,521224621297733,521227842523206,486039173369927,521223545458760,21745864778,25503961164,29798928462,21206896720,56109797458,59867893844,64162861142,55570829400,208930563919961,477245766996058,490440443531355,477245765029980,490439904563293,208931637792862,490441517404255,486042931925088,244119770468449,244119233466466,244119231500387,525629111111780,543221297156197,512434432610406,244120305373288,525630184984681,552018464051306,521231599505515,552019000922220,525629646016621,552017925083246,31947657327,33021399152,31410196593,31409672306,31408623731,33021464692,31947067509,31946543222,31945494647,33020809336,33020285049,33019236474,26577834107,26576785532,22281818237,66311590014,67385331839,65772556416,67385397377,66311000194,66310475907,66309427332,67384217733,67383169158,56645750919,302267762492004626020765832,274909317206153,274909316681866,257312835670155,556419732115596,547622564827277,547622564302990,547622563254415,556418657849488,556418656276625,538822176313490,538822175264915,538817880297620,279307900653717,279307900129430,279307899080855,261711418069144,261707123101849,560817778692250,547623101763739,547623101239452,560817240772766,279309511921823,274910926442656,279308974526625,279308974002338,279308972953763,270508584964260,270504289996965,560818852565158,556420268658855,556420268134568,556420267085993,560818315169962,560818314645675,560818313597100,552017925607597,552013630640302,218839483159155665702949041,379611858025047785011482803,33945864616760112255158,33946116849130403926201,374793864665728548109258941,2476109802223759500190707257537,27451673835331179581636,309522645737434884140306629,311907879299243541086212295,23909610725211147210952,2416152778,4026765516,6174249165,10469216462,36780085456,38390698194,40538181844,44833149142,3490025688,4026896602,7248122076,11543089374,37853958368,38390829282,41612054756,45907022054,129757137703143,120959970414824,120959969890537,129756063437034,129756062912747,411265941475564,398071264547053,398071264022766,411265403556079,391706724319651455163306224,33650536567599693697265,394124871286943072905269490,33945864629959086248179,191337842970868,200133935993077,186939257491702,468448598135031,503637265715448,2525699939344351588937154498809,110874169594,26714110299565811962108,37635807919851809476862,257527913381994995692802304,276870726549865660946780418,111947911427,110876397829,114094936326,4209126706414113260082641113351,461828554846805744978694409,116241895693,102822875406,2337464144601039569515252420879,301056917940763964056211732,110339068181,36750364204313750999320,20771653705709708026163038458679577,126291426936989628764777006963582243100,2535607094701117628934593089821,84567363871,116242747682,102284235043,110874038564,309521760167592166357209381,30551231273666226229543,113021522216,83086161844304760700203810415336296747,102285480237,696981374102783342633197795423551758405935,37783490022612003590450,309522350427347337080607027,2535609512110016986025940717879,113022505272,27747218134252147839290,4080376106034859433822171435323,37783417958417406103870,2535592580064073812629827588416,170161387127468202615645079795671437636,20771653705709708188292620749050184,36750364151517326020937,470277161668759962972721482,67797605706495997883648211980384342350,3119739471842978618173023195473,3070244840157428127491185906002,680645826161727554313344698854611398824277,233350873089538246833541462,309522645683402684265075031,83086648552810605844948581005076336985,24015492190628864552925920927945050,696981374102704108421036125896660724355420,85080896402656397139494066357909393760,309521760077484981921517924,102823268709,111948763494,309522645665357482517565799,2535534551181956409468373700971,37783526058004213338477,102286004591,2535534550296512689528778559857,19797543375053751772243895710323061,83493163383,111950074232,3783299521305122734857978089849,2535609505025620494823520702842,2535602259293131203978389131643,2535534550886916610467797373308,114095001981,102820712831,2941500292524776632087035253122,102820974980,99062419846,284125610047548079492993416,267199467422737639361155466,1881880445346907620353327534475,309522645665377284733538700,2466266734841771506305476989326,34536232493505190302096,10304078169458791172989369094705553,114094805394,29856974740725743986936139547644307,696982703330798953933988280747377105998232,99062550938,70456386216624323759461067773664432542,2535602259293131199580342620575,115170382240,30992789678531565876414272769593761,2535605886513257809660708524456,479958604479581744309408171,70457359891139638563532955323616924078,115168022959,20771386281643460776252222389359025,696982703006230821012279327862065770959282,24015403004544226530929624579445173,30551285376235382673849,2535602258554594675168554422719,25475914766627096899847914417197504,664304292800062000911049284948660000199108,2198814860495936618340010103237,1911609144309572047243131654598,2535607095586705433272448356807,22717170333583424789525594194350536,250275686990227881483047372,25151445798269497118827035401425358,2416735828444972180940004954575,2535607095586705494845100036560,114097164753,29856974740725743986936139279012307,115168154068,4129908222390964493305439719894,195868859424670205243167191,3773383902139147591968094884312,27585315141253940271372237661835738,25151356598887265412911171535933917,116242878942,25475914766626949163759140548284895,250275687062285475521106403,30830530399284500837764638585557476,309522350085045171117789671,309522350517419321306485225,2535602251470738844645879747050,2535534551182082505856134975980,258736986649468025536975341,2228542346843486665651327341045,2416692306967892101700038824438,2377126585694969491479855698428,309522055369566930322854397,15659842680596696044202359292891647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4464737807637317096348573086685556407178230444542591516327434557423413820572820801586888206736305428409313577501369825382869778028617069046544478489514633461090012394227786943546898425529343509913444866729676621452103977158687804896250549826245699964864820052789659627686394188322421589008732405020248918693444482443478704279755790300632610428918475623382315260448532373434662729089098890851166530510060489733483443582377565499960630974404685585047430396767302460561366576134873996207890045468284578753856542863026403731781004667302312640246988413097352119236415895345776657978435559712312206862530242901178614305120979197432915036449988587410694555328281369073629422523956358779513447157302662838561641921748181699002758698015806880934543922738828118376650129606074684706835041587121692350075209797447649101385169079907296535294338141481671122166455030287070119521418778031591397522048765010268464731378397567039076098789078610171212088256625388061527258217988663051424233809710380418540414870331915535303959798958043974094842506133568457518567702219074746611740784032801668610270290268553287589482578974030290113842866591612011414326295415671475585570849066740769250590935722889651292419597126236340148468859904940704250020360247352953152195091622669660656063257545161088244290070172925525074316984142738358275432310081720452337562577262267086270524148403743029662127907277994237398457697695490550397939198406009490934001810321601457516198660688186557895161162231680562143120039913270474945903168778177836745717002629816465533513388542398627394637212272585562855237930400898269236928936635523757297232341996265853695610080599542789075559233823588105453356715669142238524848387774670355438580817917585852490180794209543079418335660568146277477310316426068222277778471442570044278004880134324153364644354205961861033673723802816912412198710285066182902131854420159425049842506712193434715772220995326037789729015867376135590594943928914566865783874615847570365724417651933884705773978989327046571170391665642501723071226182136019505294181750514556391079053131094114938502442911239217450015579826717527014049656447689688219657132584787552914760539650408986561615311286658953408582414827711147088391424780160568846384901562771217591506429258209871435044716934883944081231426680671217994563695768588717351144973237248357984676881605198035303713008033096323260693985871594253769287990115388840914486343410533375256525689789239275485020857308048858818724416263412069246429859931754687132928171815465306811065585445658115271839081448191860317138392154174700996171901536926024860702203307976200631651080653426521531970849404662916254414828956532377598519211694765711758243053176026094436416921315337178720172773252380617467257719537973013466295050624545055040086129680215405903155024302591524458507625875727694137781698236606570882165779511918022678199264803853147627964406181809968395480591030689004194113896923085512654826194592994549708928451154569383308411595740198635026926035042937429636888189480621950699243519475052517229763089918070182187236902011620175969207832716903549724709534322606038672751348445965264157189596353135023862256961866088727873278600965228499716553254633895070333448987968768453262961259577813428516486377032315207470606435986072105361129237725432108009556309601611606616411490101701986071990067764340143359063685790224700270883043569804749867653524604462048896695866604220623782072810510093327549523006383078620173032097174270516922580142631093535380460846510435669414999946350595757145658709821888564826854711271022238103001566397596076381605041665476058519250921463307902346514648295689760770134072952650978064782633885693856382746981886057713279895968630121236880794136844978275324140230503907544101887967388578028509040243193408808916660682114645083349901514220961538222518443223207692120784337898807888753927690355042096093873754110807182080882091696171906424553829314843868381075658509097468800630906499227761329986915532462568078577338458266875733090859561128877331978736351793892220864603154229033099170560349362945113950407730965616269266427023757869241032120458157021763979594368343994146807091744008159232676139591759569007022862439829455972259537063247874)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [22717170333583424735482398665904715,3763492480676610742045980365388,139950201111798142667456739806599193404072349635217,170161711725256067152446334605051302567,2466271564641623431916009689768,2198814858282327329494863909597,93547390322070783830750897153547571639827455513369,170161711725250023999448101722733056804,3080149576924775260475291603750,28558900509164714133691705498047311,3783299521305122776637540635474,3783299521305122741453168022473,93547211758218177334450317820795572604594957554647,309521759464795296782259161,2416716485631858346873209131994,3773388737842498116878146016221,68906709149414459804446805434540321973234739529624107912798566587324332337642289813220786189205476338,421299187697059282872157338507816357268497150091782372758439793661,30911650058007168342646792896844799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 15778540581761451905192146448650772929034195079353379406757962108891397373524395630871076758637653563399035361319771399172283441080347534647211376790830114215435476175053663547357384032425183974254744595251797172294375440596215828054497868793950516228748227603334862656581416353401016280085774376255280593410391820924893759421882371276810863410323998147952716818325591400095380532914110368803770644086799466395500930636267337367340513624735724030939278461658003037442602909282998697074229525090149227561016794556237485696853665483868399685631477504573629158541964127823275601643927933700793844810416317807190950226963439311726883165691687289477645283973571304935458157088026524316902949889497941777493935031774229319305091520765770472907307039933670836867121961832107780711324496322855209064857312582230244404343837019747823595178910286209932266095705576537885161173195808606953024544174221754581908040781915644613825867683586303725084076199975650725636979909769152051367005612024769755219234330689265025699373047197099174837276274455789969905327028869461660576117382364843327295565330473326669947976325392467606119829582840422282578997446304082989715235021046615845285257935184987000290910775158739665752426043029476195403145912199361267159358384248248325800972803969576475746503004885240710536217698932681928092649375570206187873168066161541511990919261257438878403732513187334713394939902353561423081763471238172145825987502414159308258002926934715867914417378634623417061021507019437205843213244487534527451014735061761262054824980866011148615515020604416151682425480994807339433317199296198560704342362522001659674229139849430223181354406502512922905937192310597857619943998565517500147567132858689478540472822826915031567519707543829806103643994034008015450578251610555039967750113961223112897699135851234199176738849632246138705941122252324291652945595975526776950928248630095278211271407268462842223526753418341492070269077608896012420148594396211827760259039088253773233090915075715948037004524660657949658984109763308712270537813976791698402679353612836236596908518014839542387847916236301006015081609287372799329925195816258191753350589296334590069459711700426561633544536011525150120579605396230545655858184754136473599051225452221685435462413358047636057362990252635906382859849330048562360570229689329293292900105510895581315653038977365361832353004692215157866270405374758633644067471540888155389307138972265519714337373552165130286608471658679391531633127483406048269812801682860902247140909468979391432428486639262646881944826508472642737861268714344908277803109892947618414999590387606064522452636183804198996583048795051756811687225568964921715977144055577799300281374561679243770258319298323856674328069908116225637403689775235795280219190019227151819686078783721948475477911817808228817832288776120410599589740)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015403004544226548948421135438969,85080734083956028483959120700346537083,2535607095586705459660727424129,20771653708129330714985940565136514,36749283285420354081927,113021064329,3763492480381408776077034001546,114094019723,113020540044,302259497341767517918794893,109799773326,461828554846790343225611407,29856974723799011120428926998320273,309522350535497504375313554,37339633152170875229332,24015403004543193405155310282773653,309522645737434884140307606,18012968599483738114184066774799511,4209129124560900398920001328281,3793181271361012626553895589018,2535607095586795566837647447195,309522350535497500080346268,3773395996563080669823899800734,696981373615926283982748220930853237167263,111949288608,3070233959382329738058779628705,3624823851101936661010415195298,489630011036498777707058341,3783299521305122770042350179496,37192743583977506772139,37192743713720954688686,275668146031837441188992176,696981374102783361978372380764608531010738,36749391385007697302709,290177471152093813408142518,33649779844097590301880,35420667275173707650234,26861378024972473799868,23909718829193849738430,34684040540910610683072,33059484033738884519106,3773371812585659403318149387464,2476113429001218344082526770377,3793203041324257920268679124173,23909772878986988360910,32321614270791040505040,3763492480381300700669818606806,5575850607916872174482746260864034174791718103,37191554706249824998617,34240472037204135482587,3763492480676610709047746139356,37486702611429177890014,3763492480381246595901639005407,459410703171527897864082657,276872497779647279658538212,1911609144309572045044376442085,766340586893992893533438285476005739579954446700647655,766338759615364013012997828458769718060346784227005672,766340586893987445692172676001092256411559061382501609,766338759615527368489973704847408432150113984359175402,11419337390773377386024229349538359337208190187,93547479525078163081175570451755106320593878979820,93547211812668008907802128018367041064503645246701,93547211829011532865790498938149344515226693997806,766340586893905770612384326279073397014187620625552623,766338759793895206487637693655105223519910928658404592,766338758901740166660017887929626733335599216035632369,6277847119135641698626420213268099487456500273965714052338,766340221518567213293875783208450189033869682297017591,766338759615494688087467431344481142060689765533095160,766338759793895212468595678086641576267792384147002617,391706724409732243803739386,93547211812670003804481104782063258820351132636412,3763492480381408751883483223294,3644650234838908650420291540224,34535655966782998516993,33945288098829181195522,34535439789602838222083,27451890065298370401540,34535655962384952005893,29517817271173190391046,31584104809011551474951,29517529023204852634888,30108185121534821668105,309522645737445879256585482,33945288085635041662219,309522350517419322648663308,31436639013189729228045,406215605132538870822868238,340930363327552033328272655,442483380261475680100226320,336094069753274360757032209,336094070185633119124133138,355439244338615427194230035,423142632894712303955416340,2535607094701117628935935268117,301051014243997462827767062,1257819624170995367112986006807,3109856503562975099229216085272,493256788495342665231176985,493257378863210619048629530,4120007120223468589941995541787,115167761692,4248692427096181505826641581342,4248735956100614165207198209312,113023030561,4169524721794883800937960510755,116242486564,104430671141,105504412966,475112864947218479671547176,475123491568991181428036906,106578548011,106579531052,107654649133,484794898125908214825686319,489619974782594029768021297,109799380274,109798987060,93547211834448739171252313170195550337414197941557,93547211834448739171252313170195550337413392471350,93547211834448739171252313170195550337413392012599,93547211834448739171252313170195622399406819251512,93547211834448739171252313170195550337413388014905,93547211834448739171252313170195550337413392274746,93547211834448739171252313170195550337413392340283,93547211834448739171252313170195766514594895107388,93547211834448739171252313170195550337413387883837,93547211834448739171252313170195550337413392078142,93547211834448739171252313170195550337413390243135,93547211834448739171252313170195550337413389423936,766338759347804071290898949490244162009419149705942337,766338759347858525775094805101303501722658281673069890,766340586893960212466885664045908429218197146517312835,766338759347804071290898989105535377978870703387907397,766338759347836747703611865039641845747782648507405638,766338759615500135264686692892224604956752069493527879,766338759347804071290898949490243866861513970353050952,93547211834448739171252313170195550337413388440905,30255578934535570724170,34682797512225863112011,4863988760683451726,11419337354882761047488119436248624316669203793,1267804147680352996499180033363,766338757518946947080377778575945131956686789010724183,24795342688717003560284,93547211812668008907802128018367185184091110380893,488421084496224636411909470,6277859094679968844962475304361786638328579890561711445343,2060145022143449308805405611360,2416739461273719756116578145633,4576066273292424547,2476144861072528324441068770661,34240472021809630516583,93547211834439433682796375076526026781118020982120,220051213280179667255104873,30831778316589461103425851427263852,421299188359130287083522450624205193521196615682056621081359816045,3070293205454462146271476520302,6277847116577389434207194275991409232179509830927268975984,302259940045597691345868147,26861594155954623845749,99064255862,696973397598874853089400212283006481110392,3070244848421623515705372251514,27156778182317086840188,208703562655783283247874723706804442496,63810651965122397204138449283530167686,766338757518946947080215519299115918593295211000370570,93547211611199578501072207739651038598090443855244,26714110365535969744270,2337456890013122228009368130960,264782796933714012697236882,308303831273901288814613907,2179001772729533281170834888085,268409573888093128766494102,93547211812675321040982798103981600831748274591128,411048357058066173695497626,208709403989753979929430320979849418139,2535592580064181918812093322653,2535573237251068093545686013343,2535592580064181894622837904800,28485213877015359722917,28883389355890008650011861386040743,680643163324250194075370870743721303119273,24015403004543045831202720606361002,2535534551182082510253644617131,766338759615407572479358216598041138996398857279509932,3763492480381300674281539540399,29856974723800044570495395517994416,244588337076039802588686110220977739185,680636517184281176642360187802761217316275,93547211850792927986627491791734350779034402297269,37783490024808610928055,2535534551182082530049686672824,421299992196047142340087530195050808828130489163604669306592040378,3109858921414632362678089487803,766338759303262477236555767301320906044302770921739709,309522645467177112707241406,51428123531104910720441272324764203438808727092114012942505407,766338757518974170334913359014382385203111773851489730,36455018197933184128452,35126023839124121130439,307092986488422860904207816,914746799889189085788320324952080806712779,309518217906306051203831244,309522645467170511610942925,309522645467163914541176270,766338759169425340932557628445824322394190162008675791,193451598171349688572155344,3783299521305176813237878625745,28042438110221288936915,227305653569578170133059028,227305653569584767202825685,168822178809387606603971444087015478743,14929656121781454110424799922886106,67797605706495997293460516603259196892,51428123599959908527286200860317339057932885914609919839704547,285334978570979689565918693,22067737067318784428360186361943526,79734543847,2535592586705766442870347634152,2535573237251068093547833890281,2535573237251068091348810634730,461828554846816746537981420,29856974740725743986936139279144429,123626479682905264308842688850356737519,304684728399169200084915698,19311171596153290128352630305920501,2535573237250959980765545141751,252571818262182395195226978814201173496,29856964820279730287453196325000698,2278043023158189261682402891259,28883300220580402643788181124978172,766340586893905770612627715194317217059274987640985085,421300193063266749540697325535608711927856656491471302389324518911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20911841595885143183693352577260694821390692148839802122542428501652654091641022124125614631236518605232913128313640712080548721400152466552433612901749738471646169975102833642283390210451442429281099127288627192182003247567781279269408743477468817079332005031317944714920106875755722805095010415783478505263909263732712252261804420221840695136847242809594561185441228844878182783884795027974118247898547182532071422236150464182039130242744952263270624997056757483502531871728666500912282967599743864057473241402564400013600182382872421718522784550106722085953415806800541403340059263417655703551914930064516607224730923865946702795771246123455158111143990611084594972163957605179752492982440736514345322211617600002559789011366897534071392436378985774980279944110371828320219602503078607200910482406047721026643140205403532238561323235138896005970619128073968043068698756724881051629806640083560861257839776135696154281279512818581982502823045860936577743431071646098606553413581898472806011757910310814536231922882691392255732178833559700196118103373154491874365898412164673070551106713388299185090184331442373132658680348277717396834822991939154946679388058835137715594323934962273601713521139714736580114501118932364275379149548887265304714171752689177734531574778450534685543465345540075355019463362059989126981383218108672420095032202890797557646018847442127521877524048352031208602187864347007533338508844056392734477740596450172088200414961957798967598321389541623612755211062610170613496543819305584211103748504606513436888219940014804041228144635222207619263968467530985973260810407957333678867818308750816220647255819720142777088721719525419037348721262610409446139846177574944288724497150004079204694696649718256043242668331939886286340481897551706438109052255570057404187029728669267760207024556168792321027815675458471486056054929709536291362891191183992090355447248474309969445813450762985690174257953044635603535679945287449114646015360143411537776822635129755923809619596635317462710041246807976545218184496296176187573902843479690226986065429871081587910199793855889934330385102085178209164599592128142642045256235276576196277653151407214663932227580898523113098946621657355461662169614373332577783085220425726251693423311656990676821580398878437423889952230569685712792064429768981547778400413300668092486832021956022350476854968704824040729947745619308584780496726293025240921530476252654420823915175333223719091574527533352776745191368781568428486328833810668624521803072519998123354170976421105034740946700546449682303472649906841136988395376861793629198404696930872988259134719850671922006712094921084965000197400946408313322608341291742886217014731366072426111231001089462299974431985407541603479579955289972506116335319454017088036761279680804514593287854028829831237354016169221721740504749427650449268302602760376329583821809898594035083424632480279555146684560560681850388220130896406570361540330832280972082698935815477611942175629693910877317438266871954218667021709547275967692540756347008041978894043511047329160272309743562694007890377154228561777738458243375913712086876830633651384603358191656151502338757496249543058608527505922171612760621965882055738752917697718697754229671242512144315407413302555711983182240801501002316973850598974790807813624074015857809616778105599114781599954541177110724667315421029078289925804572591486717347152856123674308659424798024180189531356568397165731123626939813840241929462430256393725480111200610819697176510364348702001306529107897294982103239960146254755901543048801233068518304385727031800449550545245297853131669337918731897572245704595418270436845709851051759004346341985818299885644941123039872047621362940806414984619731775464798191274100963517316711308301373626107185041)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51428246223543304387292153996045985342755939513112457860552192,6277847120962875704225177070826581435361080847771638109700,34093618750726335108614,220049884916230249637975560,6277859095046013380105635586069308601850671636796016432650,2535573237251032038360120006156,766338759793857079575122413866096926442454856897861137,10142373488557809100456557798528531,85080571794990405781694210867874371096,2535592580064145890017490769433,93547211872570334287662192093207101880613585753627,2535534551182010465858578978332,304676020545159103629891102,766340952269434894029464414808736851924330679169193508,2535609505025548430636440000037,2535573237251068084750935561766,374785156793719442013099560,3070240004454149668973682398761,51428221703619035930186447478665389583800401269572172675552810,308304569143664240955299373,93547211899779629657548073370653896283086716606002,6277847120962875644336809720737196781680053746840713238067,309521760167585557207356980,766338759927661550766306152715311236078345025933743671,577178715886279451109385750502753301632569,19797493857452180447155474391045693,85080896402679367025142574303210149589,309522645683402684265076438,308309291618259886177228554,309522645521213711166445324,305893801954896804196718448,309522350535497504375314298,6277859095046013380078386006448103421135477719394146850713,11419337354882761047484492658789787028362074015,766338757518946947079404193201990762140076286207465377,2535609513438380704522493204386,2416735833167915194939288623011,2535609513438380717724418381732,262368634679266714182948774,3070244839271966386558696986535,23041728506159402168703226862933929,579285906007988436431581652728403278976458865303760303301979674547,23041728536384761556596974963693492,6277862089297492823678043119024517398493750212599360722870,6277847120962875617092951988943007067858215847130046863289,29856974740725743968868964479965115,362686601186334227162306493,93547211829001561951990765428208429840809068795839,93547211905237439808240937944796928072597811435456,2248773312146818621128288048869790425094090,615300976753017211059428764651775691265996,30992779768966032055331598674663373,3783451845220452324605416937424,285334093019179959473772497,766340586893987445692416064916336076456646428397934546,301056917976823518943516627,26714002272539253151701,85080896432393562272676988942349211609,170161387176995477069626962895728023517,374785747035484401603123166,36159095574643086366690,295005647204103770776639459,6277847110730089245644135843296549132237102375812626257893,74445774203715786664649797383481399271,766338759793895204493227703377146338844950022464935914,309521760131528181208061931,67797524626382444011397843746247809005,3070196483124643542324197758959,24015373314535170207209913720805361,305894981753872993953126386,2416692306525116194132773705715,421299188604425367748846167262474442063243062268222440715346712564,4549776740750834767195380836799654388824152053,421299188604404414564711847551980742769425319762367342531924137974,34388009943404070901751,2535609513438380711118757664760,13630789516704225927292148277975034,27894846130026611873788,6277847116577523260467755380634491893064802956741853321214,1361291648915733000280632564531544700688383]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3615088231406753483115064484537402493517553939753681686939720947490011528637419406276756285128961183571063583849694879876659905557537226807662804363273917151521901471155816572559954712295537366512040732611553492348544950597625866572208685248557662424116147025123269936280263528167334564462172055353020067393583911734299001326005187940232503613705788822403856778315975120072388948120347992483522136232601295807545363069099476626098415077055080603017139926391708380358922836952859164621845937178280512264678940646555141620726466342482143411169787403136780504761907247421630704744606322957968826180170364038094484947135693946775653412598627731696016361402259094790511368406618422039304977543428554085185904051506138371512503627454737970537047716743956516750268286402697699103073007849179432724213504218765582395272481170359952847904825223282931723343836227361933764967028987916729166977564156139279944438983756376616857224681170659133351885661847325731112063322959784891767446256863595301753273825446662357975069843253574633972306797213233657989709057509628414547599598485330092024510913461024012634270004322707154770874997719460002766975755371173685471440202921017649719693071570077567512888590183808859543883335139289255754143195143819866650033639061796391608499921515507365741287386370126755111821332104875317862654819293553593589471291336723113628084967518136171267900789199722160538105712382567246919366871637334621185048389216569672295109899232565228229205281119543749496929030251643380465989311180665753107492957253361684145805823372178696739687381485120740926426451714438545417345038586189698675594111850907924935073138209487155197943245178966065349460043115054626672446363762163966982837148521032366894907646179571451273560510028558120994037783388159468295876442092318151044090934946631914508873545447802519768966015760666043042630640928569644980023413518005999374863036814679945958251528018649612577217691940358191659298376774562701241733804805923960602014964482035643377924269164781263628969497387712472478922557385895301815189818027813007709826303279146944450830263675803469144730319358224312335128792016541683836652499114441635538733800181249391297442955452752577312589362188075325929012514619049476029985056157131209380836338301720782609886450825011291248876272185312395293387886589959203465226522776574277616114567193049707529704352642526849562411661104491435041786687446935890143877312366633536518341021482068833455597666542581098633704691441679976368334703416781764122246446090407549619792332797263104151139133104647303088652556723060206262799229621128143963499421540350784462523445035262276440403155552310195112002889602919196784360485101876684852975553304611468373721905383398398128516307178641217889002860242951195790567472325599784287928177214193888427239883292481710021815743958962477165782424273026405617869493656183285749709223585856256284962304713097435543556488872968994457709690825793427201339990042745788754686495353673326221251762150980131900489237095307079158266378105208358149197431611064955932887871636994370880283103993040408262126733652693454531375538956282954224278176017)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3109856503120181183866148919300,253908023169185270478725872963636598792,233348511491954676949620746,10304702158946406833337084407158795,1911609144309572031850236909580,76513318925,23123185018779166221138430469642261,253907698650631610280138872415893887001,93547211611199578501002871008192861156408909240350,33797822254624552359968,276871759909884331276015650,295005647150023189973276711,362693684952237913229596713,304676020346983128644851755,307093871986212386994329645,227305210955804592599898159,37191897052389272590385,1911606725867474862646596966451,247857539806734889492551733,37192960029470452226105,78432889818080562102233055728447395899,766338759303267923749972327340751023529853735156258878,2535592580064181925415606458432,26861720371111921391681,93547211829012197723177306639905841506123850160195,35421856282648058959940,37635411574486292731973,309522645467177113512548422,766338757518946947079404193201990319310121131005057095,27156868263103848159305,442483380261466868974721098,459410703171512495842433099,264782501767774642820323404,93547390322088728408743512331575869020320832428113,93547211823556379467277665806183257348474314889298,93547211872557040303892804544909200818648937338967,251485055405562098671163480,20771693325836184570245129604601948,3525804362961725590651708676189,3525793483957514632296224036958,93547479525073512000134899465300438653095006443615,6277847120229849920964107500834941540480472100565859178592,766338759347842194881317795487608873665134880120117345,93547211807209532844928216418869551586710939637858,29856964834787577992600490628913251,20608176124192823071773857920718949,15091123008167146522075523541244006,20040932297552012376965537136318567,85080896363065285472934564519535351912,70456386216586847059251190246918002793,83085512351595613066579389929799948394,555392668548685893131951695983097139042411,128617809089700860333219428829049656055407378110579,421299389594304475479607216993948232095359617328254642206806906996,37339633152170874706039,19797493857452180447151076344535167,29856974723800044516414816594991232,93547390322061478991441008730360707228449700059265,51428221706616941609602139494537696275768663190540900362885251,2535607095586705494857716996228,3109858921414614328486222698673,229723652998932800272767154,577748412356550435810774641731773496124248493688953022,696982703574088819461061451322750323267776,51428123519128269776510442063399254592152597045708299132147905,193451598099274489729489090,3070244840157428127491186432195,93547390332987734252667373714009633755180738975942,430393531643407235837728968,305894244640800547561445578,51428123584992669456444706570476269282491736704581690238703820,6277847116577210892122024546149431390983496648367188613326,2337464144601003531920529037519,6277847120231054313670603233459635339811490208582698473684,374785747035486605189781718,461828554846755158048348376,2535534550739288608085522749657,691528875508913310793031386910261880494301,2535607095586795531661597350110,680641838234351290371258073467804696746207,10385851611655196043942966307625184,3783299521305050719057461844194,2535602251470702789458702375139,1842265156787323341012868405476,2505823989943959364494886541542,11419337368175933441271823109581258892991731945,285340734711847580704872682,24421288964529243791253746905585906,3773388737547332177506926926067,229721881895328943919569140,3763488852275622205095306238197,309522645611292308568742134,309522350535400735809116410,3763492480381246611295070230779,379621450331966117467986172,2387025266911683102404143880445,24502408684908899866776931010025727,309522350283243135798515968,305885389230764286928853252,295005647258153567937763589,160191284663678515975019082395018631431,270826097595949486737201417,309522645737434879845341450,766340221518567213293875783208452255105245741448960268,32322569069099636365583,34481364113432920647118142201960721,307100808070002313457342739,24502408684908899884795727566805268,20771653705707346338470061759666454,93547390322088730680432809062448456592825139599639,3080120554292272171703679064344,116070898748993955215153434,2535592580064181927614629779739,3773394791769709966293831424289,309522645665377289028507938,2535609513290770771524779252003,309521760077484977357625636,84416120086088964778120943507185506605,93547211801765014811924006144899578635003462949166,227305653569578170133158197,18499350300040024702915830128711991,33650122190237037893945,10385851605610567035968202602879345,93547211867122491643106367747216712522589069777350,5122811165946833538773895999179380811309387252113626415301709224843725,1355836496734184514131912357820764578388430,20203538190337785087245997078354383,1053714924651991962367140609291533174364189976364358098,761599071944981263163441952250888814264352931262144111115692344867195722500561374928696612987907366230527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 30960647404041931131319227547535592182731335614163290286885526839962492544743583195413257739912486262890945509343918339637141596760223238996356456639746776510728968628487612595623176352932122379408255261253503987481579031840612173470843156636391202328116285973060575309012000243540859187251882471857066614202760258821105510968940309287002339010104977021612369182929848364528308833178027965056901981144307870763859452613095758026662751718312863719913608402221148899908011465450867459223702519976411707319693351721499268026123985209454451913377551684451579784472819164675822817980448390760696323901157204555289548307808876359080086143350052124833843747522410940798683566225663061495683555160682829797025146112663767375057184373691127920639820352931845599101435970925098330167230753539768455778288912800008292001256902350880981856627162053285895849441804825460310399862231822072395045247434921431909831347278612375902705395528733459927967376022197607351452629455888565665971927287031441647503738959497751564080856244482990164009692548988714606474479568456983203832413190616011251269318763528707534399560370964819007416646137066936389718720270760558410757598809560204039576443798535921136649165917248202523417645225607097204737980730177030239812235198295542313966578486194292585730165307814195291428511679900098479774710291916754780108080075204603900598054731622977475740818975230681626861641079894503460674462150827125122271899179465957919409076048743898882600443874695889115545945732959826605454341863500734942327691423348090342901942046462023784164383384840938214997042769757614898841225624659644697523582166021421550947667150398076932196256068956792094443180293995370163015957017646445434684962176140029086687793526175442810959592577493226135736403413568217856213956169287985657674833570321664164470426588570743777941984382167346669150838926516579408643616994564393775188244436144303181206460985052888730648676712395930686951397313448970318411013677187932525862080151615874138575283218124807091959908303418937016783972062176805387639649756994919075289914965820909649752437419205905247234367346271896958209095192394272395647953810501247322130654409250846905339718657601085988842749924102692595160390426113157494707135292804094180535327425636617724556386769984575708530752061474538922303830973408769921636792309168204627503022004886535739277049306018267546302358870400118680047015824134076052997940356329829052856165450770509896463811354769450344805499134672149293988008520995002699977634048680132698780475965381256438875348919617868058085704987202850399317724947884240060422300640696996729957915131170648144548852494613817420822588410077490524329216279969759608749406207111231211271256854187062710708058858417014852607494848709779726948329270626198462212753569935757166822731516531608694323605974444280944151996736102976304399654282722053808515113020135305305314277765770424189760964429297487634344027825177784829636327379063824591324163504278630577953585327772790918019763999926960278350757247314985709320576812213482939397199471495616730944740672288530266961394634882213383494099711466730922666752064657803217726743069844502885471308685553297838716341532511492559870581438929799478462807940591363928872650335807582808020187238069580568338922935731136405365075595832139635607984849427843869660845072013228477369687346932272864297948449281518162141640676133)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696982703330798950301011905231397888137768,11419337378145143409658692156359811845093202505,25151445730569651220407800007072330,309522350085040771729627724,3080149578991026780494838078042,274510732585297806310147881850239228545,2535602259293131206179828701826,766340221518518196017283572566192084455708367489473204,2535534550739288608089818241718,276871759909884336914471610,93547211611199578500903832177977333900158850931387,1257898212318245725861173304016,2535602251470738844647222155985,6277865081356719887456739131020263307274214846595372096245,93547211611199578500903832177977333906759678794501,766338759303262479232020462686921002854439037859732308,93547390332987735631871226762323222583593822165947,1393962079453462041929554505667603717266368,6277865080991121454359742374354354393456942451672955952068,309522645521213707139390405,309522350535468915193945030,2535607087174017274570175192007,93547390327543218410173318663762682430997571935181,11419359170173520364890347837298307413800917970,51428197183691841748739487219132090572032661012290079969090543,766338759124660495724270209664443776370054602777009141,766338759793682851680432292825759144594592814971853823]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 703650180691775009517116985133867731800921909372322297793797829901985455631325216484676303369280763621528235039173941526651423728170441518039981946087134926737228579720287616413208079986311425060240316667185381175673905624031077820474382047028612183293022701303044701595789363386854694976988426475178451199313497941786867154825695578827991028342272517310678791326124581440272875524024153869603053523559987584564595111362786471580129200050184564119330358222466233122997632573009111420208940599780983748762926128400620315190194373365447810715676548578129519990837755840637317887971604757707828018845016932380586906911843513626176591109176500628188765734151949958617853668203844335523048556018941206464025327773996560049489049402584089120221208226307585297735532005563397281956206281648043990996677298943871446580172250031162804781710857340974927988477801456647893316834605659180804275154559472576955226390593883691310231085828963992609471765475242418937539843770770168783057364487259939127391494138768674440885071325358238715391309302653751304159468411064263494983380361605286454633313905010779141614075572665676113266622106026993709874789992943041590195266671722959557690263222279387725875863447057885938102494482496290169143634235893250883928481957074576849871847875212204496346468910984367224942853316229006398950966647852252710356740107206196781936770149665907757916358881203754642338474225771084456582662463648854878638267154459269207745222676966168794527991867600903080144373522971428523791889696606290863859703396493293929689456071853284735101333834984199661701635614247356101790202326877831268939914360466128558231293662765563431660779153782759437657016826559111731552496030624509397134122029183996022483854566190708043024396689473824362130667002880940619043759554066905072479638677470233759348559818821839305570642302375809336230857882369469385680731131408630524495411389076823337604029535539604763793409230931127346705188031940567708952329209849269131864024541936363358524159388801535020622435700960980289992512096411061365692241466680904413561800127757985802299168485036075226242679460550166238916265277852172933789230474240890268090461577811868392566602872188154707683469955015035198906906599307643890012473393801948353479932411729152551612991008621117861643188459426452548178925278243188428293772116114877400802352206947952544918085820398345016286258711541504010237030169807607807572968232570571050879849081955878387894386139552599375720293422464792716846246312697582637365798357736721399830308745389516550890267241723297729674966686619313671051517459959928341259132422306508600540427776076408438961920754991706144914844239316803238248108520306970263980945852491641618411354214141506105584671109187356625440534139568054569370945478130427979228280188368893102290364463655878515986771484577383724736102038563003121715522778562454562963153264730516875455856036577137933082747497400876966519374853)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4288357287075164736513544494095,2535602259293131190792571591725,257528946850100063522167857,309513494981306429488536641,19473421015406978902928027141545054,309522350427345129734839465,6277865082452846115454916319673026931811427111337321503952,295005499630151179220688175,3763491271455589137254308519216,766340221563234053191507860625373190078439098116611403,766340221607835518997851165080460349337220807556668751,6277847120962875638892291850002181366266060027932421856594,95841197395,461828554846766162560097622,2179001772729515266772325408087,224886916450593578097122649,17850382531872038398223483368840540,696982702600533162111968560114199327710561,2535607095586795531653274836322,220051213172135061398166884,3070244840157428127488770415973,307093872184388361979370855,309522350283243135798517096,3109815400085126236027799641450,374793864827864733374979436,24015403058946036005546125238115694,3783299521305122741461758975344,766340221518501875756356993369428339898420935417601394,85080896402679366139698865363563617651,1560496887738559993641601323218449798308732820377579003992254812992892291057387414733430398330,421299187819658927970669557968028866433916242640632632624736771453,6277859094679968823165792844509839114680337988519521099140,305892768648958714129423750,16876876394544877174481222925557127,28042221911050895465865,22717170368644487329777069427563914,3783433712218764044851245456779,421299187353747358472196901432326132499282189562612497267250306447,1221300931339116383582808661379601074843178601298664849,1200348843866340559347440635617780441473391152362560914,421299187353747358472196901432326457057449929836767259578748509587,318456518312486970566190278683531190112252891757314069831370372966499756481940,421299187353747358472196901432326457176306682194531428511407873429,3451282942801898360604237016533615676785023147907476888357394255584663,1897362868368090918528532586967159640306949368296564411594500251750765343458762137,295009779797226828402892187,290168910709783553533025700,51428123578991376752375787651983675089733504704785827351764389,24015492194255641885658020816919986,295005647258153567938289090,218841106670827722264288708,93547390322088730680432809062448456592825141272006,3451282942801898360604237016533615677434119659420221295686989220355529,24015492194255642137883793501068746,461842574390338143584493004,421299188604296647086391039154910842354272029998057172857537043917,162181069700058930071718311685028388313,2466271563903627561578576092634,2466271563903627561579649998299,6277847120231767812276428944091758103511384892622072716770,1236242590072362033366382571112953186400325769807601130,31732093114755835895275,2535592584787124941610959248876,2085376634133427448864734889298414429511155,3070215825937757376390993780213,29856974723800339790458168908750326,307601009946488577245230498838966698691111822957101042188274509277462551272953,421299187353747358472196901432326132103095432940205017931570093563,11419359170177008988853732719210296413361282556,309522645611279106643566077,28559821554690191024149095437082110,1911609143719132115099280383487]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 636846028553927387662273840934810936253335658090850600355567493077377357595041147375074299027606416279452911936134918393909268121790930227856464913916023959609081683385868281571806250181173709661004722915890188437322875345793194974447123254255393041534809607753214819085205406330959751361581245511705940461381373313127563989868215020579955042805568824834687008951645467269349722427673056883499148814433987716440811610410617973199867905953928468145439936059589427212136911748809708244917185456541884298936914921661992792870929970075074516266278411657449446319066808004987168476226672525322929344397344576301764316627362937314736288559857005655952791553627758594734202305080794804315940501499406097085264208639565342481739436575454671918807414765368144128880005844036509435841930173643995335177692333599091843184880013537255952271053531916336549766026389252188544569592560000601426960333702185929375874966466716440771925427018482151639155991312009722717974592965818381196288541371889558997802689831599036782932275691929172495477504987132148181847230224236136406532674834190222143557781551677970753073262650947356813233216646529664011722694281695091465164144489777034317272909114335088931243657777732899568508123666677665940848140076537795315152475025626024836244627782349473498385075362449988153929361764978305178132026474724953564530653436047608136286234148370279783322296131889827998908735320546328917372900454977095811389858420975611063198695511352321276402694999991123295851157878652275462339022376576791672346568936320101867993648367264591164648310589276116213702405683202897106765020476733576778795891582341033042002416347019222802315201827066990154426396329836239357876880008447702803165663497520142604763393125309775603743882961148856553588859412368543285360300538748513211863830462299036675644306105675288790154551701415388658259997624601963022265906378423699356356758002467179841867190520493896083691553870597801916251565606954858212532975791398196153189116143027043729243979780541977194041175276349937161368204098464465436656630700651663172174324467402891186857139535473983596820409264908407331777951476050208127376340863614191779860057555057289354423756818091131064955617977118394882837479801241522153331180890953218250291709985167391391114307885550301661175880758736712368965226059221803145180619397137961604725663561118729434672226573722754127835104033592326480595811028384726267467004360233163963187089782136638126288899998664011123216217909762486887216318909388199534504032999299946045873571398495531648752230498040897400969951756558764052889640470764710794540855382433279283587387092621847744396660197857406025134839658286779723549678706774516940980592836524198700887171008511965574045125869848513441500399771378725961728104326909950540927808802328895785675034785737896506313470753453673009720560820179779534598341144459019421460428679384444231952674787929693584145709824700967276956004814576098341713891502561226393180731345803080525557781977926158754856258052170273577586112125784553385473874097850149764048527512195075702458515019260105347281293351191089059810200920788467505318142611376375869714615771673412156)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766340952269342327254667009983001591437648758231473665,28558900509164714169720502517014019,696973397598874853084086703286658026479110,19797474050411551790983690829241870,93547211812675321040982798103981600831748272954896,2535602251470738844645074443793,2535534551182082530045391183383,32026574493789018431001,3763492480381408787072150281754,2941500294295916291138081660453,85080896402679373814301015759250824753,20447135079508205076208552031166061,20447135084344351220640016974552686,2535573237251068093547833958011,233350430457776687796887224,83085918386070918423489461105858223804,8296661307512696036942025531428306535106518738,2535602251470702782861632610043,460619629027140528873643811,11419337386124000067759949635168289008934199120,85080734143402544896157597950016790353,2535573237251068084749593452370,10385851600766894692003453246676820,30992789678531565876379096182628185,4107749086650343259,309521760167611957566512988,257528356446190115055902564,2535573237251068084749593452391,28484637436072520851304,2248733440337309546491374829143192973844332,206047540553361057245848460719685934957,2535602251470432558085212905327,1393962082942145433691205595492047173459828,766340952269407661469115889589108445060528852886036347,2248670961509706490331322045985120718823297,1862055270683437321935680577410,11419359170174493970062879912077726954201816963,11419359170177414637045805752618775358387003268,11419359170176441081384830472438425890325274501,11419359170176927859215318112528600624356138886,93547390322078094584727714192914613954713851010951,93547390332987734252667373714009633755180736257928,309522350517430324744298377,309521760077484979773546378,37339525052583531093899,31436620998791220076428,309521760167592156693438349,2535609513881066546688106078094,2535592584786602458078922710927,2446402867910741228296811519888,766338758723372322677826032336785237858326137515745169,2535602254864903716616667275154,766340952447857157932435373949697830987213484606037907,15416433952269241792575318232866708,421299187353747358472196901432324185249283144733735628181711495061,8276074915343749669611879468179350,421299187353747358472196901432326132499282184987819982383665684375,85080896432375420562882314983457562520,85080896313541645765621162123046723481,37548951409483468902005676127803552077012684011548653622316114343503273882,2248712171553710565360928662068665895329691,1050908269402537828443061185261500811157404,11419359170173520305461971068120471969908006814,37339687182169042689952,1257898212762012445133373874082,6277847116577210952015044843271099474977245577716762877860,10142324030199653918879105344380838,10304583244158525925768669290602408,309522645611285702908026793,766338759793944213129432293225380302211262558769455021,309522645665370678268043184,760308233443901561984200600576387386350048853776801715,309519988901836724865343413,2535534549853682745368692891574,2535534550296512689528510128055,147561914466295780339935604246858637242,51428123579001243494206670057300263310768973030054781971603387,206050948493418198683408763329005035454,37488107697127642144706,37488107906035926081475,6277847115115530848826874926969063785064204299448231927750,307102579209641568996368328,29856974723800339790458168640315337,29856974740725743986920746115440586,28272909867433151370069909639443439532531113958975978146492442438493478859,210377887775294474568540113,85080896313541645765603130130740060114,766340952314052717981922718183175877430077086658994138,231611677634022250055905977720271392699707757869102174258922436251445988237279,6277847117672222044744662343303793832672741462223810830335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 58680887686618011296181092651686967674700252716746737988540187440941214963646822946438636699666799525523873378358112900576333844561380673958037949012033499211140081061916064167491944942814906071548226099366159150941179408622386696506902069483975300326153344331211111200398840848609673810351878967361644296508861415668106638528812851059661809417968862549592818903626882988131152174749740200799302547534993676414520492367790425667478982695259776838120383105050274494268558659666060183879958718079650050176879608914838277759547191778065365208643148497856423411128424615369329517099745638851050959427250768504039793297257134614010887501637773390250313565145093269861310105632917758823873727206831932643549203598787797649353533167312748943348510576751515111378306060840690867527922996690776910019795861760756599966799100171524160190709840469693529727963659128292299538310209775645663706041023240966460162965925958092611411098574103918474890597299225041416427807387723819035053002583014382986935885882292867161311306236799546689621355659642786508970089866129859286152356933953732144214127264283676827337176816579239777827389409756809078938355059231628693459966972216153370216814256188104852376870761044713270439359046036136053089515577114610496288709746152856932654565505343290652235672374139108767884279671180189678482283921799468716799933596493661477772662477238747171118882175689361836808507852080328528434286644466463429807663780833998657935778838246235517385491143393364606730935782766664682195968966048199653949210775201399114682330557870622434286914629045804345636701383352714115831713432086924252747969492566246085475793888473651587394037836293091373646991868288866245470430211561639550264037198049486548575025017242609647238902176971934413507100643324111675462804362554952628495952924585556278301376299683819108597027070540810455689603027195105697655778813381901921180538706231034457711675083857484351207571210146030362324110984585499245485954724487712751060460945852254578068036643731914413553317877228907297383846812708274669274331791604770426777789645638750646172825276232522939453118908606719881371345340168553293633569381144662527183938192038488650696031520365548928973195369718006358968923739686900151328053803509322486130099516354708312036460943973378053718045161038245101091307407487720473984267483365691175777180817824344407995745486027223491196938187233266837428601907691297377726650274771436060469522961330269804449159549797103082780618460005882650970833941344123664948620136220478228621702382297560875760436886763835646245202021148987108926872025423993389048311594378642854226416031329624475419103238365364856961187299542334496082440135371562021884044467254534385571295797708737719940417535012441023833705315997805314141174770482837803224471450052694896680421065050210796638786569575114783765216261520923510869575822104310400661610502007869057671542637525522000181250783112164515403372439989606744943431500487879412879897768480090184721307461369045088258012353338774336287458148915502701575466484726745894592052680077886206270610991803102951990084103234836041743750056529572745348356872442536447701563399835452530353353736124091949048171698775753292634581681322579807752232614825987428284653593406605589486082958794878382011722)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [206047540632656932003286146165616943107,2535573237251032055952574488587,307094019668240366435082254,270824178756111695747981328,3451282942801898360604237016533622989810926996945309832335503225200665,29856974740725743986942751649832986,696981374102704114470388257062384223166500,6277847116576586471257795403534531515885591521414372663343,2941451927078907481282826215475,309522350427358332196888637,309522645665322302977318975,167502525012274453737453794897027801153,17038460866539461556807138773021183730405580872,11419337378145143409658690680584246142233223241,290177471080036222859747403,170161711725247604228897073851945721966,205410039833817035988489753970094297851120942708922612396352880063433394960890884331282552,10304672444757948457363901308772512,1219692976910480930055593120125320938397860,37486918601672763351308,11329791356830734615000537334463535883924840718,37548951409489093454882798979865877261161743406952094737756743156449353999,170161386652033940665228821492627415360,11419370059213156424002584969397392247819608386,208709403989753979929376268988227952963,1911609144309572031849968476484,93547211850782292783457359416437747671319769260357,766338759883081859709105965606538207377229105296777542,309522645665344290794283335,307100955878227854523048265,220049884916461150569636172,290166991869980946915369294,2535534551181956376478726529360,93547211905237442729016860804791289630898411217233,10385851615281973592885236000530772,11330085394030835805117537078730253548410806623,6277865080990942983042671140160735673835009643941096890728,154206675261193696308501428277889606008,11419337378809757427359401418264993863396237698,766339856143174226749424417098441845759282753653449097,168831428380554890646234972795497259402,3525793483662492838916586086796,336095397918854265183117710,295005647204103772118819215,295005056854223827994550673,93547211872543747293748401404132804267174276112800,93547211850765675648539132794072087922329803071952,1911601889721474546360600404434,276875449258699078823485907,24339961226686310358480019850043862,199392962369014254456686341409119445464,2297839181240535336194228265433,24502408619624691962260516243972572,295006385127916516320354781,224887063934445564301451744,1802643820646927767148326330851,6277847118770310776431935321948028864333464315852217950710,766338759481472414912832664989184887138741351110975996,6277847115845345003526880875488867999697502653227451851263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 102166827151241109088150425854709126933393743676038749573009092111093297631089370891691037282981569593525526616784066192284616679587381962494101436654508456398737618130419233098800865180394981204508531635271923415553730648674639499356567773264152775689470029489657390801470611586168124981725258637037206630617665213838685358915657045178033681195667622875149382291382906605624098959467196233247050107192660151476009767992055263653372976438016884696547627598069726235187386596404925452618672501293743913341514695818297136540590759970921750886063324837815687358840703864314601240961448279425238652385456022226591931329864611388919792815405059309443962643150673273658914097890540270032899096042173819529121005606771701938656371112291516904395478111297979482416826866161650107776124814641877425892448593670517789521129882445525221378582559602067330224207377900162208895810284667330554622885275776657202290770835908991127599658343809577455197900354723661900516098580720742726148594862035201363618106139910663768996683010881580345119123279867886939218312117180227889303691694143326350161186925140100007033375664967898925194942757150016480968105233860973507953866553077213493247986278696305761050800604095201410091796934378712129256380324169407173488501477451674141195580593561720299001134131235167721376800789850998721423574076403479515605596783534097717543046058427862258952886216787913843714959049521791120233204715560805580661822359002101040287015789891253836318167083908298106840355246705308720619232495716221667273754902086582359656685388345719004156571062409036288363705426666450030703461383223426553524778968061744150896804843815216621605019683151360359659511632101734350684373632553082536700466316835132567299696476706405302687269554549519476782417548910281872543887944817017912409771597296830194902582847723804396626663975671538359173407259327276098932100425235133101424535847115457110284588271766942900259992164330331594920079129706254731987028621253570768913725641528219283514531827564039787884196850393742249825991118357468624514684226156059760777285200187642334090862147281637141869686582827716574904693983610210946002478817061911832334723053326231168113354670228456008507525040986051447438094023697466558656915898230197432408755624047703530397496602790833264677179890417661126360434952394049349664898307819752062993354932949084563786140488156966500131631724124172288764940006371224995447586298583306903100364362232501493998574223332835111750229674499675285146332122488027659630422395321558665381381582221934535701724570697961846592426663839029739540248909956003610127735837784307444243889517914185085338741976079122909056436552243423065191723952156182021886393845870553900698697679224781631156096069641364620563254940179041662751304131086943036786554761275908840771947001526232053924505865014752912455918556259772164216554380987330713825996272683425614812918250295175578694319368783690230781246328644463276909652647400857881624574039796594531180915963061596108593485992287625321261657871753183916658430412558273575239237753667025)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [295005499630151179220656679,35130044629935797741375788629402152,85080734143396498348309954738367799851,25477222166724803548076349318734381,290167877674017455007474223,309522645665350890280362544,379621155166037741365797429,290175256371651340632728124,20771574454571847336573745136378433,15416493386689754300513593473180234,168831428420178650098380066081845191243,2074467659890801874198526896598601539756625,696981374102783342633197723359360650715733,6277865080991121192999622602369547938169337145786032661078,24795018356953785475672,3451282953047452612598547936116668460043475373046104765036001702912601,270826244305052601908142684,10304702155318891306556471733887581,159522451330302317230174187641269297775,680636519618447659082907559281480765579932,290169058193635554231100065,270826245079801483140833954,18580598796416799817525604701217484,275661948358260000913400527,2535534550739288608085254251216,2535534551182010465854283490002,2535609505025548430632144511699,24340010752750362510993420037792509,1911609144309572045044108010239,766338757518979614852784074222757170576692095796519682,2535592580064181918811824890627,766338759793857079575122413866096926442454856897864452,220050180064366329922528021,1257898212318335824243342091030,766338759303262484547309763926609532288371706141287218,2535592584786602444881293976376,1393962079453462041927488434291548865995622,1108274900992304082490006380391567846040355407986645753971726682983577998958214013622782468971,85080896402679372190807408674972672883,307104350853677382245065589,2535534550886862534286651204471,766340221563234055185349844399226685493385460416521081,766338759793682851015412636829244051548292429303817090,6277847101595213390474479150710704695788566348388905788318,766340952447857189169536663810464664451915152693666740,93547211867099229260744191129867503261891415155710,19135433345080672742858275627262972817660486655]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 123790158008021383884477937598608400794556024161425791041297141257096583066930097247703689903501327728030834739370938557528856938273466853932980001083726260004717284839780392638946300383826293261077815267236067725336155502843444422305923824245727068214234938644833998960835820595970340366497233535848897841467523632392518631079836845375309408286531419649876777469749080241791626358807891260442355778351831658721288899420715164027691747721548264233169555851373320412459051001555943200090884895886746644570969981284272370927006512490405403025378195194168222464524385366112380388803444026604868637675624542172926588470070827332762500767574401710836171094880059468455836746964217745637547990900464966442326314586373012572095032882990146280128230208043825192637182492089160703470537225764985338358330164957117504718665558516040098148714223941762184429350464791539452510515158188695564689927460191350819478170797254572020996909869661537470368718845181252030482625019155181521790357552143898810488120417867851280244390285238508131936998630917284655733677290989902007077980647513130720119466638282397010200443474596879930697977599496547692062601318521472913129706046847153895004681005343187023290586145180261280803161348541752402449234612765242037808611680388467684825884558763574912525925671554375233180221183957472731559725344357176339712249890422628857804741437890521472948178085467354072054063711101550099119894033329162523133733298593759298862959967579356160080801118377928148855363029007942696460838709645621844783050449595255061829334412431818172750853598827541956309627649364030856247525857901777146713198694205697447482318623050306989759519629202037695170750508480211803727731845416798180624027852862930650833361370068275041301623127522931252427038037937508420997668231445575209975142201730605630662200673561590186157351359594050057583127151644827094774076160531129906596143609293892602341304233178862407667061562455166691937156886942410132673543420925778004973895490854794926354492946658968602278697999100839414981098636152940254354755163597217081141734648563042415062203639410577306681053627161236385762070870024147649671449838840375549127923949074924385314215025405308562716708093452377190671295059192595560924174924632857146280928793902270037414362082179033862591075564466598007868075725666593899821820409648732662140568018246493026327981824235918546201662589492154900297337720383304377911226963907881260909432042007124971032409477356654197842231876164439689532327810925873302025818422657516164186916679636973958139258819824147194833260224349376716675831334921211472893107463227889974449737167110134112182763401746968362484607073859426134089175057997411526036113068526206849153276845896523289893043886685588389022014127226107285410603804528357956442900402572418689228356529713394438223190343282601694342964662834487917097643955399353778827835676365213093900686531470174303422073123360393632161929472844991666143295476699518739518074441847342529850541048342420652918954146787425049142973671027542723206790037029831622459503958404995225539590767019905)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2535607087174017294367827960863,696982703330749425451641064552421783807030,3783299521305122776650426033208,24339961177118580614634365438305337,5442013464301227563433993512403014267075601474,5442013464301227563431575513117774825011848259,5665004574754145754323878283365592629683102800,11419370061872261135756203179224690643673293918,11419359170173520354983200745556421327083807839,11419272041939043323826587050114495533252224097,696982702600533162112558927979952511001700,309522350157131355680285896,2535607087174017294361921758409,696982703006230871793214283726070234621131,766338757518946947079404193201990319310127727534154956,170161386652033940664976615514102867219,679644810297114366321145018928095598576377582092025174108176885014,309522350535479910310225175,290168910637725959495099673,2387025266911773189790659454245,25476925075622780022012931720258856,45610191142534847405729470974943117822757652804882903765594095995694359855,37488324114027913454897,10304702090029222445143530159777074,25477222181232209360021626944202035,309522350373271147880817973,1372178025876633470781004346035002945217850,29856974723799011120373950611498299,2476164204180808097878546818365,7356864657108652269365480748969000631875487073963955332416,3525789855851890149130914538818,29856974723799454148540266781779268,51428148143835995541944240355706571300703078287114070437668166,22717170333585490824870647099401544,2971186667128732985183248459082,2535602259293077156387230491979,1393962082374237964788958751563930099524940,2535607095438789152135241966925,301050276248127125394171214,227305653569562776970372431,85080896402675740247755807804422825297,309521760167556972321350999,3119763659953011044124605687128,2535607095586705448666953327961,93547479525072848197433391153430533487077886207327,2535607091896960275367265740131,2535573237251014041555407185253,2535534550886862547481059173734,93547211807224819697066296933750631902339861259674,3783299521305122770040470873499,11419337376151301415981318789725959023700092319,18824057038719933631408865756587424,421299389594283532527144122576669171352475780109537289987263571361,2535592580064145890014805927331,6277865082452846115454915832875388193731507522037671470501,766340952269423973754593324825091194792344684085847462,766340221518588974749603127766592318800101585599210934,11419337354882761047485701584609395054290019778,4169449759243347583309938173379,28272909954657348149234334889621498599088225986201080635481574704055461375]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 50627881182415420899036817920156269460064430398612428648034376051061395050891176143587688373764524273898263597718105125014622502735952659195315402719748644989821815786545231355264238380971297834167690947004966622376591951077584572220082018377230683486406939606554184356913703394854217010669217199535740439771051209950748036228491636526823832927362868582659951104187216789181802723517951870394538225001575944165807704366021594133802133461823092833219746835615379396659885295858699815802200897035908138918218935515712971244397206709885082460109333814727838264767115528102279201842891670037091310423720774324413145948316113848932245405600200783257669005130284685112703099773516391345419344243958601545118778626723486808331002284543931153506056671696033606049077722638939751564645342655638501431871334990849376066730592449150603936950341841313897118257363855352712460132340843460502080691072189758675515000566493272883974073661044088277369976113976915224047900333071580878438026105817417628283542169934951752590390512141687291391718814222947927506056151435313656514872830800527733497463635733301132928746332773985156526872535960657964616956826628416818970951991113245976907011760691823420980794030125476955506863275005919590303122949790978617654931312834600194510567947737356618375373761545155458237522910914818203581708447198516318254212904524283475440849041059713917554145260385967609623275705030973154755906050828314182520446679714383298480222280338411421059951232346495044177946493079153399839933494882516365434151226218906857472161428997372944622642474234348469699962060661212929911554170672674480559299888010996264305611771745477028589635017371557268826175630690417724865915566316957436465853670432260296704058560354099601479301571183610096770563870197856098808090809418714026245462364748430492233661852864874652048850612409022485894355294983509649411421708968173074536050984247524139697622866368746345005914639697656082022764029375065433971250468792259503757336427602717408961301683312746740749908001116133745007401527407309530850333766584319238669318902781739251522259566256920261702808948368368427615688562117386404604052256505612011838263915030072817526872476272928003107920972426893084107236511592956885860398581017797622051442552430177444168449885751208595038674188466163262474538080889581561808555897687414364792768707524430670560880141905076545268204729775391998634388219660078641053908832171754164135472856791348352939079052446925124451744884083010791085394875661622980926346479480677310104918606848621575503638721312825294580498526412100012658721177525796498355541875665757568634614626340756637510562645541330423207399030351467746339868144673092747462576490048105438521452490428786563979695314834347256245025162816269916962313996883360277804527250137012652413902983987562362052304971118890981561949906103362038252736528447240519973209409458425326538467613173927296145908117614641736249387575391595624914599521516779196837203206712502685152418986830585126928520913887549392600655216593841542672143002213288365)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [233350430403744487384327849,295006385127916516319831723,11419370059212669329246148940263832462416881327,421300393955117050415570739691082874251858817597071923252115482290,1393962079453462041929406931715014041937589,680636520592132038016979820284234238830263,20203657043462774448114776101365437,421299992245125910667165247843584409849896460260228849148831213247,2693854246192123169167184012995,2535607087174017287769415788239,170161386652033940664976615514102441807,170161386652033940664976615514101229460,93547211611199578500903832177977333900158853162904,309522350535433721157953434,766340221518523661803207947754666490428307727035377568,3783451845958322087553799006113,766340221518589003995053033127113434233382709307615138,28485177969182337640355,6277859094680102698439645372513852059349318220192560949157,11419337378809757466973482675217014275682314165,766338757518946947079160784473657699483604136507123650,3451292827078078319869807973070762497604113201346311588565433658583039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15991610479658469712973176760326855020660545659462449504391299143113403266453225218471735990266692098094866497620056301918860546253303096958615615697743741916898263960878469139196982989563308387605813205265409621652447011176268048822453278997646128135145261450726810237725768357867723884415348887972349118203404833221270537842712115585848688984621253633539581122282628107867604947118722125927310727011342085184215584651755068708334570505159342048698527998200198204172399952617309279181714426612164833764712320196743518384362741467924028974468792850024054658913210306835836143234774178892556009596105908752746639985740018602342422164481273361162816988576583277964138883870912063074508023383781822829461425136250292375546011082536373087893046872030824482796217595696779934999380902608684099660913777607340151579154184735265066741733191946367969618102571179256689020245377561284055185407750844874074777262162183646150629948277213125754526110755483334179651157170705812592408164067219240073550393592522790676237304831824878308049736587758702632615505060486565197373808424456494291602270582784725636191765568196161023094439056593382065670823789856194932110901249451480383623450692080758873344445674220221363875284739247138890739030089022490536882561894707195122261742859736150036855548761425722123979723451872584825542558243883912425508692320745982570044783877260522615211095735993901695739513590398391008534593340097056445098730826111838075968598184360425840818086607888688075854656900145780397045378713992286202997554409110267670284360513976152145903323862508743049875383460807521861732910556055046148927998790642866487039642377941857622018052144915457270398870548113297478692274582641226851319657955218518470884875547443560659572621381092075824249956661515796499899092067403080565689096629753449058742997374778082451698685462663719811068055914106223727437975006522340953750175255081321140752480176889142812764642377314551804359492092922602643890778109596137154169518780815216057811748113087755410858457269054132812786479558185489930003907079547237230335759899920463871249747923126461174705313836501147045666839207831869581189941481562677525970165154581726710326251669014709110867238945451183892767346320892425646555856503366800602270749181378656670745034886722484836274582739372174314044602566461299855932798457910874965256138534190212216623772757186521833271513689126850614485108216759769531656598519675367742649677542532672421811078756485595291223488576398076460910417467308996685489976631359992194390926078166820855070155446501436577169660302833348608427446076362381544767305408123558433988235048857188683771114303355126390975494343777371563942961910097412072452831204207506983925636958299934016667091387166535960496609727395168293803153947513941056704885993020790532064568372566631086791820614799150807821730451472466435058522518043939355030205706149904287183680067388856272019948689179196)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535609513438434796097339107335,1393964742452822308957615081292348426823757,1393962079453531367781860898198344655317310,11419337354882761047477239103872092651140819263,275659882268902548737272128,34535655960183509002561,11419337354882761047477239694203942807081986370,1393962079453531367781860898198344655317315,35421856179289668888904,160191284663678515975019053803954940236,11419359170173520305461969002049095908342507853,25074467753151493650938690670177526593154411951772779833539169929618334345811875473743,15416493386689754300491601089571153,25477222181232208531357077693966674,51428221709610095892556181393318935994846941264558998218877268,280497946928776278099339605,6277847101595213390472485146408172436047716891759579638102,145065456842446997392763189632344806018591718910296,149084586345106980417823322922314584331442700298586,146526958479777900310966874465061089047044818348379,6277847101595213390472485146408177272341363218229022042460,51428123456267988094750598319375788215015872691226061530638685,4745371912605866351219866852216887326721145089824707356562769008666975,6277847101595213390472485146408177274112502965249052518752,51428123456267988094750598319375451453012193175532106944751969,23253215666689872646951695132530477617811155622852822355600142314382880883056017189219,559522977612666322320784272667818547442744434051940644108108441957,51428123456267988094750598319375748596102896705250081511123302,51428123456267988094750598319375748596098321984779593261033831,51428123456267988094750598319375847661534203837598897085557096,16514582946781874932199811643236396402721932649413432985063449321167067428026478799210,51428123456267988094750598319375857559009298636694399004223851,93547211867120499423814398599694811237675167132015,2080011867345974132076659447647800379877745,24015492190628864552934718363150706,309522350283243140362938739,51428123456267988094750598319375748596102896993515646330415477,34805288373654612761776108930771318,3109834742898240070094595467640,85080896402679372780652826090961938809,51428123456267988094750598319375748596102896993522243668781435,83085188219282875150287780710198847868,3783298311641217184497502235011,2535534549853700750971109288325,93547434945367169083624647981441208884445461817747,309522350427393520863947156,93547434945367170057180308956721389233913523546521,11419364614695285372061221166360288288156101048,4576211425201859003,37783454024602115385789,5567650285953960864957210812370986062348346289658557588573496971897278,3783299521305050683868794792383,24339891873029890508270741239015873,766338759793682851680188903910513110940216602811312578,10616428886552806591494512167110823611964238276,3070215825937757376390993586630,309521760167592153471822280,421299188211977786432337105707765705612178778874536816557853026764,20771574415884892781147739069655501,6277859094680414946983383254094571042628181820360451303888,93547211872570332583830845450837190193445202078177,10142234890049179077453326530685410,573442740220602301465623273594431898113761171720508281694221062962328532327626785156465777848410566699519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 171293656158221488843871616860327083810537256070722126863521978570848723276673755362661691832295137496837948227239978745971820320766284672220663847301855802933513549879155320761592531905623998193029700153111672473233067759649189336817745139297785786776146858517800842950276814003426164370338722138040684526757186989193752421316207882367352213451165811137221715833825885912027932813660327940794873871689658266196237585628009179793258748458870595154178460308947977699657695118292775017525629625340923220843835707016261446840685183869309457012766888948150225140056410817998631223228626081631312741219747715673653875793160714569644307006170843541923430543742177635670568883528037385615504233554601761909319866004347968973456098766022176746003531760211813051929855331609852014878761701498002281815741930190685600667314399634666733058712118556737195924071391229388731121357816227705477164119767070092128552894599765226154428069760099411384980040783788929148839738788100031029187539962799533222106357886511434212630322965207242081654558970971498402920801207445133893547873950976324378147573923889395262592435603083339872724205822006789552012155887421557176336578734331859511454421399814118646774354641763027170759325618655284375964136848712750734152142786321908867592429105745559499980475970788035569122245456764688264854763218355647240722144253815827541522058681595959401341425474975776059861446939891111410299181858708613305033770972958999610976469638187428355927853018704946622527075500944847447253776088621034962751720378760400285099288436227902634491553233705407081515923805647788181509454079057025230942448635553798873722515422371633579824627805996426576381275666327562338208754612931377641855149476768203557836538464468922386139943208272535922747377776621629265080150605681625538606380964087148062768003679060922115120637703998101886978254027898884592767706392107573143850534391444413980396130668873005244102400406589894956840397597004166850097919881781284811051539044804936006619464378383759922222995422998269456306989271054278189053029167685411205014998992897653158756955831297233454032294615438618876709397618289092039341763366354099779520660511980835177028927000705500897611736461155214236001638037780668585907969753564307332009037622547700443903185488077076470999284228594226475278702139424371847622893906788418307402316701905595460008654556426641742868161319011733357096495565780584300380903701686063408688368442536862981961064724950389473522545414173286638896603017222751519965768442911004009050298259044827510212284497837198740482240474575120359616355849133809015466082551812706800489695236862955193621082476894265735463892597654892266975783795729724337434811985555182590420049505357952483315809716340417873499262591006982258163339161884596899191756742482995202382063974101549504736388014390842472984544996422752617438612867973756270415122662795871703309046324369341634120739949723551165049040600175769186735475679061840423799055831636699094888321065708603117178003917105345247745887146152737027380861875096731267451255194501159905047848058805033071796215135235844528950328882629484)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766338759660096164526742285933258262064758082730502687,38874086708067257149193149253360740980499620575844002664962197121038854689,93547211812668008907802128018367041064503645678115,93547211812668008907802128018367041064503645219364,93547211812668008907802128018367113126497072458277,93547211812668008907802128018367041064503645350438,93547211812668008907802128018367041064503645547047,766338759169376328972715072341756230015194057613847081,93547211812668008907802128018367041064503641647658,34683752310534458976812,34093276356190658505261,34093528557769791253039,32322316867520503622192,31879811257309774588465,309522350517430316153350706,1393962082374237964788958751563930099526195,233349397223933578924960308,1393966072005891251923069479933494583634485,276876482852898336198142518,284125610047548080298371639,280504588657459513487665720,461828406966557793710746169,93547211611203566266208993435395162423912609360442,93547390322095374548722436910940532170810310011451,6277859095411388658749993998043086102000354050803894069820,20609305227072589123330794281413182,10304672444756324963756817030621759,51428123456267988094837711934941648067089030315232552237640256,691528878754138467503184884990361801271873,2838527303062728594598595597232724318580463332867776156545529963594169627127097922,46773717464511157989380076038689789189992381033027,3060848114398375689811851888449405101703419427706638163273823863895203133004065348,153552027870888401300793925,51428123456267988094832269411075215531943347614490770295073354,2060165571520929262704173263475,20771653682734361600920137994578548,93547211611202901652211103395310349749640549771893,3070244840157428127490381032057,421299187966802449156151959197261181214976212398818044749331704443,3783298311641271234289026443944,93547211611199578500903832177977333900158852573943,766338759660047163865905670798146608818168357537852395,2535609513289851905240608975853,183032133374179968782480995694703776138002782503133134878895175325212505396111498412108788,51428123596950308871897922710870554314151190234129741769452543]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1541102328126270134340912854524086232316744595866099018492727987908964041009006618894528392986631794188793414500467590872089010407054398378017691025562469389050385153899210482861992793098529907960650708205833219787862523639023496611725502173716602979485393389206699467056991130366128670360600120547825865431344659734940602522732990660513305283774163351790193933987591844296371335872142751560047070419687150557444956719134508152168802433170662544981894367689587993926680257368160420362436598118809827634067380258269538935130218628589417230364957906690392317729396569894439028782891515831907997139168833615141514519229608525463500364013613557487998639006711717259915653030830504085082337119977419802319596331815820280706132606224749017313907446755930389707742639834596484935509099988948383765264855809622150125261177146063133197355112156382147699418749081593365070894533343260889985135975754609924919317205447800979305799022606711173200368081329994538402651684932459053770230801472011848377493838059156834421384964594023246587049430275217969232039655788991438172358193755182430295900643044489045426008536960563837828041514993282813619097586995173280472348076508864224366343413637180353173294427079395207016403425900057736513218298295320597525569110582053616258146104147439939181590090225671915504063132931644429098080039386890735177925843570437714386191653013683643217498708640749784369226127527074360437425299810421752955904194752941414085111553662188273190491544438550505254152920855108182073400700603746356103136868715548673907171340301214897817191148486087724658353510785913186429298748819043631227262468018303855785528469715080984524424872940538483401760691385587945912352029963429065184091960391318251110824110912421849684090738320374196433119986031520259795182171856808333589609601983055617114213922577853701018550413071550665473231399960596504669638596875611000122775993079258540801280259367180028721359753277285512612703963356243365202429703596412111182300860415491444360635903928688145299512727370339000296257844172161837211794446897254894528260663812927330743451746163961853129574054559498347050851738796083417922613505824554165068581450486944559362253820248707365368790300135151377776593576913213130797188982148803868518708715640738370313798571147906495710150365864385899741025926357242227706132722180463116439875260468542938630896278857737714450392662294822687593876788823040944259616582929854093612629691881243151504349951987036407433300416559107180608877085025201010684156868377655827985776014863904373757361482254530094933107210490618876182381602793088342892364404245564252314492812418620509555827140926914126964125629187541809343964323918984675972992018150100788381375727258610488250650079209998498459500194390747227339083163266549634827571962463306984678624051116401389644763809622340643220581437716256474449534785290935035887032079426482908990042695589699709141215054331520247380830876612969172006502472189022630384730742888645733678191429537842487830131142436118181253249498482974134148)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419337354882761047473612326413248767109246179,3763488853161065929439658781924,24339961197672090489566135589186789,2466209908686827208890911337702,6277847120231455727070883936810864921764587937963964181742,766338757518968725817042594285987438310778313886838049,246086462539164348426458413053101247589608987823996416511578327684339776892198,309521760131561158234909991,1393962079453462041927931192189117281250614,1393962079453511560741232620348721813269823,1393962079453511560741232620348721813269824,309521760077517965122776386,309521760077478384851758404,280504588423245939216592198,11419337379476075306128189455367070442444303689,85080896313541645322899304354017488203,11330150738882840634184339367662796173532212561,2223439725034104964508586524866574151216426740503472535087448595609919267409571159,11419337378809757407551149502515905016529235289,112926832214428770854045736629201374476514434844459750418358665634670822781776708122758360188374789473,1393962083834640794192410809269819255041379,345595289227482953868589728294942418520816868178212251092876867502520521403749,11419337354882761047482075692630306503136980339,93547211905210854842677047554305443452447179222391,93547434945367166162848725119971071760448982494584,93547434923551875403590733136222739035060832841082,93547211834448739171252313170195550337413392444796,253907698650631608804507435111357590910,309521760077504773130825087,766338759927487320212754381993829521135218518738087296,5136291139279550628242538570978671971570151930540875644290670877486480,11419337390772809419136623216677738633637932435,93547434923587765451912878542442193077755265691073,2831169084378929800031360173101994722631277015154938756700055177748470438766095819,309521759915375186545487308,421300193063335587363941806394126069815280408303440325318751727101,1556451664237282299220620757015630525024668060354517347575466849674266883152189445930251759103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1917080561910663281522924458519831012098046968344296663787485039279811871907021921185006182013129893556910323096766158386673886536244360901308954450519031646873813340201002079901948389708034786100008971958868083721472963813871886326489928547375061013044573654537567818701062077532625582213259061623784753014403142828459799039706718816749086587789039479248569944980553420327175169002898066627789931250042200690787023580149730751359858193368356824289842885299586964191926673757087432201431815757973283882401596157481453541339973322962996497689625582566621242139308927580753152883518284607645979583346077384327896584903313761204560599560625556243549414396618002925952545008723761596605650022158483460848781998380830328252141093174885294303607777023718062657998434778221623471702800896733735262247513391348192220967024609421559714802733091944882718695612098895988261763658486349086587309104533576491082964375182299607424881127972532482472021892098776984410246801106308555644419849225751288158196313508068943134018900338229171379325224489794666321603484115127330520160477942169289234348785319009188626859330511077459582192533343915287495509460755551963084476166266284632719317190420103127437891090003558771754263804174809352433532621913921058018482129014855099775518619013495929701013024633361573859429774008440251691020691954715632900838163666215071569543823417121618015427728984603174459495743594848829428447694333729349390462757798491009302643937367683492131496588699101698975543896436970152952073041313383595851048545013587307794949636401212416050863472028655453544429851253410629353926541620268849928284162466800666484695653545665959343401665359563133910969346386319233034084757589155725042619951828775666043679174744011074284620178615489274604448892386508272612423545784922454720019531752969443222156822681479644355265321686910046164824944841890696263954934906043055184091239953953608113286510186196803116039336675610455128466378886357694757154246244389040734376368630147984660052334257318517419891869353541279502195526957784291058722133291147503493497299501982288812215225477927547860616657395347169034430379827786811551914820605197344704339594033609710122526370957602925581472763773798426315550676617911760599007305877848355388319110065805091417932147495720667192383527533396006040102179386665016778085705747057540158753430029759197140426966582395454744209223439187677022752740814336761194559965865615911407090134407588266568488739949537527272635547476740742319852093115439892871891854265120442157698193565984758802874451256867120228577010053701327985626664213819036771385475969762223561201276608027884508841818241815047603067571032022614332155061619491610100526150099036445908510888349955794353593485273994812465859917891637276618300275172966939129423994856737440214837609920951319551076348207091190506622989732885845254436091824355633133128775352644484828441618523765164213872372038071261380172707380040860034975349556292113273)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428246223551707441887427538345467494658543282545715644641100,307095643396065411756142413,51428246223551707441887427538345467494658543282545715645001586,2535602256193303477085852151669,421300193063335587363941806394126069716242786570614493767661793145,51428246223551707441887427538345467494658543282545714837860343,11419337386785125402068896655687836225078308856,3451291182177496054884226155770768706662085569567795121482980436226046,231612230528705586156179626634520074685679747543419324418284890403435502120959]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 824769849583415164579978971753034158652289246860075140615537318060560403058052292731012652914251852902622878237230466757751952181709919209905538494500783341301991651909150369623865003938183872263787498667976781245059127566471916885982356942758000577675555855842684472116481248945131087808257186455655357851099390602082995219243194716501229528835863790108614461216439209683119301175489773451048018058814579762345342158906206801291876662244851877680152491294377202488442871207612469179924932109373190414021239800126546089573819537155187741835676057606534896442912578699647978408916610532433994835835321910853136055461703666287660908782688306477540962032294175661056817872971962245360116626311052698398342455086335730283792706267907119597509270900758979911396760105263431152859743114204032609308466510937463905641935883696264361866971554504655743119329525193742342779333620049338780138686147980410682239391092707051916405120246845285480425582777007318565463007554051539393790488627147090017986778910192967558181809647460731766646163996148965717998937135307207958122007180571821604765828197779704481879757460576256221228769691242881580958492261361157699730937178087269600407262857922885434746948615584151266089452123701721532789704905087573182004965935673499418981464432582345405322696996848054729303090169731480983312890773664486338369240858176096766992059108258336372884176893713180692354594810134276884916935896648223083632953882894028482825921132039928049464886716551738298960282533963756324003349764093278174610667200637551771329467617517895383242349516142557109072721410444090998009856000863707118617834802888033033988760682467361077904764167609744800217217319613487369903333089568223477434572989621475889315753913163002598679656040914057169853299437723834413025011885596721971153230339740546645349148708475371773733103551725383413088825807117171721680112274351823276825593177602402133033174409992706704760577732799206318637376041243922458813676697926442246823994442203329218339337065308259430851398556024464317204797863999710917602386921005006727318818600234464599749072003342247440641548353008260379453870655432323947890337912199118937113057018676475770794715963299884559642038676127418173415032627678221544044279730039620675165089467731100572041606506526892030660558076752792895833754451331963875597926097159034538967702720436602841628244191866055457890104220992538013820860283688621973978184085447633823482430427892281456106378615195059174491015188922810947793204965306599644028843324923804383151995879816980768520686083143428509129609303058520210181954215674104559370822133714189613838083926884792028787868624121968289961868445012911291825019318637443001200583320533118031439102868697123855555262776914824222879854540454720680248079438150356686575002621550749157152947941367038512882817866500062319908707351493886996)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2466209907653701419187210596365,11419337382134855855865760885033636515797545059,304682366927719370751422565,11419337354882761047477239103872092654630482026,11419359170176359951746415865504524122796994729,6277859094680414919758802086716301812190203082480991088852,93547211807209533169466578328178829642201611972894,170161386652033940664976615514101789070,11419337386788370884724388683252820053785850256,93547211888877301230491809559388915574210466427282,11419359170177658501343322989983716985340178836,93547211888903224178295370860185739290502000030102,177065286580111523995185334681079926051210981528836896017941333351047582574254579476509082,93547211812675321041190785328913530752608523530651,766338759793878857646929892289668334759521720831062429,11419337379476318823789197361091706398968656287,6277847114750423157332870505577185060513940036615024488867,766338757518946947079160784473657551873697516333838838,93547434923587765451932686795243241773555093778935,9078987988928955043758132268167723798981367910583705922396189759803172235830027183813309650711039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 98246299118400148355021923358988264399696047702344145893713940764064814988053695782710390331991368682136465130545321593330767132523765861873937722315708922931386100871025212104446666237875056704673934040376615264623250399442223786078101464243489110992817599396699170160384402625372178230669802990161604707043876629965651347049771188950165778553884097147399783609699157084765696848864160410533969397814586887794417456702716106321852648781093895930418969277758385562815676432514684635099351153814526578766046520650968536248236590947659924932966229729942356024472485708623593007778571677139444203970752215216693509021889227879680938676459872360567064665809736934302385270126363545654429705869282555105304674001234699993187273378997713448465342817905911202515599514768057821846344064534918597678599417417156212666177528882635592407900157927708582767433456285357725886094139173188669834935798133903745931404899963111216618161211562954886246308498957051826149827893123151325419406180341927744143513856791109287472583308014794201331340030361260809794804840317341339958522537472060071772826801419959588393707849392924471254955164669061785032109571512510771264123616037584377322268823873446652315757714187414573420197963661617736632886788756251736985935074599423268288817243481713897667828958115046003333780840620417171530051958526843796547589568685263919290956074035281038938321300496976509343556061155587531681730874261058571885198312582627239364929140661800012328458135296349844250655906121051235721915618170623624377311205799827025275762781672545167278796359188961600387258796739316450292976822641659306440454551877142264737390734612679597312465624456504144362919487774039864197254909444281332272391340727038704682898635389896458381740621351542690733484151137629202252220830981372080596044751363588262277858640919658199856104636088618646626867290923762951401567599338323058069635726980267771221032857685559350059492232850320793698848351268339916121726588978753024585903403619917497573136108653672423868257297866202914236541616911679867748232222048720709896037043713504792542621224704952701749706730045285189026312989298731829768065863636975444517418573253620271708589856878929239584832560020521842922362162511934623808222527477093143832429482467960832503744558196772244505777176219053004748887458832979971020553831162645052984695739978060389691996261649432985999595168851835768345108898940473013292816947240696835940243022535197679741739730540498761600655747161247613799312989191364691705303636538686144911732424972561836819620564395440568351257002269893879517913242870603403992723639292974407820118599181534534730080197458530592503128386042071909238699594367059923289940186922516573680739015386329413775243490327662653444917317742977669143425123443733832011562182889107860161283173162146036449262074626269967094442208355847566442015144724124861759221382314968479270277366643448570815964972396836733290668233580796015724334813)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393962082374237967206958180918560239137565,93547211611199578500874119198444525375207216362365,93547434923551875565859940082413655025026921018238,11419337381471134383031066764910808656643896207,25680894418056071525295,766338757518946947079890971032477959076001501853627313,93547211611199578500874119198444543389605725844427,1393962083591182541008058977000765176689613,170161387008573970311152169362249233358,11419337386120511384368185918007088507137143807]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 863069520182349218588387213655289766981044231690837909047997554058110530777722227650272603321556135763642725330203021039999971892171523383975686186476457347066805619284740925835802607632723108212995650550599231123339659848512799442205690139893615292968864354198253663496012426139398034295385317208458788101230528830298314607891682742833068125982769397795734054878852277769065374730466725167796305587510381424614678912863179652809793066591343430862490458668219926403897367061413793067396976510808454146764096309312245361151223662609118263364973230487430716314056664861812272895938963733960689070367768156286640032509496564051060933200008059022153464614856685216690078072430997323029736715257711436540352815316850764861862603828479424804985031493793113429828951456355316143295751883784786030790110940774438202641212475357833093742796938399617857301468169124009871469637701652577473050945092451501970456227433097285932462197012833597362284212503254666786515734164256092108879378429140966057248347235219702781975488709574183201323602215075923892432857790393554795562968922188866339066634518312138291371022344702048366661013850021428225091739566504206672390335674772919982586490417523842538286623336512527616946278731116369348575762642971071617829850381173774792552280267356318985470369389215052485873883466291720823195081106888296596254781143475106804300079548901020856397387471963590892469798405884483377275248888705366336679356054407274705270026552829559701405186853411171483300173590483748862547591998209994729188820270082736619238933997869510258844603179016864253631867490291156699139602857553026715785089494852868371273678677854394467992491448013910284982023664132105324224797279048061908508919489868570818107038218197085991107983905014926445920565238078414652948985242519834924544169485663634510367180648220091837494436646779539654491917589506200838895881101596661520870857260996286140839915823122518804050896321693467462977400869212559229475183343443842582334255357072622192670065801461355004167155681273490288848957027730551570424511531194259414550737758292724052640626836312205585736350591638909708986652488438081205142953521177878726172156606646420338744980836802927651684089198026719730390909435479560970502170167204696087329986557311496061557184938306324339608501955592612029142031027289522944150631370948926388816897457764066092988691169328945859597319016862086917964216876708822082735386396076972248342415360784329373464817282019725242513671831849778319447435605990943522311236879346435904423779512436689370178511057662683456855421561902735175896076999096170379413821237682612092578120812618280700650640790435807182408885755430277392695933292987855894323804848795855580291089098339261115315654922288233007646423868911120878633495729677000039887707449250292176391747596550348386158203411773)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [170161386652033940665156763898589492242,11419364614691391040477384416042814823615870018,170161386652033940664976615514102445159,170161386652033940664976615514104673456,281713662087026933195388081,37487819466751490962611,37488324078818039477428,2535609513289851905240608978109,11419337378145143409658690680584246148677645577,170161386968959889054020000565477258610,170161386652039985442044962416253220212,28272909867433954863677823417901422087670919060946838035141331020818462107,93547211801765015298711754660849266982830936569335,8544983083300191876265781080373200096989693774000148592021072758370476261522726183656222840632831]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 638101612176461369524018512621920102036539653107262072764476172921593636705782998416585202564279161375376102035333775472905537855513500441475731342097456059784871832944362416393624921954826727053082328556504601409784442209368465856266419252379191840511725540696250204435733730892971675428963077143143446047623003291785655693134998929285075604691024364487049159733881263863724510538772508110998839920005328638596755915837485787364153787997788944588725404436123953466211413224089029109884186181043439244689062454093677812776675539523671454360219993634335022141740513728773785850691691301053959666654392454472367951876243053126695596575881743905386620724949415248349182603037800281172163799130285481300665196691440228777809802569226148197002858170370447436794218306560817241009725445527921747027169817179706112842250190300572122809776984963632251743530832432312225632974396461831408344003167704434325773042754743983757644791118699737999848269113171912258580249407337170264731531784663990965699377816129996210448398308215220868525305820403634416539539707112116804042676981048539763474567202991028810647627570626563265265412552868969201639989070397492077079699731928278917324549935032894591950115771695306198456709719542836864807013296042594670052959970287455400092189446346869384393068199221635416392865677063595075316078033174192922384791177664624595470211523608656501358857542238725903821489277329580996296708814012726534730957602558205235421887186233961876350483226483427097002667670518023883610222402671248552735687542328148245331261050685558420095640256280836629270965707541297357351517250702610303989864247048216918741939751443574577860589824072496673076262567367182399999260460404166822221572249062562285934161089943490441856385524326344105684840263165555253891838951290123370075043655515340210132226650599887884664480130113389108025753050404652171384145613196672147208186311849876297281357920720474790245682326570175353888190266627582981329294575653596797009551336881341717793558834399126410083327833304464597268137938339778808452195300347384505029224379039770206760625127553009651090733665881267194890482258758390072657321754981835095117719820711465171979067709197346170047114093122515617421359216134257204796884382803313416225310128609370941353915488991076405644537963454848210839249276532058570252685167546968723720688793248111138534452033872593498502207128205362360733573300257717933583606421575944393063704779278002190334969242737172352345969575718097927023764840943709395513071952798097824653909935603181018079691972136398713090032030697749121001841443033143747559503382196033867306105442112561074511316070389758235251731860369665907718034729811872582768372131630222832074001271611726117467220379185269338781977395171531258395624938069597015610308493290461814320380499948992082640242401068361769382890567674410754333733062419559721630481326145887651205561323198221795568015174879524763807516417820603394662263424234)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771653644047111897580153261012571]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 92 s19 13824 (Replay.Compact.unpack 92 13824 363621083087900215755806532379931118478309213853820317789746042244920860394811087853895024541972423224810777290856876327650706083044513946921310748886892918322977192960884357410038361206408508281721928782565646137052261911064604188682150347187455053384085939213381756327763351258319508781611063252448587317185322751061256777299835012060067659279690852421554077773898897280671360809379000728946059535896388532832496897278910145917228490404807200264975684812625098282539197980467260645017900155432359732186589)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728212881031774005986508298023512820651797647744574466610429952 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13915
  rw [show get s20 13915 = 116696714934482728212881031774005986508298023512820651797647744574466610429952 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728212881031774005986508298023512820651797647744574466610429952 : Nat).testBit i → i=152 ∨ i=157 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728212881031774005986508298023512820651797647744574466610429952 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728212881031774005986508298023512820651797647744574466610429952 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728212881031774005986508298023512820651797647744574466610429952 : Nat).testBit i.val → i.val=152 ∨ i.val=157 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
