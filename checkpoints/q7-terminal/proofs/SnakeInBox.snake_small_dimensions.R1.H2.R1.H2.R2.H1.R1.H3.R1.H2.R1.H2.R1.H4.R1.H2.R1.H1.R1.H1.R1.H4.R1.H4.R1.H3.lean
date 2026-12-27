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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 84122371432581) (leaf 110511187435657))) (.fork (leaf 7379454313395251101828) (.fork (leaf 1138699) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 112711552835717)))) (.fork (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 81605370651179753903570950)) (.fork (leaf 96217938927759) (leaf 1187857))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46731190509587) (leaf 46731190509573)) (.fork (leaf 99516071190675) (leaf 117110136283283))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (leaf 1237015) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 1253401) (leaf 119307817394325))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (leaf 85232590831888008332066826) (.fork (leaf 102815008776339) (leaf 120409073901723)))) (.fork (.fork (leaf 8043618171440365453450) (.fork (leaf 18143888187405) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014031999119))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 53328528777233)) (.fork (leaf 106113677910169) (leaf 123705863954585))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528088969251) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 55528088969221) (.fork (leaf 99517145063587) (leaf 99517413499043)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670))) (.fork (.fork (leaf 31338833174565) (leaf 31339370061863)) (.fork (leaf 57728185999399) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678565896) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 6862972516324592599178)))) (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 103915728511147) (.fork (leaf 130304007577771) (leaf 130303739125925)))) (.fork (.fork (leaf 130304007577765) (.fork (leaf 130304812916909) (leaf 130304812884133))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510351) (leaf 131403519221931))) (.fork (.fork (leaf 131403519221903) (leaf 105015105904807)) (.fork (leaf 131404458746027) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 62125695688749) (leaf 62125695688745)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337))) (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 132503030849709) (leaf 106114751783081))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524493969) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730988573316399126))) (.fork (leaf 1515577) (.fork (leaf 94300641436780481642561560) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 1531963))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 103916399583387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (leaf 9224218816401005428890) (.fork (leaf 1548349) (leaf 33539064438813)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 68723570745373))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 139101174472891) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 139100906021045) (.fork (leaf 106115557138605) (leaf 139101174472885))) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 1564735)))) (.fork (.fork (leaf 34638576148527) (.fork (leaf 69823216705591) (leaf 69823216705583))) (.fork (.fork (leaf 69823216672815) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 140200686117051))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 105015911243935) (.fork (leaf 140200551768223) (leaf 1581121)))) (.fork (.fork (leaf 106115691421873) (.fork (leaf 106115557105825) (leaf 7121298999747529801888))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))))) (.fork (.fork (.fork (leaf 9445602263833815416992) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 125908377215173)))) (.fork (.fork (leaf 8412670170696942895236) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453701) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 121510062301387) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 123709085556881))) (.fork (.fork (leaf 123709085524113) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906933904))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 119311307415701) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9002984002601856041108) (leaf 52232641372183)) (.fork (leaf 122610110881991) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 136903762043093) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930389)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 52232909840411))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 53332555816989) (.fork (leaf 51133398294557) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))) (.fork (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 140202833862815))) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690018385) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123709890961569)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606032564387) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229092))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 1892455))) (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 136904835670185)))) (.fork (.fork (leaf 8855486620552901755048) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 131407411765419))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507057856689) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896947) (leaf 8255332451))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483732661) (leaf 134706483601589))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 2039929))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696187) (leaf 67627683373115)))) (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023743073))) (.fork (leaf 70926889525345) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3162383) (leaf 3457297)) (.fork (leaf 3358995) (leaf 3211543)))) (.fork (.fork (leaf 3326231) (.fork (leaf 3326235) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3227943) (leaf 3326247))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553))) (.fork (leaf 3457321) (.fork (leaf 3244331) (leaf 3326251)))) (.fork (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3408175) (leaf 3440943))))) (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3359031))) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3473719)))) (.fork (.fork (leaf 3178809) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3211591))) (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3375445))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3539291) (leaf 3342687))))) (.fork (.fork (.fork (leaf 3375457) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3211631)))) (.fork (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3252619))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))) (.fork (leaf 67) (.fork (leaf 195) (leaf 1105931)))) (.fork (.fork (leaf 9664782352) (.fork (leaf 10470088732) (leaf 11275395112))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12214919222) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (leaf 1695751) (.fork (leaf 1105999) (leaf 1695879)))) (.fork (.fork (leaf 14228185172) (.fork (leaf 15033491552) (leaf 15301927012))) (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 10469212171) (leaf 10470121500))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695755))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203)))) (.fork (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 85771570872336) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 13892714512)))) (.fork (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 92369446043676)) (.fork (leaf 94568469331996) (leaf 95667980976156))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100066027552796) (.fork (leaf 102265050841116) (leaf 13892812828))) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476)))) (.fork (.fork (leaf 131951865233436) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 102265856147496))))) (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 138549740404776) (leaf 139649252048936)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 138550008840236))) (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 102266258800686)))) (.fork (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 102266795671606) (leaf 13893025846))) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 138550948364346))) (.fork (leaf 139650460008506) (.fork (leaf 14228774996) (leaf 15034081376)))) (.fork (.fork (leaf 15302516836) (.fork (leaf 16107823216) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨(m.sepC 10 (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.sepC 27 (by decide)),⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 27 0 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 0 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 55 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,43759341569,39464439810,43759407107,39464570884,43759538181,43759800326,151736094461960,327691245096969,362875617185802,327692318838795,362878838411276,433247582588941,59379802542096,340888606314513,393665164447762,94568470122515,367281180872724,376077273894933,55572729880,57720213529,62015180826,53959954459,57720410140,62015377437,62015639582,57718050847,62013018144,178140481753122,477242008440867,512426380529700,512428528144421,512430675628070,477242006474791,512426378563624,398961164933269543421546538,55572860971,58794086444,63089053741,55033827374,58794151983,63089119280,63089512497,63086891058,34536232497912903700532,178141555494965,486040249208886,521227842523191,486039173369912,521223545458745,21745864763,25503961149,29798928447,21206896705,56109797443,59867893829,64162861127,55570829385,208930563919946,490440443531339,208931637792844,490441517404237,486042931925070,490440978436175,244119231500368,525629111111761,512434432610386,239722258862163,244120305373268,525630184984661,521231599505494,552019000922199,525629646016600,552017925083225,31947657306,33021399131,31410196572,31409672285,31408623710,33021464671,31947067488,31945494625,33020809314,33019236451,26577834084,26576785509,66311589990,67385331815,65772556392,67385397353,66311000170,66310475883,66309427308,67384741997,67384217710,67383169135,60940718192,56645750897,302267762492004626020765810,274909317206131,274909316681844,257312835670133,556419732115574,547622564827255,547622564302968,547622563254393,556418656276602,538822175264891,538817880297596,279307900653693,279307900129406,279307899080831,560817778692224,547623101763713,547623101239426,560817241297027,560817240772740,279309511921797,274910926442630,279308972953735,270504289996936,560818852565129,556420268658826,556420268134539,556420267085964,560818315169933,560818314645646,560818313597071,552017925607568,552013630640273,379611858025047785011482771,33945864616760112255126,33946116849130403926169,218841106616742743149580450,27451673835331179581605,295005647204103767823323304,218841991844292096164040877,311907879299243541086212271,23909610725211147210928,4026765490,6174249139,10469216436,36780085430,38390698168,40538181818,44833149116,3490025662,4026896576,7248122050,11543089348,37853958342,38390829256,41612054730,45907022028,129757137703117,120959970414798,129756063437007,129756062912720,411265941475537,398071264547026,398071264022739,411265403556052,33650680682787769553109,394124871286943072905269462,33945864629959086248151,191337842970840,200133935993049,186939257491674,226526510551259,235322603573468,222127925072093,503637265715423,229719520423821942130184416,110874169569,26714110299565811962083,257527913381994995692802277,2079965361398734984301899256039,276870726549865660946780393,111947911402,110876397804,20203726429766389912307142815322354,295012141304800008190693619,114094936308,4209126706414113260082641113333,494455678061052546466844919,3644784427818549221701916823800,158197117715687752731464747466059223291,295012731600610359648588029,102822875390,1911606725867492890238977347840,2337464144601039569515252420865,301056917940763964056211718,26774038552060572170060962954809607,36750364204313750999306,19797493857452180194914308276293900,19797493857452180284986300823703823,84567363857,102284235027,233350577923612072974618900,110874038549,1709784646780773366659653855012440492937495,113021522200,83086161844304760700203810415336296731,113022505244,27747218134252147839262,37783417958417406103841,2535592580064073812629827588387,2466236504464184582819367489831,20771653705709708188292620749050156,67797605706495997883648211980384342320,664302963572076130396118206641637491347764,3070244840157428127491185905973,2535609513438380735319826698551,102283776312,680645826161727554313344698854611398824250,233350873089538246833541435,309522645683402684265075004,20771653687573164220604610439745854,83086648552810605844948581005076336960,696981374102704108421036125896660724355395,170161387157184808187556202357419348302,102823268687,111948763472,28883300220580992939598538756723025,301056475002715806500065619,309522645665357482517565780,37783526058004213338454,102286004568,37192671763905632932186,1393962083591499482674106430390532521005408,83493163368,111950074217,3783299521305122734857978089834,2535609505025620494823520702827,20771653668229170118764887961440620,2535534548968130914852006564205,284130628156466261864092014,159526589476767630189809071028414845295,2535534550886862543085429068144,2535534550886916610467797373297,114095001970,102820712820,102820974966,284125610047548079492993400,309522645665377284733538681,34536232493505190302075,114094805374,309522645593277903078920577,24339961175909654795021939850645891,3793203039553154298817187156356,696982703330798953933988280747377105998216,309521759789234812412006796,2188934312281596008046024069519,30830530399284500837764638853992848,99062550930,301058836456188620449812884,70456386216624323759461067773664432536,2535602259293131199580342620569,115170382234,461828554846790351815905693,24177890131257704209623073411109280,30830530399284500837729454481379745,30830520495764186554687255288385954,20771683422311589903897313771753900,2535605886513257809660708524464,70452816175774495827795735522111001011,479958604479581744309408182,70457359891139638563532955323616924089,696982703006230821012279327862065770959290,24015403004544226530929624579445180,2535602258554594675168554422722,25475914766627096899847914417197507,84567101893,664304292800062000911049284948660000199111,25151445798269497118827035401425353,2416735828444972180940004954570,2535607095586705494845100036555,114097164748,29856974740725743986936139279012302,115168154063,11419370059213399634654464017845527144412516848,51428123608940470534776744851507433100604736586674305115558399]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 89516589384489062875719939040980021299282472037448601954415275294979267268724456119480901605862453450888579221159793097832405086158938476217496018334893849209067969673158484357200256818796974242016765339863618145051511850853396812593619225896211314334081323835896460004869858328915344030195420804333789848273022924704566158511595097713851983335970987528227588224368827890447828314381054765341815109475005693509971981606442288306104258149335848457088135587151662555412726251639879816956616231244757618767906334597702519795376281928112036531852577032091272568272090157344919995764591047616798962196641319934630756688183825652411259932824187442674806668147183936471062388426416134829706259819331150440037283428675894566466663088399486545797039732803541518271424795585020772431298396958281389637636027051924869937973877462720771468713949189884051385727230802523466601164872289076972758546367967260473761289669555319360139106645006376267396848096347301274304824229690175519886853784320968048387446554718166647550788504237728441299714675532892272609967354065394689644308932453274288816312474997994817157816576944874166499953101731128057243582869991126222489333331626053580780077556220072563364981795345955240050669738764038935816128643347365497929760103174471863963220018144060032259595304948952928422340589186993117549884342814687731925341203417244916803008614928035729206032408705867873710819693969003493272135571271691146730549088334407983087665021422872229219897457401163341236104790995396440522974653442307713242631284544595677490804622092406540709451041330367706279974553757328577439114945666108561457040306720022832466469034827214854045946458082329235506914004128563064147970629034795763976629899629451211270241098822916683785123030721000456964665993418144927340450715370269164115921967041705709774017553851831058482833624803705123989574006264206654939354375183806606434449580205360792630600640911366115871815858678163710819107645037243875438371467078149519484431037770049556762330169084650362571178612362696337809799913292377882360624302232971705665467520148052788204583447588922364289240722188455785080875602692743173204054306424807939559503049867594862722477637987709000802971564329829930729618632137593024576165601142930467218004492430215448585819172482500038276569345180623097048009345254178326772066718071658654461763875059294335964267549398414672188562145140383366453663451525278196619941669902563139734328799037854515444543622566850221971414918436653493938173857629683997814939414733486020535010331653902094331898280625071607643464858953747035299161704285863622966423391561242953843302698053501738023122245129150094669966497875171058909607118352012135730960520463374665247762913726103322767861271415377050564303303052468093630580818503561793356234489385895521831336389560047325926861372786767170696786256384405580630236565810129567044981630732246275937837699447296651921335224212214797796555526046956350516995613278648980569556326779886111547135727956189094753424152586514961558806254494271378342739238392723605480770617003351285966232122296618880669327630104740884320590370581325163468989656614835600460486799956289513837384561429196037499793603799531414300215214125521834428093829230066989961030030678058084551071699533399904110392150901861579375060208009669926751717058969570844885726885861234990717654761582991748164345360493887776722109982418184909090128170857670746653558330119786748709484924480114020517231830098105438231937055652021367943266835833668822980308332647395857660140913781204904571077281084059094981394055338742520411342593089080817412722587094188742643400446126407373844356145060776111722139433848896345848597949983534024750686399351949053019378419912452826874307276754478256714642651587168522552985170946979307936305514962121468495177565438683855317764269071126961382867125129620541592758141937637277267735147292647807738355228461128171362466064986574018480423224545536853292159169475226452674538889852057486209274176337374597975479167642576720970646530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535602259293131190784249074180,227305210955793596409877148,276871759909884336914338462,268405146651490075718423202,116242879139,25475914766626949163759140548285092,2535534551182082530045391049386,2535602251470738844641315820203,2416692306967892101700038824620,3763492480676610742045980365597,170161711725250023999448101722733056809,4129898543899848922489097163563,3783299521305122776637540635438,3773352469772257303688145933132,460609887939227939716797291,3119720129029576518539797730175,24015403004544226548948421135438723,85080734083956028483959120700346536837,170161386790696523396925240979734958986,20771653708129330714985940565136267,36749283285420354081680,3763492480381408725488492254099,3763492480381300654490599134100,111947453333,113021064086,114094019479,109799773081,461828554846790343225611162,309522350535497504375313307,37339633152170875229085,309522645737434884140307365,4209129124560900398920001328039,3793181271361012626553895588776,295005647150034184015811497,23041728506159402222755220095013802,2535607095586795566837647446955,309522350535497500080346028,25475944477188039748974511996179373,766338759124834723619203719620025378263001812963627952,111949288369,3070233959382329738058779628466,3466348180898822679940456747957,3783299521305122770042350179254,70456386216624325530816945786311742394,29856974723800339718409370964759483,37192743583977506771901,37192743713720954688448,275668146031837441188991938,696981374102783361978372380764608531010500,36749391385007697302471,33649779844097590301641,35420667275173707649995,26861378024972473799629,696982702356688631741398027796764844823502,83086161844304760257265753474571834321,33059484033738884518867,253897639031031344501672564474706105300,257528946796050265823351769,3773371812585659403318149387226,2476113429001218344082526770139,3793203041324257920268679123932,23909772878986988360669,32321614270791040504799,3763492480381300700669818606560,37191554706249824998370,34240472037204135482340,3763492480676610709047746139109,37486702611429177889767,27451565702741574980585,459410703171527897864082411,270826835159379685299524589,1911609144309572045044376441838,244598398151462392337370587051221881841,11419337379476318625705492743444825539157890034,93547211834448739171252313170195550335214637356019,766340586893992893533438285476005739579954446432244724,766338759615445684104128843152290610225645860543796213,766338759615364013012997828458769718060344585472185334,766340586893987445692172676001092256411559061114098679,766338759615527368489973704847408432150113984090772472,11419337390773377386024229349538357138453369849,93547211812668008907802128018367041062304890426362,93547211829011532865790498938149344513027939177467,766340586893905770612384326279073397014187620357149692,766338758901740166660017887929626733335597017280812029,93547211807223490469070512017877728093080826090494,93547211720097246913167969770327136648519791875071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 183899168464131210201018752803301920124163011059174499342310287701204390157328643127466710668256978301253493442608037538666250309172216119150060951838572315746223793808701403739022165090438895724936851632411397993256302883482028770282016548041802391626498547175089053729526348327886401057273621369870989741652009265514105224050276000527721342287007067174152998510006560526276707778984618354296192141595797888976982270839796415161893706976429796865132863678289722719549150336616829815409541297419796759657817574020218899315256875998468374418412578182422218303978832502864822093441018373790180825848169882288912015055206577966680619993665645606600167772774159131034179371294793146331989122684856182297596475016522026935064699533636834417594214097513775868986211258434387009845941325202676728680599034825557231440359747951762110117282177198895617692154123505768268966116986254837486305126344835422171189944240369401992614325501197495469208017827911728387041675220949468576605724137643336250830039545412359236440370920417806909375033000262595678923903456079328095482828440644859318121492719127502638960212989590202670027441789368095186161234490091408673053053442485881912047716385589256497458536792822537904614417108078142863415791284215170063899271233750243991453297492083190257578106681315871353015533423556881834290333233216538188860485329342853271755581972582101330092788681070155097767552207056556889545462973682770241906534762037157497959033156220213221298813239935109093297004319442668479342130047662240247211713472138486107176143552428996010380460400350387303464910211029986961910342224369027209782193835104072505829138275692095994992171516615633316178995348101789315206421283401710088839057990581464245402107567914658104281968156545068046251916675706518857181519213376175467395321024682473093311326322576938154411070371092851610733772215693010685724668025378758772720966977069562530557679519698078840465136795139893843497456332285526880658241468937858616248771219597953396133014809596643832424116584632017505933244569342978828751886063926395291534602133673612613899327975746241830229149070634877778480903642465182329257153331161780489650899474167903291477662700477703143021046133231650257626079997768811904809110470522899333350155523986694967027538043311960255636282246517440634092703777540079929464297414745110242553229756375732900674222820168083243760482078836203442137608992425470988598752331811633594939279493558170605818829825404227263557058189959560165557752334945374442582634091104048516142992344649697958773682750545184169976421918463292418379886475307790145208017061455735559778693830270111219723378618953875286071082796282650801232696264931298814760834595133255846117320611675314024627281004825225075124119057343806222427617034301412473513938121926338718028866511619422165910178989015420278559372218819661966886336399504706109432866757987688793002957295316129541536506380751016989427911981742014031074593691233452437793698468426973691165947389425591974165427308218815111872721951391776293688323253868798407789809005143706763630921445492628364547020257128881597332663030598897505341571272694438855197564455132910969796131835911800491587622898084445071385931232199328)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [766338759793857079574960144660358480790535977566409728,766338759793895212468595678086641576267790185392182273,93547211812670003804481104782063258818152377816067,3763492480381408751883483223045,3644650234838908650420291539975,30108185147923100734472,32174472685761461818377,34535655966782998516746,33945288098829181195275,33945288098829449794572,34535439789602838221837,34535655966783267247118,27451890065298370401295,34535655962384952005648,29517817253581004346385,25385530408289024742418,30107896891158669956115,31436639013189729227796,442485446296811935570007063,336094069753274360757031961,355439244338615427194229786,253902021312832249476518941,3763491271455481050856539722782,3109856503562975099229216085023,10385831787687244639828752843969574,493257378863210619048629288,4278468278593876283036271449129,4090253029095270880087980479531,113023030316,104430277677,475112864947218479671546927,93547211834448739171252313170195622399406550848567,93547211834448739171252313170195550335214633194552,93547211834448739171252313170195550335214637454393,93547211834448739171252313170195550335214637519930,93547211834448739171252313170195766514594626704443,766338759347858525775094805101303501722656082918249533,766339856143141547015426562203492071076685119796155455,30255578934535570723906,34682797512225863111747,4863953572553266246,34683229879785960838215,766338757518946947080377778575944984400748597843792971,24795342688717003560016,766338758366435154986301448485232015916068379453690965,6277859094679968844962475304361786638328579888362956624982,4576066273292424280,34240472021809630516314,93547211834439433682796375076526026778918997759067,20447046011897116604632826269275229,220051213280179667255104606,30831778316589461103425851427263585,504140958497269177328211042,37192960029468036306020,3070293205454462146271476520037,6277847116577389434207194275991409232179509830927000573031,302259940045597691345867882,26861594155954623845484,3070244848421623515705372251246,27156778182317086839922,63810651965122397204138449283530167416,1049896470536797712518548264060,766338757518946947080215519299115771037357019833439360,26714110365535969744002,2337456890013122228009368130692,264782796933714012697236614,295012731564508993519981704,268409573888093128766493833,93547211812675321040982798103981600829549519770763,85080896313483610685307660606423372940,411048357058066173695497358,421299188604413395126853218787755175429433668668836900017587557522,208709403989753979929430320979849417875,218840368692951995351569557,257527913490109977001727127,2535573237251068093547833758872,24339961177118137820708011818652828,3763492480381300674281539540127,29856974723800044570495395517994144,244588337076039802588686110220977738913,93547211850792927986627491791734350776835379074211,37783490024808610927781,10527193230013262786184300732979335599344456872,3109858921414632362678089487531,766338759303262477236555767301320906044300572166919341,307100217558019175858738352,309522645467177112707241137,766338757518974170334913359014382237629161383198332087,36455018197933184128185,35126023839124121130172,32764840562511371801790,3109856503562993133419739550912,3783299521305176813237878625473,28042438110221288936643,27156489916752268072133,227305653569584767202825415,2476166622032429292946103637193,14929656121781454110424799922885836,3763492480381156550297638573261,67797605706495997293460516603259196623,285334978570979689565918417,461828554846816746537981139,290175256083412164899935445,304684728399169200084915416,29856964820279730287453196325000410,24339961175909212001093382643946715,301058541308287839143498973,28883300220580402643788181124977886,2535602256193645803445099730144,766340586893905770612627715194317217059274987372582113,6277847120962875704225177070826581435361080845572883289320,220049884916230249637975274,93547211888909203108038839613371835272018981491951,766338757518946947079404193200781541064443697803695344,309521760167550372834743538,304682366206947704148235508,766338759927683342130799217371861605432975473489679610,20040902584573217726409714872489215,85080571794990405781694210867874370820,2535592580064145890017490769157,93547211812675321040982798103981600829549519770886,51428123596964925806358579938300858488476066201676112126809354,93547211872570334287662192093207101878414830933260,309521759789204022328333582,222466703393909317098968336,93547211829003555793984442802017785549200734491921,2535534551182010465858578978066,304676020545159103629890836,74445774203715787254945616538280203541,766340952269434894029464414808736851924330678900790555,2535609505025548430636439999772,11419337368175933461080074434854386797914559773,30831778246471320627713809648096545,374785156793719442013099299,11419337390111116147645795006855631489462375720,3070240004454149668973682398505,51428221703619035930186447478665389583800401269572172407149866,308304569143664240955299117,3525804365175551058874964514096,93547211899779629657548073370653896280887961785653,80808416566,6277847120962875644336809720737196781680053744641958417719,30830500685095894941901854964880696,309521760167585557207356729,766338759927661550766306152715311236078342827178923324,309513494747086293048268093,577178715886279451109385750502753301632319,19797493857452180447155474391045443,276872497851704879334331817,1842262738935684133750389151146,224885588248971685199582641,6277862087833493203404516595274538123503580647729254667773,85080896402679367025142574303210149374,309522645683402684265076223]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1873459725228222267480973317542950346062818842521411760121763737139170830492062870378599884137075690094633126798700062807286785612070035703735158344968175528275274007153564198371161635798531875545632233781732148125458176255644422821070608354522851705518980906537576152894993944227945858476109699429537265494566648777324707282451786937497408545382727824166264875543236130251300708740262063947497107771807416708506723743088725393892879938413493974676953430363479536881935748998842194471929857220721809742226450048947252423799544892605377797517983244817151029154936815579992641799609307007501873624132119675629191106224476162749016880213261514665289234001400330010457825903282372568019214727296484110194932841465874642335228405431405677706504929772337873575831224539213701559940618300579206984352844629977820555857438001290200754960298859782649727792615166190606180075706235530408117366497855686482126442615151097933942242266701826111778511399898463130314627618878522450812684069052160678429440605952426104062706092092752174487062061454426153702635049217907947225431182128108757649298616172689892186367261760989391174624221717670308142066071711942080330429178145481776942815237052288480958758217558464513265611875267698181719454928020061140646346914278362802049156212039140727829398639210189403376154601617901478547635955500164404386336552051843022653542949068356529515333019270356978566903088597034403618125266818371053460435111009127534415097344966543658775663632970520332453964381788539098550685157662298827952119686384687800905800506750971840821856092853949930807879436197030393169512658532143825177208250164987522749384468609663407175561998825393276124242455221815611729735636173777948602493308796211797472094226811297412551973743951254358189144085897278965831038667597003699440695296281595192938262519448178593836725016553637778640374918583442361105418091738772108811344290731419762558386049918899407043191355301701029186596224577237391664223184218851536825523047267413947029908548735048024699104174899370983186334942269769263373066361910923090590610473214830871146855841586316335975641589137220796691275636229812968247495588775374329076491637594373446503454589337547500125290884035112877326663342641194697926804899128956316912480462241377766689773476185217768011274429190375158889278483550340649715809763860557745147093346864860782968823254138442053830906239381390150574850784010909716040022972860989324445781929770705442267316312974472107583582149962649283993798800341831805362528836166257271928085040658214328568490850101111426643749775339895138172212936960007318369355461857100799949072028377732626014690185876294696679159699683093899378198197489556339851769016033988937743794052287013641315420659024838119200323967346736915159966157867390315505391472650556136516511378240510993305072695734771587471913248065723776797358788732279424267687430436492415912214878862457416744300183579618758334665579648114459501639348419110838187492690000675377027733589890714916422287939357389121776218917346273671281804550910977358564479765106168975471314578133584878841096659059163332844473467557443207838506602367966972434135004914060201032068096925356173462963821706068504952984347315210706454589076292410024199906915773223241003740261884463893014989489824095963064997458664303984645942942818698368705197885809067845022681003262100190303758299858423977740939562153343662360694240172621156856642639544792718166556596387667311637312043757431693992744595325778089293905471853685047682133822849459307200923010)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696981374102783336583550101968689448752706,32617194543530491057828,282917126913740430216599222,766340586893905770612059599738190038357481406138717888,6277859095046013380078386006448103421135477717195123627715,93547211611199578500903832177829777961967684556490,2535609513438380704522493204173,3070244839271966386558696986321,93547211899800232691482739566683905290322307126998,11419337388778967375938019139590266128582252252,2535607095438789189509510108894,93547211888898569284052752035063331685433061086944,6277847120962875617092951988943007067858215844931292042979,2535573241236033231804097664740,362686601186334227162306278,93547211829001561951990765428208429838610313975528,766338759437066934469953114468329714703382231531067117,309522350373304133230171886,285334093019179959473772273,766340586893987445692416064916336076456646428129531634,26714002272539253151476,374785747035484401603122937,3070244839714688224533295077114,295005647204103770776639227,270826097397764715659138815,36749301299813494134529,67797524626382444011397843746247808775,34387757689040325973770,288967806633961536579770123,421299188604404414564711847551980742769425319762367340333169317644,2416692306082340262380816701197,2535602259293131190783443769102,256319135028193776497268496,33059375901157869917970,270830671523630291931272979,27894846130026611873557,3109856503120181183866148919065,10304702158946406833337084407158560,24339961188000683932649102191531809,253907698650631610280138872415893886756,37192869922289237235499,33797822254624552359725,276871759909884328860096302,268405146651490043774342959,362693684952237913229596465,37191897052389272590131,1911606725867474862646596966197,227305210955813386277001014,37192960029470452225848,78432889818080562102233055728447395642,51428123579000511628230957309406457392880798286353351435228987,766338759303267923749972327340751023529851536401438524,26861720371111921391421,35421856282648058959678,11419337354882761047473612326395236568426747713,309522645467177113512548162,766338757518946947079404193200781541064459091506763587,459410703171512495842432836,1393962081076163750155251664280722778298181,93547211872557040303892804544909200816450182518603,499298908349725261288806220,93547211888898569284052752033587538109742356567885,2951402603913293970901254084430,20771693325836184570245129604601679,3525793483957514632296224036688,93547479525073512000134899465300438653094738040657,6277847120229849920964107500834941540480472098366835955538,1109328479248702872074074789715,8600633083084024112648552952436564,51428123573018220943315938572006843155228683759144718762710869,29856964834787577992600490628912982,6277847120229849920962778191541139020074019563194144397145,85080896363065285472934564519535351642,70456386216586847059251190246918002523,128617809089700860333219428829049656055407378110304,124232813523199499542396869181042300533244967458657,1017711554404873293105251045721857102048736365873600354,37045548195469024040804,37339633152170874705767,766340221518605308303377641610897599154551835069290347,19797493857452180447151076344534895,226095842306254599969642352,93547390322061478991441008730360707228449431656305,2228535088418015971499210839923,3109858921414614328486222698356,309521759915375181981063029,93547211611203566266209015197830838955909130786680,461847149182795861154797434,229719520423795541232424827,696982703574088819461061451322750323267456,281713808976377404467910530,51428123519128269776510442063399254592152597027696099645921155,20771415959559421422528390821877636,2139382856949714265776266057606,3070244840157428127491186431879,307104350925728376260302729,374784418923954293264586636,430393531643407235837728654,305894244640800547561445264,51428123584992669456444706570476269282491736704581689970300818,2337464144601003531920529037203,6277847120231054313670603233459635339811490206383943653272,374785747035486605189781402,461828554846755158048348060,2535534550739288608085522749341,691528875508913310793031386910261880493985,10385851611655196043942966307624866,1842265156787323341012868405155,2505823989943959364494886541221,11419337368175933441271823109581256694236911528,24421288964529243791253746905585584,3773388737547332177506926925745,3763488852275622205095306237874,1101550599175946048341196394358428996023211274939144117,3763488851832612035582506211255,309522350535400735809116091,3763488851832612105955277445053,379621450331966117467985854,24502408684908899866776931010025408,309522645737445878182713282,305885389230764286928852932,270826097595949486737201094,309522645737434879845341127,307100808070002313457342409,290175847604243400470599626,20203696714369596246749858442811341,20771653705707346338470061759666127,116070898748993955215153105,309522645665377289028507608,2535609513290770771524779251673,309521760077484977357625306,84416120086088964778120943507185506268,6277859094679968861296029646733578616030696307188875532254,33650122190237037893600,85080896313483610685433767993596614625,10385851605610567035968202602878947,11419337378145143409658692156359809646338381798,25151445730569651220407800007071719,275661800874408003436156905,309522350085040771729627115,766340221607835534949479609846653697662852405574899693,51428221703621958665852166902134319255037214473752555776251891,766340952447862637679229393916854755099464546982434807,1911606725424771032469948110840,3080149578991026780494838077433,1355849129268388284694505273270934632011775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1402759441897567334344017379034976152461787398935928005824841292512114845177305512882449452124874441572015745307288641390531949017389635177210259645175312473528137745329262974584933651450669406694702730768497858586528983888944722357422218707650101841630449275522909388128381932392232020755735922913071720054155393690597713585167429209351512469939558216820358340654066239571779418721726262784393598111158869421536294034267738051183176141124486844196900378365263857835570725699316088101207019710738484532112928061577791803972790877875435778907716365645356429651385609714968850421007937725739884814476537436699468915295918663203011355458965994673959905048993486436544204556323604308353686604133827025581808705470059964548488689086548353843130443019776238054032374664136180293462785973603957093594539722193459552174331318399364883305716728170326976776037012538153607896499016104901245371079320927272123727805270431123776314798067079301462025971725404007227648389428160720626462189682008942501226863571339980849521258582351398909478827955210013524464472743394208867550463407191973843321069041667727299271710413383281427827297033503610534566362525904278458601998308304602740759376349291609287725609710426719366854305110290407191571798400431667960971515375972702556511806396076086773494927332119182296482328398053733537297208181749309359580352248350052720250951518978399668656306888147049612943544771903069596033072808252298612597176097927931614489004913607807842584656515778939938630375662153121367847426029760957245286689061318139178311487912910212555267507314926407276280246450621636783356406804946771230656843024179780933069933178270460906759767276028666089503642509896422701673027931711603900914860687267714308535606723068866019858459081642927852525188504367066965717362363983144109064770158172378338776700512336380599920762108227445392544917247756990783008415957597958499596506408191421647596496285804741366062907956201846571325229676268690697208564416765427164884610212651363720472235928552109441536160823124089002099613650456905205621560870362219912975287826913691026325390639503343084710423480917558824437126362644937590690282302321325058885211730990636804153355087378261106277111070380273286332217506195664102671516246589571399030896755391419273038492852993352643123342887723212685001841811304495315068733989088608248044901552788167724455411480572435577309123894036347767905499699275942033406909293359349380217172781264889458720751185864692898979950575693449575186317182760128666327670695219159950632021272114456913331339836261340275900691690809136868727640741886720489231118245637813917363277260289799580808451629124614744978350291734239451743976284522684386056465986711724884178686752997515363425516450975896636036524569760608411540711305708962606181578361594889162206244367619861996577803427751073306245347551361995534636808787663896094095080267595176848923021090231818906894976752120501627543722451449762352307765344833923875642740860853124072810437833148148545618436490340495720787318896909429430626008158563845955155584732860348866002709367109903960270780537992284927142188820969574407988847108606217007153957629351928294696640885942264494237939919669940000736127699251688082009010165447593734469461955937732955008928759986266948969335103490643277264871504315803716539228193513864192333382724666940199928925284317044056304835973478552844899412878586926817489049906901574032557266262798881793095412623406871233678933435186129908371315845536566772499382)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [274510732585297806310147881850239227905,2535602259293131206179828701186,766340221518518196017283572566192084455706168734652478,2535573237251068093547028453439,276871759909884336914470979,1257898212318245725861173303385,2535602251470738844647222155354,233350430349677100989061211,6277865081356719887456739131020263307274214844396617275519,41966069071429429775006778381516806875474234944103909457581591274237303118,6277865080991121454359742374354354393456942449474201131400,3763492480380958365525756189065,1393962079453462041929554505665404962445706,4169522304385912375243768633740,1393962083347793625764238751762814922332569,1911609144309518004047871515035,6277847120231277342900660022631112358650191565632168991140,2535534551182082523448321284542,2535602259293131190792571591126,11419337354883166705592175264659435639045200383]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16191662544770244215525505464634810233380711012647584321138202952728670456953808002560117907629625257552031105865639611103928652138911891822174226426040665648643950562988436840293536796019020447245281946664784745487077011831645630624875352618978000126566065275075265658747084028924273366845416664443217133685782548238152220251791376537709470612587577759164840535007981780504051171188659375866299349945784842845604736676166643355022239658539786696471939043121600665295705926100918856414975934187713726487527198435374133105022772398151630336428825571852158725579534327777578556847336977594420608907928827364234385904626556953448369922759809851098745866359618608575576262954174519953290023016041421015759692331483440995924376770578826843160355020573617777275882366551679376369491616706462207386010862140759623777081952671025992046425200488747306861252468471424439288258613109563015883188583352433285178089792550314168935218959258948731911924644940862053360557445076825601598138367275615004329476530666561518104344141782021409611923513903264703048970655117334350728809838455059551987261693308731431660058359652847719633514411150254628489310456966927152479982022611518071206580223476591988019906981544686854503054365834416940121722871638275594352090765468482859070644755554401855572936459670245890225177983012803566412706739823874945535009345100398852296529019099545099342689245999838383699006145776612093685461425751670908198708958379648690204553051226128632118208401395711559622777517890067378885978595653489793561172982592500724380936993567984940312119396267510224213811163670901885349985540279906055792488531420648518635285698498980992178578848534778305728566955997506527848700584949679363166095267270657699539147216174265508268792309188977146002512566163386142343836581439466786840048115918644314139924895503518854746137529974123036108124576217161329969782012915859977345038838164581200676782041425901901744731425967534547362597116929062032574486574853763819890138865748221370478930329610292232696041637728735041363628570554548248460646755925013539220565435275236633729980148883556823714965459009679806440337651793677951729465141677636907806328431942197939249673830476984488123066149967623725375899061540969168433275049048982352688415069580338965086116209593475307940373163164657786555170512708092629783435793762444545405022749801073764386664392719321116182522300520855259397084508628003215885067773933677073097635464167325601362667369115126780530946363160783231907196519782672432106009317252901309300825335061030330906988266596995884135704818447376181620427419697624974126438903680411258741821973648429238057438563313066047619197149920287588809172460753704897593961249603345160559897504510018899321484518307203193017872757062020160852278764131304946484646635456821461942916071350273438517435903895721894560289697670141832369596565548047474352105389457657210085853778509462759015302499156456)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6277865082452846115454916319673026931811427109138566683197,6277847120962875638892291850002181366266060025733667035820,224886916450593578097121967,696982702600533162111968560114199327709876,220051213172135061398166199,253902021709162212166834873,307093872184388361979370172,29856974723799454220641849069542078,3644650234838854613822638234304,3109815400085126236027799640774,24015403058946036131662312263228103,3451282942801898360604236971937572457024187884633024853705670367845066,34683914569881133914827,10029417158183895636044102106446194637564693581756880853710,3783299521305122741461758974672,766340221518501875756356993369428339898418736662780626,85080896402679366139698865363563616979,3525783811222792113366019250905,3451282952243983575501083244327133839094620782556998213617438689729244,10705348713202665995517692882325473695231777504,30107896902154591836897,1176403601040311045935591463317348080936491272393333477,1221300931339116383582808661378392296597516561800370918,421299187353747358472196895988473200320326972359225444200597297895,6277847101595213390472485065288449634703187550742284311272,318456518312486970566190278683165859304410563089009431694627847508308785306345,421299187353747358472196895988473200439183724716989613133256661738,2519867473481634424792928246485822405253723340084786964976299220347519279667747563,307601009946488577245230498838601367883272152825917614716178960420352183966445,1897362868368090918528532586967159640262353322417373900326844229199187528738183919,19797493857452180357076884233919221,56377825827973983312630,295006385145924310243318538,290168910709783553533025036,19797543379889602768805378557418255,295005647258153567938288441,19797543379889455050746396897712956,3367337155829698736953710189374,28272909867433151370069909274112593567941579223617244987285461230078270271,24015492194255642137883793501068096,227304768017763045266856769,461842574390338143584492355,766338759793682851680188903910513258514166993734212421,162181069700058930071718311685028387665,766338759793682851680188903910513258514166993732377427,3451282942801898360604236971937586415784382815822401749418478508645205,274490611761449387114373338842778409826,31879288760580645821284,11419337388781563633307220707405191856131971944,307601009946488577245230498838601367883269494288796404051531983819271580097387,11419359170177008988853732719210296413092879212,309522645611279106643565421,3763492480381300654490329717614,19797543379889602768825169766718319,144901268014102835470890397018098178928,421300393930588142295567488548226016962838234617243290831086099313,2535602251470738818253036755827,2535609513290428392381191330678,29856974723800044570495393638947703,309521760167576760308505464,20771713132870466807761855505537937,20447085566742779805429023159229330,15543196575152778316885485256448145044250782720538674646079896607574072745291457698707,29856945013239101721368796059966356,696981374102783361978372254567058719939478,20771653691198022821730477071801240,6277847101595436403383611291869775219090182270317727194009,127330170300674769062027808544473406749813942488602487110740368749770396526046257455766457,93547211845321157777804137932758517213119797566395,2248670961509874850176664857702510758206404,766338759436870924515771468229760389012529318949166024,93547211845321157777804134303914788832570898258892,11419337383462055392798356238450998829137042381,301050276356226713811819470,301051014244010657773132751,307093872184388356607843280,92811063652820014647191202758181568354422818249683,307093872184388356607843284,84416120086088964778571294673829010389,11419337383462055392798356238450998829137042390,3451291181574575388520956792155953148706121958605490695084447339125746,6277679480510524787697575423105551216511903656094125530111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 114805096761568055059386701354935279876824056527586159859968394772135163647143276382752787323937728389688906846735753362220878793496645539745886413565455402132103633116579795553609538951525508440153871182126820622699209015132329873495056044466427464732618511281865924424576988322527415193032022975282068447886061720617415662180323183600337448162835337863878667070095506881633274031571379509780450442828720656301846441551284053364323634022226727881416162498191379589533680305400148204505720427266900504494733849473160443266524005365678458380637830157680625870411150968192519466775070963791231264072044888833735172220005086449372766598722451162311021904118273429229640838254247890606463952022763997315680231289267404704813425098447273898675783641516190061097097659710121538954937342220147551296122575642337777268826325944689826499101284030831348613060906221784100174011938055828179483007265885545172230561786435391293729012851760217946258979779044895091355668525135317036012144715946140725069361850813412342200485664759059293354532416174328464322633960897644031988101712785262142615736337038977857542390859200749558563285607455476199207472919780096416470353769499492252256291601514900262649501451491939859228395682200149345099579350046556750442472813971260694806823743404870608399433030031329223205068453712675637778201491690834032123840282384445703760119221027156646360812687249959880820717791100190413105750658350293489482337129193228788291001354104087188037066599878790145209256892257571581044290702446555797567261034938787813115937445737848410650902830160957046195413830060027114522577408975743806537471776932584234945734716303319521488205652242251433195414546441767435458555717042258439329517674670543747883023802760734905222468755381795736524850099470529684555998713769141006387354127820202022926206206460235259073750098202340655139128720097662101279440305831215013111458213736966086564126844912663198142344724667981457970443790960283745533995957729471633905518174222108035914353920539019877968710931258575392906389436597503414513982903063073301942155616623953763644637233638967377921406982050603561056136411114831990255671292058837766451497964378793026300655172420179182129510614853991279901631737862846941877606484152193165134923871604711440369652640465055505854973738566196871634741844723700812700522664261878088838295043617034117391371700090505211536796701835838201667778802997229603131655465870961065877813331903629810373186850261714405462041782188065996011236768719187494731933410789483262800324415575232277284586446704633880390751297458341416315574174327445247911619770788618219814914440259242305769754719737285953754863996498992895779779511099679453050690478128550159424559945331208166578640851504230351747106001082883635768273646802808387223603570900809897246801949597481061883784523535400364846752235794529753569439101121596601134063956310827332249738574898459181246511922313637054351336220636058274819977567041319124246820519811045941355141984792480227842964723425654068863711353407998143841701506020704584044641890854586147806087491346929689429073184868407930880437566090659495722011392878991035212856285379692269)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766338757518979616182093407638149170544089276679134347,2535573237251068093547833957529,51428123456270911410388156022724840735644556720816601516088574,85080734143402544896157597950016789819,3525793483219698919139366247741,1241473706849006494244895249482318752292163,93547211845345084774164198543497279626877713816902,10385851600766894692003453246676296,28272909867433151370069909274112593575253306845249915152735200116750818633,6277847115116021465221242600678157017208609552859148787019,4107749086650342738,2069085621334546745573624548785059595689300,1911609144309518004047603080535,28485213949601381162329,303468127941406178757713242,2248733440337309546491374829143192973843806,2535602251470702789456017792353,1393962082942145433691205595492046905056612,85080896432356078045114555475004661096,11419359170174493970062879912077726953933413738,11419359170177414637045805752618775358118600043,11419359170176441081384830472438425890056871276,11419359170176927859215318112528600624087735661,309521760077484979773545838,37339525052583531093359,27747164064665387048304,34831578539479455079793,272037974534283957713116530,309521760167592156693437811,1257898212318317783456016440694,2535602254864903716616667274615,766340952447857157932435373949697830987211285851217272,2416692306082250199184358776185,3109856503267827205044978916730,8276074915343749669611879468178811,85080896432375420562882314983457561980,85080896313541645765621162123046722941,37548951409483468902005676127758956031133493500280997599764536528782695806,1897362863177829384385435211968767705597003026224480532968372522158639685501656447,11419359170173520305461971068120469771153186177,37339687182169042689411,1257898212762012445133373873541,4090226434055945436083524836743,10304583244158525925768669290601865,295005499630151183516179850,766338759793944213129432293225380302211260360014634382,93547211888909205704276402981613806422272993172881,233349397223942375017848212,252571494337873805696006012978543304089,2069085621009909281962577903452367049596317,206050948493418198683408763329005034912,37488107906035926080935,6277847115115530848826874926969063785064204299447963524522,307102579209641568996367788,6228780305889727082666502821145027059086248257650563947955,28272909867433151370069909274112631690202445654337841403966984247522303412,20771713132876960277848583381491127,6228780305889727082666502821452039815606481409712802438600,85080896402679373814427116549086617034,270825064271948609182178764,231611677634022250055905977720271392699707757869102174258922418239246502010330,93547211611199578501012776946358765415660523462134,40641661492286344179226238168372300381568325597549266686159934922500382204,3525783811222792113367361428989,309522645665335493895429630,170161387087802131939828689424335281663]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21020494555835920607712539396246810931826540793466103113319654548742425856627452571318914946311674088176764428765940242295387696488278242119607508041226974611287845589440113620796903624989570860330613828472696662099309096336499554158624128366167015060691884166330314407908437330205873910258623630615032309373419098779432914440229786174289326734998675209729832734999336185933184212080755271294816927321676813905430331131546535247878711385721509202701821261574966039982016071967209370681452128663916481432833941749485875703153219393938779938127983086104948062082874350224969929420506385350779658951913107937468761299623166338163058376074317515916052222211265393489401035616816874253292157187881314605697852036050894155434535885973000400156817086989148257063456335702460101160342959850556542955357896626049526377897330935795460418342334584171164085284743460565201287964244532569292669761864490991376099728628916218510276423944519668386997729710743778432626235295579310796762713973292114428590617097206927082994263054053014219603283537397235476763899965477651231442010397178057350774096302432903828766027378650249045186672555342162099309397457156751547435201245419707257156457924066788492214743913212399110581408448925604677599887960243311179543565137570388007567558284375516155251700788199160358019184727560113897085271301896054397598057015559637440562810754076874473583970411891109377663630317215411467051283205776453056397814291819626866330555835258237403879749854716493881630237864735968265590800968521734324564375045406590000907790270395894554413813933919332203272866924481237270603504735134388181899062206699431477818447835547418446442665113610214325400541249174183452498070613456485488558334930201624633574937568863082398983771143489591668846702569971979479351441036500802119986276011953978644945333488553582723909096537916284523441711755776252221786136819431547761241408871290973968542156818124096328842969649902162070628693951760215670878745654368631006693729868111997064990866331276902887099662175021800817156190131570150696746539805961294366726697303031783226876773292997956183149585593192259472626547108016316323827293096457170610856041767961508162080308157132928875471227660934519245081606735951534867972365072942163677108255176790121409546783641551979666643963845341217231041217850273913496787629664138671008195383958828281717802748356875563445398613972887927167117715252183388345831439027247837427690122249344652122140660955362152269823344599403339389827513436832649608392056170901881699598124456546556807182514805791705668179869688898335358502474496895416036090843011234222006954391468917335758840715886464279805453480276120443539911633732010206892942741135814373974680389258126042701170574281493695191225153533869744772709906424962479811572815339430765762092792928587965706725679936400130326993577893385162773656405795028417351831700578753044774347663446212195090032459667244263960882279497562270500702013997948970126828101114215844818658284205940896443835828033937104904524847698203256980821087934862123297706420071189070870532149972402438468978946561578284718847295372000973386802371163304835611073303778561886)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451282942801898360604236971937577110620415729289287280757688504622597,6277847116576586471257795403534531515885591521414104260146,33060384707474399075902,307102579281661762995986009,309522645665322302977318491,17038460866539461556807138773021183730405580380,2003751407859321850149647224732579010059871,1393962082374237964788958571413346860605030,37486918601672763350642,2535609505025620488226182307470,37548951409489093454882798979865871817308486669829137260214927778298142430,2535602251470702813645273603807,170161386652033940665228821492359012079,1101550599175946048341196533011340173444645951165177585,766338759883081859709105965606538207377226906541956850,1140438962905641334291501428208391619198092759370604281,766338759258660986174880542934042858320230422692437754,93547211905237442729016860804791289628699656396551,276871759909884330202275592,93547479525066201489547002507670491313526153191187,10385851615281973592885236000530198,168831428380554890498661020205820845850,11419337378809757427359401418264993863127834437,766339856143174226749424417098441845759282753385045831,2159197151871067814095174737738,167502200929480525285523491353893478224,25385530366486105661266,2535592580064073812629558959956,336095397918854265183117142,6277862087835634134835266847818894264663870047538552610664,295005647204103772118818665,93547211872543747293748401404132804267174007709569,24339961226686310358480019850043268,231612230528684200824555036172978262314604805643642724698590863643438619959174,199392962369014254456686341409119444872,70455412472758985807693058785398693769,24502408619624691962260516243971980,295006385127916516320354189,11419337386785125402068896655507685641836896150,11419337384126669390690812108633365720719990683,17525824338744469515425761043160988,93547211888901227740064130118134412429657299427231,147559724025512351499067132704340123553,696982703574019445251131924344488849874850,2003742102289756029907115161750462042677156,6228780318677955650416287410344573831590514807376185204653,127330170300717291550059672895353719427019768624262308071714841805370900885379289404317628,1383067065025587929106570222974341249572801,25477222166724803548076349318733762,189495696305807997439482450917746326616176961565551903689025237140551571187411044353744875,290167877674017455007473645,11330085396689616315245865316284942281680429042,93547211888903221582057807491943768140247719944181,168831428420178650099172794196008280060,100625415810992123670662004045668084588867562793671712013601458981270641010198458918671964558837620734,11419337380803599421036775227440553870577836031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 61483030317562564368195766871412271793098460762935358731982472174947519595979403099825878689996921887698978106496188066130748093883944011588890116777454664349421823703329198675881552124320713585148351454033157069572461658502637178852976759050007911499753296354910706960534914503200706708681844151758093140154668187525181363737887306076070903685422438044503569795929821386759002763037415118742826212096585655712409433804565446220857868735396653505094368582265480208786779789978120041222539169727236961355510697049862705922858927547808339776055641186084942573531901387638659632022914712650524424344735310070689308449221324267588968316521699280324938874400713726060795241706854940682692282687336456922041168219276029830176385528574000232409997008447893048037790714184892477125485375099725741684241382228789697483167463287248566818612012383313458443348955944418999578539128458447598996186083074352741266863209841992196426549911982304814271717170408591870462601256291031476452029977253970076694946195303818469021766407831947555701130794644496688538487918753922247485831079934626211374473412072874906091301661344048836441053413038716087322614175489668942864484491333544565309654309331365696762390481899517315388570022719845360554285558464322610927777969492880953098884358255392074515337887536954770998582499666909916914727820099434622942362652824435383435718487579020751376219427678132267701546139163079186445045830363968978669526694198888580941844917476969480625632733126101663310624058665689080971857922446673094812374471524876687461462833371746493481338477891936180093941231724179918860653485020097213578000689598765935248608003546343336295383054425597675589270721251493788328312605067361453493561716630717756801403478294510710106874686740426569901124451079562691516996839698455938578058925094771781332539071347543800653414177902632249420776333258142295900700013438589890484197966058450741770649812324688619356489966912789788527658308617715936447069353690796104031030864590178572785793545014373515827473886336251863280902077363562215198818263738355166656353205554609791319044325909713570618969212070989864622368764789168564929977189451743772564488609820725724446196119349016953777198473965069733785069362576615461154424540299506332673031775170762018812938642833536507387896986484892265062448906811106691044827623526533606712995170771779684008738239800975660561353218909633074930213063144438475059759242487133520912701827364643203660846209645698192612369945623802994439189086702888061001021194666173959557322129850637875081520257351958240497697952093636392371586086210967193526474916051593262087000859819500485274630655082158859829662839523610042194910634379796497241634169461921253620852550686405157496596013833200246298620307035205569383019291606869843008204715264711904847855839924921537838012280850880781474565994440710389486253166479237281995276446546914941809523365318824495270046347832230324743494334755833342054232781107506287194639993989451989299226639455122865133287081827852604293093845739095346942481671064696574849438219046135580249331717716803588325808)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51428123596964559003532754513468537511635710775392616887263235,1043088755103476052376763448922558185064206525180995759994402386401339772574633630833951088675,20771415987368700058617359889047600,3451291181574673587965805914767920757214182938790398981693169240809528,6277847118768348272742839531986272853856063299880551751754,309522645665350890280362065,11419337380803599480460315112748312278845923417,766340586893736968623370885716826619202421880286060765,24339961226686162532312652605595916,307094609261429806153408786,13381688590166767345556240884464827081466323225,290175256407680137651757339,379621155166037741365797148,1140475503301402150407547811814302480775567356470927649,2377115706100012283627888877860,290175256371651340632727846,270826834672990930912223527,8544962708960932080814018263857044573601486481763181627883172956431419774383021471040842395492657,21156302943247313328373058414501366633907857425835707024531348023446083828725976800228474026955573822531618739665743485542709,231611678267659989390103074042054156144377635062005194033981036247293035159862,4697654128798502855388788167238105263406448166208717197243510073599794866924859501847862459988573112586346830,253903156500141167429844377892826784083,93547211611204895818753069170252516807718906667356,766338759436870927174470937861026631117749097741590900,51428246223549149457193843057364431531180055944093880102461939,438400233141181539067544514795412097474588319935084301861022247491765873789622577650415870245106254382343328535716351]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5527600592857838335243449417769104145750860029566023127824724839537457203872099652799545430833536312825152792830686878797681220217839109437707273585377422397881689252995471003638157469556479578693511933015250273596806320172820078898045113823274974980838503388874227640932939187542128426424321162035843281381335705179391139636978668403404724133932889523468826653953444214922316220565861995161886200565002243391356531534536250851018377035679976267772195104805987658941289772187228179204610485642300111398511509579534355290706543923488165819515379252031477676407614481589887173422492581353527485484165648634044075455831030930127581110094715016739297697082421974915548513814115722247560538017660130974412051318417507623518678208205420447026025333743721199246069849113004236030347038933321562146249625743478866686223617977590971606223884517690266259918694075305485327531997579597202311726593982082924638311324279160902634709427331468622973333957118951491965716890566776688953685818438706625492701781591003466347734896294830566124099527884281281344205549866758237386432783299083523639978248842994922273466129225042304795384736590660140501517047042543665121291935779901666131136279644199583857807893296800752809514871754876944750604836430058552502534434212348234101838664759079979696385121501700806252590529179467523480674464919197503396028744393300192936255439762023541328137013589003405015737440119995263660490626555681416724803082740512064734993605463003803654483116866497472946593275208977030443950370312036816039160625363827706877261106391349529024119277916487432386422119257366824249544018238735958219746930446162668691817573435123362958937000767046062354141537769066989878618281589628962090564962354460107900149164944847218971522835605583601525308025138429234251435498881365002450838626554501562972184464079601075782287521425626841814185984953372359508020183937550689010107997793527954324384192284453231344314200027268688190011743575870844537475724205134732217889821098706278918263181128861000740057732184368156343877845543766891631190726416211749134969503257967626810624379996569304011676675767587156495163721060301812965720429965970030076037292382498208308818136143297668799645881317966726751689680360616812559814840957728474193492518599560629747500333334200483911322340731962571077029264009989001059567801122785784950320542456604793837373465767082826279003831910331444241103793471244351411684665033556738066382254682683116284027055636296187803307483815914836820057632937742716023031025167422028771462397137891893655352866961988782991628906776946768621600242280359831252062185012838961955785831125194188166632558651218864920556018541791563207469998480330874923841573892124586174068716289539174538632740053753949981837729145234470749822830651046136034395405241589756455835933625931714301889561246527488385576361161424880)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393962079453462041927488416279349379768981,1633476334599445428892840872560892434621080,252573928227026243896456886648697660060,27451854001304628011678,370029459092521389158281168711700839518432881370429895779929075936816120668831,766338759124769389404754899435039082172801606379315877,11419337354883166705592177035600916537292923559,24340010752750362258767647353643692,24795018356953785475759,421300193063266751003135610498403528508532235469594745164219753136,1383031171488562557088055237705623563313845,159522451330302317230174187641269297847,3451282942801898360604236971937561822226576789673767692417086341128889,6277847110730089245644136573493007843082147915912989254331,1911609144309572045044108010172,1383067065025587929107161293491814241477310,6277865080991121367226188064474995110966617357310388019905,766338759303262484547309763926609532288369507386467010,89160208999415068875278968714780476492451424707267,307104350853677382245065419,11419337386120511384368187393782652008019043072,93547479546857563224114816444208665750772797088513,2535607095438212689176398963458,60865892822456368474249998178550304635176423127932867472892682,696982703330749425451641064552421783806737,991017908940453151090696271043806633403155,1678644974365960186645171173144548427959652315369735851614011765439471796240676839980672426786,5665004582732921550186603573237286253338600228,1682719046318629158817708064521367184281755252887818542774087337031965100066307707268818477876,1279407805652176773322008823881018787840503316802148428723681250756760424849954787977528025952,5709606070471283416005152953804824249478587235,5442013464301227563433993512403014267075601260,5442013464301227563431575513117774825011848045,766338759615276886104016314697044075668087021998875573,11419353725655649570446553588037364789291033529,1372122193513587359913758057264666725622724,11419353725655649570446553588037364801907499992,127330048883900668068082577938680051004547757886292173542466662787521320275707303186834403,17525893692401036813482439301407719,3451289536069944603313943954217088653147583665655527047352592330073071,15543226268587876953355260500580779379813631927889107597020095025959049657493086446591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 38979356074659906387602539086610910115922392889153330169110810591936018206486381691676702484682223206542834950901680440870220731169390771111244980295559212801462098736480636881204826267122222895477668439848879121297111083502782654145809363157194048245522925667287226176292183829134149677129934334973663943657908874010071896430022880549637140238002045188315849140507496028551478420469272770692909562847829846394529108310758361533490763066546259876015416034521303855136685877266495057642367925205072308292574797514601451235757117647850972283064755022574274910221229302613331063095888634919765373796471487811410893116008046381233706774872690420730335593259530950230626134772382950020308063145771410136964701496787619919898193438856596193613304522968002260012253687205098686089701375545456542265997032596015133125643942768380262711413999446608609757395718958659341999485936853531950051881242262271215532908876372158120947543096132882612049443732221925987919117281375685088715005753787088203263087254314261218193106653999907639868192226200584563731000696901810223244197701839721005500176089528779093029335338451074296847789262717161942022674194963572152071145144318250558325513796416344384256101097060957926934999139593979998333704667504942372823334898595030053109700333017843047004503112629440232141831448556600964015892875301732202982523767876273399737358195485889841520989001031437413610847705386171860071795158501929481512470399657921066664200637555060729965378763340794816856042611106639214738739816729955008439262676832499151021602881087505699261406645628232941324660934459742478530160653719214048308204057475399230372267095830332685429585815307143276305069337816025985274791083739551895907576334047669372422230318062286252502759166013430558180099358596390893998627984028454509664439745113282458953960642891878716994257058466000964102410607234103873961918150217806603546844250249837123509369529764754774302926909294833602271821437902245238956487254337122552126604604004797229711216544641662238361313640796224986217273841507425942798977697618611689159556780824674345291644002998391640036456103186617674201243690770994114331567948388767756778183919077242326596969767548336904287070970173696825563718516676560221684537113258728418888211547024109852002251032173198420450576935586735308542912099589766458585012097978626954421071687912405388616609759649617024736747656533928697451422086462369164696245899468092131556200205841328602430220367985665638603964988312197946299354913759232038451026474835279905586974526097375356858882039463042077771227644427643576075715238308005591166404296677729332954490847830748934194495985638590919775923038113854334043766168045789487531523292747106280425547254491013588539264426391191499631444308090391960351202046526672134265133223171018228220073517487792663512420189763423154636068488934868648265668311429688674868169794521751930503301539753871022819706631752345918629729248346589)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421299992195918418389209073039769476025822210898915048774799107078,15543196606815892519472123754003042732432281855428629670378631821707757334523893031992,120973865510641489673910614872751907900,421299187353765318501468616517780193985467543551728267482560242758,1043088257780150682601368525781295917983695463974469326454878137145141508865598544353634329696,66506085892979499130680291320203050600271507825762,23041778061239888141703923252995404,10170130828435659410234347357389619384802387278,170161386652033940664976613315348047225,252572792570564106801779753887656191356,696981373615767782922593831537802363086205,679644810297114366321145018928095598566475270703561746538158597531,11419359170173520305461970477824659412448650652,229723357364614671102092703,1393962079453462041928964209855046257911228,1638841090027471652714579095282313921340865,3080148360471783236080510510530,180783526831121752049679355474384135619,37488324114027913455045,2535602258554342583554009769415,11419337378809757457069962360933969877736302033,304682957223472556732753363,309513494963285463441122782,1383075041367118309249380601505856466888164,1043088755103476052376763448929140404332392370072989206064407112290136114356967377211206575615]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27104396816311906725600147611075004327235937355302414054006676205677391522375009198556063411082870973635837407421053870863312598071484425076949461733270824132497654401236586741690322775098690266560788538552074444019287539221710845604805727693337729430479424511227634709249679073489273425621583551831647796055687683563320349392439568899559931117608348285150246456805447062503160583582316153992101797641066593818474081069768062366101335681779971852407746107260237442788928340043154927366697567523809843446620090618249761153235462515147627969673078312600863822907022489831173043432860994627140026717246385149040745519511789081633928485293006021057984263624974153542556837874682483611858229623468356710688018042254550158699872039086851943380278376398708344770895357466745760431475471977962136947963646229581177592043323472964341921125842622229919339199292292569103348014403489531265261843944724629659220890138272610696305273045736097750443418926789058181732988019568760587941986846686654332191021247212392138262439219712635611922952288264586688563330646879644931401278099850708246099643817188111215864866343352364787232400348070236893131201866408983399101292127890773951374786538428154871824187152338925352032216285950311194874881841256000543768965517482461815210393690384376507905550038480498086944205313909536509224543481296562148807391024408268984635455793716302146198206515299698600194412967839010942457499056687471206817216964349298667340666401008424710852704575333853344346646163014451375675378373984521236763920331350648545314242542434754947086887058245899375280055036549789980141057779868865544981814569139642624281410015000304650733340503824838211869575052532777365836925827504266666301753819202799186788083303791676389284696729078637012408308667833707365122164676097648905459998161582504153915413134062173147457784067565502196822382980395018477374027541359074293412538847590276738150797672117055335817362915524002775900876043846947824494000402088831713707520556956191907255279861493172817825909249833034378230717641976803730259950770018110855187331286964544054262236589018915456328639045506892790885605745656196951710763352093626338837296817531154889352399434507555938557886158572869506692591241842109442219782597722866477447594904186648767562902789093583629674334428907377606917998180589485132176574518574001017135516610075079863836308049615819535820343181081466982714064332702799417638656706171655865655475060161022977201679156226313898586208002317324440861109395669879449612948014987012033719522451918177221138319192735905065187959010336028715653084505379440652121429095414088511406881986699109770047196109210529641564448829162310096652570268242482157985186211854592216646957007788574558605134138805537776018213753534784481535681620221966814507082380427966050264741166371834366842864689606140197873212189160747219466393357882275966648208825191307404247792)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [766340221563206829940380081563350277705153102710973995,11419337368175933461080074434872407794299741749,11419337386120511384368188131652414956400715695,11419337378811380109259376380266138852997146545,2535602251470468564890388309952,11419337386120511384368185917989076293154940901,2379235615557625449853182414521230737357240203381046891446026418137462764544438054782460925042506536660318522727884070000442281764863]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9563550896308349600176463008734597887444011763859721710625532735051670213883374929154079535846051746399113678510775006516561213586360568537501321868482479601712853488062925160327652645900926179774606797776319736614265768509289760931189050414776301040041113686092632055255709189206060434023286158441756963189112425107301569159665958755919094959038007608670239550268402478407502543221760592984682301553424214021952428853645860051474463605070386855053501793973345792337649966336156959525446622718394254829182668637600814703147138080047295071732605346485124598124862938793006945073474340824726927180587171909795494781577033669135496560876012902181127960481865954699449035252039657305904647838766369937072565585270030423894777124435976583053764025079110439310115989789509675425304397079070080304363917190604129626299706274011556517483334221898139993036086553102371218230249655788473768784144309376458434179084118280379836834353711008085208226110340656559348210753178934134426457836617101508561607904908629911035543863353010679914129403517221007542052250552287286532739174170028825502468417228951288415623001097509732605041947080247352813060039431317323366791009252829685876959327652368475636000651316431118840408794498491721472759395318244404198621738410467473319850947260040180502964344237432779683635910169322080588229162615381695985610652026880054536942738099072363270931089652855700945496790565333440969164710592585302283697632584596617928869675986128488086648137667825471768307022152966824361991301019367088291261346499771071377160336574734465071261716969380578263843374168557974449212813139227492877764889665536110589852083460333641740777512601833954143150436270184198055383584488075209369462192629938255605374883543153323687900959856251186074879665459014843957310269898983798118805044816143704497590578527493404974913077348619483239716374351228160760732076168334973217342822657595858272311209524484170168104460714581713559096348890796068964555370756337647169342039452646712057793534709280194290765053688635096460472479912274900292898894765827586746348900524304568451413625237704250795395817349577719568580062344063705946051753398948183217330902942121370391179906980191997533833851141151308997293227946695999360571011325846756560294813493058581019033701430853593132873904923405655148250639070358759222854515947329471609655254759426250173038334776676649172988983692313257905038539715983616210348917918206571857568971399691747506667911951128361794967065621836000717552192771740088996625713737895049418324537912366828131558058020399325589945641068965792993187751620436983756262958511561131790460987243888801192582593028543505263396691336160899296939517614688385466812547227700645133280036579703913496704309718184322357199537884682603673800832486300055914003916805382382878394497453050254240899592911804)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421300394004156906261197486862461202017938562836990131680087386159,170161386652033940664976613315347654852,11419337376151301415981318789725956824945273200,1393962082374237964788958571413346860607858,11419337354882761047485701584591382854803794310,11419364614691391040477386334540236089766324662,93547390322061478342344465781117068750670819371467,93547211850765675648539148510402962936879274928612,93547211611203566266209007942504979787263753202154,8544987155879385397036003217856526597156530989864363451650774699485416151442047987724035454872063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 679559946339457752255540271654109600103076296423259367538803730126723838796211969928793104803873090668050133033756979731115248411474403594538638803263944771116032776009550415163932172775298789805864001557978101888920256993967520059687498070796759880599403721446962772011982966387651898813938622132269336243190127344486204025261517714510020381762096633988771857900846114084748505711673985105316299609880841130071153235323550103637958604073032655926958631048562153890768444154959285471624003529736999177910577595712920897414358395124023083115174943669299832859241080913141015286129080401317113283392110262223152235972287692670364136184593834681971555326750974254583041939355618321250370253455642219768013474196274192024211326366573026655313929300591161498637249680974757001502745507729795006813255008328361260922375013639457914354059910010317726190997966407584375329538923748844719025488442393208967500161583809971840631966935197675708829522575167971245076606194601341920533852955995444372279902717943160122280574539657835099042115004626414796839204233467918491015911460875537077356151639647694158419405414162058681019380776055533656062663336968490745338142031984860147729444467096712586498000194691430547503784390141267980162705420317929355905421326587180101737349738594372202015744145078392027814102595468132264945308919166426940272460820322562124240386546925985692258611586231469153606769410347012024345635396241262293130637105017795554681861118800299782110263182727147400982647203738548223031748095561531791152477546677017734284703320546772858139392322423454084355319080300761399312036637036446001933576708609042682286601161957152806515074683685756166562743500706996507430063414291492273279628419403572079351500436664500618077905903315643264877632473876828726382528993250492056246182096900445696385103592372946182869440411102864640407985114166866748298151849537125442157143704216475347351737402893375556151976676150866625071359364728238275052204700564726808722572256094195621605685407385923281637424388197942636129273465208345119100240692018861682438977370361936084327047484487950288455218295531813992415142610427683093849790926518381160459151546295456052334112502424652009074424946304777981530272294899769828953418132406629202390726129728205058561996730415621099906283906067408229048706450736127788567208725941988615767062270023968438681710340557250583843847973520641410215474619272780351410807053073664353615554439987251266474794900425400678277965949313776110627158435848463435413408822534762734197004398186920004174005863537461578208563186617037476826806369531192574875808324896349366712498103216548888248320828388310462947914301460988422237990794360276302141243965994976051764983470333984716398364251486179240132931740335836734318117577507483203449626270401567497671542695164936588045)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20771653644047111897580152992606825]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 106 s13 10752 (Replay.Compact.unpack 106 10752 2801731453771122416049369891234131509367917710048435542478956042444983213510707656083194149749903540391067616197519822782590491046064182504448491594972171388447833926427292641171956661966475141331881484982599520968427094514048664742631946952314615039201855408575068856023219089246012949926002204895311520442639140375481271709638023219633425868632262409979013154344259366372952504833043974662930366731819090919422125869764424660403693405756909810358044612682524485787270755344451400586154224017842665170548288122326573741873604227378152993165044248860019244367863288996341673)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728212881031773920351646735665919957154639480774866283645632512 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 10857
  rw [show get s14 10857 = 116696714934482728212881031773920351646735665919957154639480774866283645632512 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have bit6 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714934482728212881031773920351646735665919957154639480774866283645632512 : Nat).testBit i → i=153 ∨ i=156 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728212881031773920351646735665919957154639480774866283645632512 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728212881031773920351646735665919957154639480774866283645632512 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728212881031773920351646735665919957154639480774866283645632512 : Nat).testBit i.val → i.val=153 ∨ i.val=156 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
