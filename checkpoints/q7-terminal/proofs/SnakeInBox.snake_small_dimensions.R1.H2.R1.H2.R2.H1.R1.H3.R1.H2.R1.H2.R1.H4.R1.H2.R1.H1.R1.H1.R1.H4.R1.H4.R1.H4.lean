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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 58638879653990817760051331)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108312969388163)) (.fork (leaf 109410601984131) (leaf 109411004637315))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 95118293082253) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 6493974569610265067656)) (.fork (leaf 14844950634499) (leaf 85222151577731))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98416291111043) (leaf 1220629)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 99516339626131) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136348821) (leaf 1237015))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))) (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 52228882915351))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014032031895) (leaf 7010483411371519295630))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 88521357631641)) (.fork (leaf 106113677910173) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 94019318472835) (leaf 1351717))) (.fork (.fork (leaf 55528357437477) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 125906229436579))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103)))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 8486322024707295297670)) (.fork (leaf 89464347826477860678582308) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438747488291)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 95119232770189) (leaf 130304007577765))))) (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 131403519221931)))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 62125695688749) (leaf 62125695688745)) (.fork (leaf 26941055115281) (leaf 62125695672361))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 106114751783085)) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 103915996995749)) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002857885867424645268) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 106115288703145)))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 1548349))))) (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 106115557187765) (leaf 106115557187757))) (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 103916399665325) (leaf 103916399665309)))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 103915996946589))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 106115691421873)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))))) (.fork (.fork (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))) (.fork (.fork (leaf 55531042054213) (leaf 55531042021381)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 13490512007) (leaf 15503843527))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 119310502125765))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 13893214411)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 52232104534087)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 62128917192721) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9002984002601856041108) (leaf 52232641372183)) (.fork (leaf 122610110881991) (.fork (leaf 1777753) (leaf 136903762043093)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043033)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 1810525))) (.fork (.fork (leaf 68725987057749) (leaf 139103322218715)) (.fork (leaf 139103053766813) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862815) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 123709890961569)) (.fork (leaf 9445746397715736690848) (leaf 133606166798563))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 9003074085041039229092)) (.fork (leaf 9003056068993060733092) (leaf 1892455))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 1908841)) (.fork (leaf 62129454227497) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 131407546245323))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 1941613))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 139104127590605) (leaf 139104127393965))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574767))) (.fork (.fork (leaf 140203907735727) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279994892218925104)) (.fork (leaf 132507192074417) (leaf 132507057856689))) (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896947))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315699)) (.fork (leaf 16309182643) (leaf 68727329415269))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 69826975260727)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852565098911132447113276) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023841393))))) (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023743073)) (.fork (leaf 70926889525345) (leaf 3195139))) (.fork (.fork (leaf 3416479) (leaf 3482023)) (.fork (leaf 3547567) (leaf 3326235)))) (.fork (.fork (.fork (leaf 3457321) (leaf 3375405)) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3522863))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3211591) (leaf 3391829))) (.fork (.fork (leaf 3342687) (leaf 3424613)) (.fork (leaf 3375473) (leaf 3408241))))) (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3449251) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (leaf 67))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 1105931)) (.fork (leaf 1138823) (leaf 11275395112))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11678048302) (leaf 12214919222)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 1695879)) (.fork (leaf 14228185172) (leaf 15033491552))) (.fork (.fork (leaf 15301927012) (leaf 16107233392)) (.fork (leaf 16912539772) (leaf 17046757502))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 15033171979)) (.fork (leaf 15301640203) (leaf 15301959780))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 138548129792016) (leaf 94569274638376)))) (.fork (.fork (.fork (leaf 13892911144) (leaf 138549740404776)) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 116559775957036) (leaf 123156845821996))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 138550143057966) (leaf 138550679928886)) (.fork (leaf 125356808634426) (leaf 138550948364346)))) (.fork (.fork (.fork (leaf 139650460008506) (leaf 15302516836)) (.fork (leaf 131956428636256) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 138553766936676)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464439809,43759407106,327691245096965,362875617185798,327692318838791,362876690927624,362878838411273,433251877556234,59379802542091,376077273894926,53959954449,57718050835,62013018132,477242008440854,512426380529687,512430675628057,477242006474778,63089053725,521227842523171,486039173369892,521223545458725,25503961127,208930563919916,490440443531309,490440978436144,525629111111729,525630184984626,521231599505459,525629646016564,552017925083189,31408623671,33021464632,33019236410,26576785467,66311589948,66311000128,66310475841,66309427266,67383169091,56645750852,274909317206085,274909316681798,257312835670087,556419732115528,547622564827209,547622564302922,547622563254347,556418657849420,556418656276557,538822175264846,279307899080783,560817778692176,547623101763665,547623101239378,279309511921747,274910926442580,279308972953685,560818852565078,556420268658775,556420268134488,556420267085913,560818315169882,560818314645595,560818313597020,552013630640222,379611858025047785011482720,33946116849130403926115,2416686261896018120986900336740,27451673835331179581550,295005647204103767823323250,36780085372,38390698110,40538181760,44833149058,3490025604,4026896518,7248121992,11543089290,129757137703057,411265941475474,398071264546963,398071264022676,191337842970775,186939257491608,110874169498,111947911327,110876397729,114094936226,295012731600610359648587940,102822875301,1911606725867492890238977347751,102284234934,113021522103,37783490022612003590330,27747218134252147839164,37783417958417406103742,67797605706495997883648211980384342216,309522645683402684265074893,83086648552810605844948581005076336849,111948763359,37783526058004213338339,111950074090,2535609505025620494823520702699,2535534548968130914852006564076,2535534550886916610467797373165,114095001838,102820974834,284125610047548079492993268,114094805239,2535602259293131199580342620416,696982703006230821012279327862065770959105,664304292800062000911049284948660000198918,1911609144309572047243131654408,25151445798269497118827035401425162,114097164555,227305210955793596409876780,116242878767,25475914766626949163759140548284720,2535534551182082530045391049010,2535602251470738844641315819827,3763492480676610742045980365108,2198814858282327329494863909177,3783299521305122776637540634940,24015403004544226548948421135438141,20771653708129330714985940565135678,36749283285420354081091,302259497341767517918794054,461828554846790343225610567,309522350535497504375312712,37339633152170875228490,4209129124560900398920001327443,3793181271361012626553895588180,2535607095586795566837647446357,309522350535497500080345430,3070233959382329738058779627864,37192743583977506771293,37192743713720954687840,36749391385007697301859,33649779844097590301029,35420667275173707649383,26861378024972473799017,2476113429001218344082526769515,23909772878986988360044,32321614270791040504174,3763492480381300700669818605940,37191554706249824997750,34240472037204135481720,37486702611429177889146,276872497779647279658537341,1911609144309572045044376441214,170161387018506506468419436748954866047,11419364614695204698047612391054713600481202561,11419337386124243862777556551191187992789946754,170161387186845800072297705439265755523,1393962082455575598892601233808686412140932,1393962082699113083866096999133849768366469,11419364614693906465357308481321830287693091206,11419337375487985710203914164430115604892488071,1393962082374445952014185649237186096337288,11419337388781563633306008682316386865351168393,11419337388782131857702071638188199826556129674,1393962082455605325169579737925463262302604,34535655966782998516109,33945288098829181194638,34535439789602838221199,27451890065298370400656,34535655962384952005009,309522645737445879256584594,305885389230775280165753236,301051014243997462827766165,3109856503562975099229216084374,113023029655,1393962082780133771467988371219155899486618,1393962082780133771467988371219155903746459,1393962082780133771467988371219155903549852,11419337382134855855865760737297549940411994526,30255578934535570723231,34682797512225863111072,1267804147680352996499180032418,11419337354882679848510555224530281612461937062,24795342688717003559339,34240472021809630515629,30831778316589461103425851427262896,3070293205454462146271476519345,34683139858365310702003,3070244848421623515705372250549,27156778182317086839225,63810651965122397204138449283530166717,11419337354882679828703514595964197214075883969,1393962079453452135991240973405958018830787,26714110365535969743301,2337456890013122228009368129991,1393962082455684558167797280721573505077705,85080896313483610685307660606423372234,411048357058066173695496652,2535592580064181894622837903822,244588337076039802588686110220977738192,1393962083023681163588575878430406514348498,37783490024808610927060,2535534551182082530049686671829,11419337381471134383031066617120678885732848087,309522645467177112707240408,766338758634103994376000988167849490876513692785185241,93547211611202901570893294467659647476398783861212,36455018197933184127454,35126023839124121129441,32764840562511371801059,3783299521305176813237878624741,28042438110221288935911,27156489916752268071401,766338759660123415697905434076746242415008496984297968,2535573237251068093547833889265,2535573237251068091348810633714,2535573237250959980765545140724,29856964820279730287453196324999670,28883300220580402643788181124977143,11419337390112333567604287819801031541986103802,93547211899800236586111442310014072401722941313534,11419337388782861915509079641209997736479494655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 97851748377777454452588763937381068839775133826420261643102371947748629465505261749303133744002126415857082843038986893920838592379753388405456271848479872948047175021116027279993758967149385544570307115458639916206095009676116437331657268353062986017100237224297750318277494611780297040556250181873620787363469827623001857271769172031531111860423289737696515799761732867437286777285214935845185016339194964610369012020275467110356015595831550097318083783120311131156924312395774780869130779483478331164534113818271043372560691251274584434616194211386603600675707092088122248111436331373658745749250523119903277784807237794665417063711025134595840390806458879521953500811668302419216785009062392484858456613268648171258852384897339422206080130906024978760260556136559565665047847851056422652136499364707245048486851984314249957148080694893046827246591064243743139227704467732832944464893779758204206269265773624354765723848117518683610269545665422437150816479661193452769001625930176851020953715495336332150643967468023567568686425741647595796789023889415420022325445768634443908863882939990528380709286099629150122873671772483085273265080351519463046749446893981577783188249336567935403200300454539940888788071858861915051169199100579339067508125748004604608477544632461844330596378357467523363000137130738116555107003660885248024519617739613865466400319711580854747349061556592257232088589348033291629435484056847425154397887616299839860679219701372553406460787198558369663619794138859131270413971759575587099706023959226260243301548622668296682471888342523042779239005241850193593673025682186024627854202057834577042338400307194824457402140787542004360246310868469943374091266548129643598392496220563891619043592586935482324250351379936492605689047324989858804461148435285746034114251109909129217465304805100071119404392359834243491920664325267596625760629099419482427034966319094204039762557567016224151553230846084860604883612278980698792216014565388217858052435580893482451863338694820416867325580812982226273964731675204315758889986743847397892213754238770748574006551734198848968350580791445286236274056591008848706724746854222226659788902328516785240076631269697743660483595907293493423047318060602744385162561212106940831049799209642671773841577574146824445523402963132418116573813798108765162138714492345728169395242760208314097090091442843883645509504100567384109324322236355195056933432066555040218334692016158642081836179127622307869911469219578708146106025937552004142911301271972364012124920226098227478610222625841142293985834031485695152367787997690921061395982060748003286754021068837385160091126188919408956940352850825081035378686488921396121127244692263604607701745482866754065434930273496633806313244683549001280594839076282890405736515217981046596377202640833653584060505559587931321494308584058599579478556073695276607814965949653869505871613803002395550033170345687023422893674142869402098442096095940435338473326866151469298076644725897279576718261371611233201800761795424559024313909880999421040157920072786354157517567591238746683142375755749003174972103160909348436040295082001546683538918950130222833383475385532620465685913495245016964450778562523359204452898247733228082287496877995203133786753608970269287519464315704203171012984031797161976834054059635416357612354026729667392567310442282238349562601423216993924745784994468454487179911043666864552982767828577831606110397451582386489357355002641750684481778985652313108149301484536143047956310328047966025295565074656296635650431942869922354969945299890823662128674429644917227463572870444742248906036875035335091940138565750354205799617916242368173396579960828077969678087996727182824434400366509459218370581259768809462459997299434776166296699830573211418381871677348615966164972629517625571870625989480133096607446037887313812275472146373374151781839148517889902136406912621600474831700108403185299315099896346625276708195405023635759733250759689150995499363390989368042279715700795964856133308936881154)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1393962083591657923281771516813399384330753,1393962083348189805264207584868958581494275,222466703393909317098967557,2535534551182010465858578977287,304676020545159103629890057,2535609505025548430636439998986,2535573237251068084750935560715,170161387176977338606783487486139240978,3070240004454149668973682397715,308304569143664240955298326,309521760167585557207355932,11419337390775405626987012368400127306049458719,295009779797257610433040929,309513494747086293048267298,309522645683402684265075391,309522350535497504375313244,11419364614693906465352469678774141828580807545,93547390327543219627117902136418041728390621074300,305894981537693609132594051,11419337354882679729662266528887796897459344261,2535609513438380704522493203334,3070244839271966386558696985481,1393962083753946910671484791301023830578060,1393962083591182543425910616225624405250961,170161387157126774877607672579233092498,93547211899800235287740111186103359440909353816981,1393962082698964505672169437989790973891479,11419337383464976168720004945719624674339656604,285334093019179959473771421,374785747035484401603122078,295005647204103770776638367,36749301299813494133667,227304768017763046341252009,67797524626382444011397843746247807915,2416692306525116194132773704620,6277847120231455781530020349502275310768762465150136685485,253908023169185270478725872963636597679,33797822254624552358833,276871759909884328860095410,362693684952237913229595576,307093871986212386994328508,227305210955804592599897022,2495963991697106281476292219843,1911606725867474862646596965317,1862054061462415769924861596619,37192960029470452224973,11419337381471215542405431379967012343216542670,309522645467177113512547279,11419337354882679729662266233613779933423866832,27156868263103848158161,1393962083347991709469151546544454965072855,1393962083591499466956299833926081604424664,3525793483957514632296224035801,6277847120229849920964107500834941540480472100565859210202,1393962082374237967206810444831984853586907,29856964834787577992600490628912092,7789386226204146541703005213365213,85080896363065285472934564519535350750,37339633152170874704865,19797493857452180447151076344533989,3109858921414614328486222697446,229723652998932800272765927,766338758455638137109652075497665895880804851247158249,162184314905402554967696391214505006060,3109858921414632362679431140333,305894244640800547561444335,11419337354882679729664684675710975525343335408,93547211834448738278776771795925727818332171277298,93547211888895248080351996920401366462465935873015,2535534550739288608085522748408,691528875508913310793031386910261880493052,10385851611655196043942966307623933,1393962081076163752573103483656165245785087]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 137657981718628971330692126138754317791848496575112183802177148404206373960349636293391428881623628818407973936151331491969624445899358223576467004027858935358347478753797041384402449952213816214231751343902428930046748644902270646220296854401729677917525265248754848262515438146743943322888179283141711651203940786854430602116446863563495153434401343337325246414255423940694302428756657320354349434461460214578529894610878621696737649101227740640744516481774539689415036415510037028048357022083377876550774407014324152671717195199300339022642365965652117319730455625133046039237107879830416544847195685882747508717169371612629683549166814087865771444998854841457678042129985931971977833905960282130329932241718260628879308425299535446883622419636904347369792458373949951536756323044295535622207535145980342468868415248672513184623864290718161950679182175870393802463340495521206526109807794827783372935051577751035052478022643285197399724500654274946383532467389314147924002783656712435134451849551690848978566280141001038155444305318634510787339972009066037534541319723502146386364100294922247059188645057484330508887050053642483980567553615083589284670696642267239464801728843155631527831955205383245473347362411851852923312295682564097173971662968666250734782010904257099880731385956515105242894352435774705818663149323015013034041193851912233461014873956781252516199815145349629803083240290966986764896714921463782799407396489921055405767137737742315172978975607091990722620951941531977255402029889548404483844333290668360633716860968553444822167023326396261828497898051275153949922747831313262300279894294767197498813213965347486820066526590665860786621939308551033043167246334323213900691611702517568149037866513123777350303935393468691618537150033065370488317115063254279710994367238637991736708422188317392644968495625414181635087884595492022971184216744227349622575962008621620390340931440278856476779580818230345117306190790133787425256795929792237899952601691539299299277110298490715604395814309477073764650825680163740037865122165134117484609455067697313673761249294653480915782473521947735994767504928700025364789257741660335189022634640972279017127042266289347282957949544219475686086345097852222288877211754443360927693503605249024585459186995017905255798540028602544493724218994441206696071636073539456087217056121740420288049940292974387656628169029860858325889433999121070308565828386273080537076253424346476086949090905114766949634879254973688974460072235021037964857494438097780762388591957025067721374931622095156289337551478133209667466480288665129745476354621063938406244187502681186724411012562423697665665276435269246317262621863171342498168599905687869844434301550111484109634425842091622160229689143909304861660418208855761667855349901802733916175106261504221652790804374118684775562403998382461565945003361825603027037321518179786462326690739694591645186795060866525448115809501774344135570911207364464324546764612641029933185785061720237364366466650023907432710757301824472041200179207692844657197226421926449581956947284325554053814721547955630887883993356029554476704533159479317122594574255582624457538937014406164531178)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [170161386850117645134833364404250285056,24421288964529243791253746905584648,309522350535400735809115150,227304768017760847317996559,379621450331966117467984912,20771653705707346338470061759665170,116070898748993955215152148,2535609513290770771524779250716,309521760077484977357624349,84416120086088964778120943507185505311,85080896313483610685433767993596613664,170161386998670449849078997392144077859,275661800874408003436155941,3080149578991026780494838076456,2535602259293131206179828700201,1257898212318245725861173302338,2535602251470738844647222154307,233350430349677100989060164,93547479530524013749610470697585673552848580973672,1393962079453462041929554505667603985700152,93547479525076172565813994025503891423184273216828,20771653702077174552556440966600038,93547211888898571474860012868510352763272657311082,2535534551182082523448321283435,2535602259293131190792571590005,1393962079453511560741232332113946536678785,1393962079453462041927488434293730976306680,93547479546857567361815516943827654709573455123961,1393962079453462041927488434293748424611325,5575850607917277822644596001334295590339417599]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 34195475685615277285528904015742658022281017108536531763319801926494546415200843872857201975690779134605331816829704107375031404304687367291518982639727447800647167853487525521663792884847221768200619097337126115284089915242651027600569856132168790013674292862509566232363486591579411906604361652978930521083575675225100126684885772559576691890186466891706449417162119066441776778770324794625570306555734161165367499152820376590614598756514820298174209839232617012680481692960240289276975962996963449120941880660527425869862568484563146331746756624947799892856612027205907614482273859907066027114160585499308335619739817007515857761358596657747840704357187109035104844083276035250316596020416205801752359752391397498362803425908548388980876833687802505357044922380314408054627963791987546151579366973048140225150251540766693656451309091827190661476157666533318192885907685914894003099150635334415600621196752228910882325220391324597159461064191194334951423786049719430215800582140676182650006736618739429288221115705211512017789685548535171362321451636543719525739447442288667628607375534170077170461282153923912978176388534081940748158755936876133829141215681204486239776392991122631124407158269539666631711241793370222527109235793869366987080684317959010614931077444058150977642922482039715993881169239913416353967926355459072200607281857152915451898401827257208264040133559801048077657127162696396532098156809043464691242470936063652275110390915027544859210216734366436701748765610304970400290590930146808521521704830835223716118718533120452025273739760591562567380151860148511966615715515201424413144478500270641124448377797819880017610014027797957070860499389839167866541842369560463582405029061359862573240259466288352168144646519249436623500061682723468581178006934760037442759642697235981632729393103239915480662623056117288355530422206032784315770780111710171150997153493394421222711204047481659391610779621481986956368128664627983090431463573659794603775525324534084769567058219308569312053051293782267592620988876497513760901179970749726078124911726527219595459273734451298230505455738045028669115446820173778330080756028146999020760852747129626722862808043519919305158821320028363344087345648160701412834522553352707522674067763921237085282830005526312163362537109123370460985160802750450108301401430269864081274879817156828938786512519573078141681139656213568385890602538379479195512932925080857819117183262039881105910717119277859463287426915481814284752598403757072704313092604281123527142385962671944957930530455701717338503398177153012177227331106176658574307652399769173109216276347823348863151173374785698418187065765296135761403430948323217806571337099885887769206689734972369649553500390797572020661047274342818883397174982442760670576457125836342981939175346326749676329241373265379615084808911981944901442971845694638704793613134191637271903891513873820635459974356827645515808890356928441994207909208536356066716374145472942577500937257928)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11419359170842678147427854845287810599440750174,17850382531872038398223483368838757,11419359170176116760914876958254216197070591595,24015492194255642137883793501066871,10385851600766894692003453246674699,2466271567593498765285663086348,2535602251470702789456017790734,27747164064665387046677,28485033816619727230742,2535602254864903716616667272987,11419370061872261135763457029290279198953510684,10304583244158525925768669290600225,11419337388782862024447803098323461927602427685,170161386652033940665228821492627445556,3080149578695878881926783571765,309522645665322302977316663,20771653687570064717180890870126395,2535609505025620488226182305601,37548951409489093454882798979865877261826357404844552674208646686589523778,276871759909884330202273610,766339856143174226749424417098441845759282753653479283,11419337386785125402068896655777930207858300805,1393962083591539081038000120307009068406678,295005499630151179220850584,6277847120231411000355246782922719209146808824853957482400,309522645665350890280359853,93547434923551876052657577610829921276548398421937,290175256371651340632725427,2535534551181956374279706417077,766338759436870927174470937861026631117751296764843981,1393962079453462041927488434293747889248225,2535534551182010465854283487207,2535609505025548430632144508904,1911609144309572045044108007402,11419337381471134491969790517172173627998803947,89160208999415068875278968714780476492451424704492,222469064559145150310488046,11419359170173520325269011106390746009857890297,170161386652032729968269569809079638012,2535607095438212689176398960637,5149866564128734670661621507293287476072081076150409035460692224612351]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 186500994446275488506610886967726051478009509519565226293403158693174389883295206412018256489030428564702527853778590405397472605921216641864381705499887766592473633353188190883965706893759449742514674054937545444857367926494894361917678820272429423147663158894784544257715102588588983977922885702244022804653700462754665861053905750519144642414587171906173127088599886561011190923745026296503764901430730925161519290722994683163169062920576145002791514475690395985986280978025340094037375394511420200850292479395836969296835765323372403587446452294668913140126567933097713370526142664789226052077638288878263900011631833310585713038553244339924447986334700521114524862355046379589560825788604558636438426760727889805021684679082321196504027283289035641745597119429055257436614828791549244752694511207466355877002665131619651116490810358380234156309936035237657487223700796546113391043282049066266765735723836920549930843777569187944224719913745138039842743858112322527405198918221318202292004157393906781614050355796888619427778202510275651463443380245067525402609378046893480365639902372792720485306937557551910576268107866363199445680754623230267708362808807887156325468916169289267107739138536368455431564296454450518022504845442640710527335565472352060626974202352309012329977584935449099494201471945255184102084629446780793524636051288673787806161986293156634542063194902475288811804556906611295382635634803284971103734724908079261470310128397710787497383928213658303692071197210488208483312558376956307756468498006648424838062951003357363258406606092187530858399503396398416347013338268726377044345283329691059274303111962188615502252146530029545707631947504359798765607797729896443409523898893980876455474926731985638200358222441949434124457950922582464046441030766164080714989425430425381185763520034050458378015187945092801993550350590224689767461782669411154224513376582275314197235409083137402471999710280756445231505848066215650281313769488725337441894393773608329783177376609952021117742187742490987682003616195013625250805869776431270289177391426847725817704641165047516408815781183327312535901522521170438102138741393925571345960451254717854396341411493424306673037785468269807859343036634475221744910179685167256483244119084678865234472944017580282623589428519687862285245281118221037810065333274991692530052973187851647514575592565581853060556618299850824734634219793268370124575857277658547202231341044797032875738635626556815890368615941551926601017916616861044781154786558768332764081838072036817311003924200466378673329035782847772725984448255949790082941841086432972838374398936782116824178381380629904474621292516293089972790091644138001146962534087556723075040778469208043995356860187376647734492882227465101453961819654487659902818483741509374280138866884286552248576527381435560242414574325413166963133716308128264454888999019490864368093546346172956678103388715871161597168951054113147732503664526965444080762054088289152255835938364234135847969186665924045651316670785129846006230812475837840239064387461864436247299029154532011695180085387298580299245152111419995605460218449030118483911246535325388012471486566917877243107015221986223229419474709353058495769244992989)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20771653644047111897580153261037965]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 398 s4 6144 (Replay.Compact.unpack 398 6144 19245870362147067383983747298801963578315524668891007345851913682896006129633965964358837499018231482487722106192016703645601154881112669941651393945872526116064257104387690948846277088523407358521955317912920536349216534860610121715642796102725362507133723970259797716472939550154856671151575608133471641788587477927099714136282985980435095979868453965967083542447949439961619720138551893812891388772352641530848882958891366578348712377885417506561942943264418425288056717451985541281445614994122642097036655168623892788319508276068232255750210475226874087301472843690060500684325421235699623016657534683629034011964968287951737749561216733879280324452691798412268479190068297903377372636896176834233294723610762012607886032966558359134820227208779497726987761629862887279493276645866475727884050246707820052364279540221479668056990233910512318175848002196872138791682186046274436475299507235263330526867173539386318987034868663827658074377355673823960975229669684263917985839739158559339611207023702242594539950589699932758643795657962087202250765106380946183066410721609497567475771495227366876736467958675873732305315584764926622652600622108569520639663442210142320097980118877571510071555340598987560058823364943357586999162632177917994731347741453664691831838535045021399083761870485185683814413658775233209479179560135200653507330393088078270893889082409990004312661069662125650442216807929707848314267185743260295229499014191254147898979428173193047749581578236455558555198699441818558288134141633942972151635948501085960613871558963222540479919693273325136473418668503561271743973737854897971866522809484468322729319753297254597652901902327921787090179581877409608200838853501167056701997647449659947690455274847627998437286418877032655470071118216979870872693179351838308561797860840815069491014418279222811012141977940371113974152385381529020845285384728598767448416390527552650275871007962537995464377718514677591233638671428578683733839565331260212666133403543955275702002570180779032552707030948707711335386469709200811336859541402916178969308050505021077899625312938471661435896026146406566784198751958819755607686576884573507895569502063573802680526703378722665003678342204526606737622907248136533603401918178782162988416446906405918684481004)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728212881031774011695499068847352344884941525542555012141416448 := by
  have h := step4 (step3 (step2 (step1 (step0 (start c))))) 6541
  rw [show get s5 6541 = 116696714934482728212881031774011695499068847352344884941525542555012141416448 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have bit7 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728212881031774011695499068847352344884941525542555012141416448 : Nat).testBit i → i=153 ∨ i=157 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728212881031774011695499068847352344884941525542555012141416448 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728212881031774011695499068847352344884941525542555012141416448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728212881031774011695499068847352344884941525542555012141416448 : Nat).testBit i.val → i.val=153 ∨ i.val=157 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
