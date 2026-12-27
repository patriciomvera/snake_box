import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275109379) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 7231862348606289805445) (leaf 39033669476355))) (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666230281)) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261243017)))) (.fork (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 111609893707907) (leaf 111610027925635))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))) (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 7600770206283894702214))))) (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 83023128322179))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525670547))) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 7822230218758660702340) (leaf 1237015))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 87421711769747)))) (.fork (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (leaf 103914386137229) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 52231030431767) (leaf 86440483642843358226989070))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 7010483411371519295630))) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53328528744465)) (.fork (leaf 88521357631641) (leaf 88521357631633))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677910173) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 23641983311875) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))))) (.fork (.fork (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078370853))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 125905692565667) (leaf 95119098552453))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (leaf 1384489) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 97318121824393))) (.fork (.fork (leaf 128105521160359) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563)))) (.fork (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 58827831861283))) (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129204227498147))) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 129205167022243) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 130304007577771))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130304812884139))) (.fork (leaf 130303739125901) (.fork (leaf 130304007577765) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))) (.fork (leaf 131403384971431) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189333009) (leaf 26941055115281))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (leaf 63225878437907) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (leaf 103916265447589) (.fork (leaf 9002857885867424759956) (leaf 1499191)))) (.fork (.fork (leaf 101717107957927) (.fork (leaf 100617327796375) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 31339638497305))) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 66524279021593)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 136901614182553) (leaf 1531963))) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064504365))) (.fork (leaf 68723570860085) (.fork (leaf 68723570860077) (leaf 68723570860061)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 103916399599773) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 106115557073053))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 34638576082975) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117023)) (.fork (leaf 105015911309487) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 141300197744829))) (.fork (.fork (leaf 106115691323553) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 141300197728441))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (.fork (leaf 55531042054213) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57729259987013))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 15772262603))) (.fork (leaf 13758980235) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 121509793849541))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 43435743043599)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 8855446076609906966728) (leaf 8855446076609906966672))))) (.fork (.fork (.fork (leaf 1728595) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 1744981))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 8117540287063797563540))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 65426915254343)))) (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 119311307448473))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))) (.fork (.fork (leaf 1794139) (.fork (leaf 51133398212635) (leaf 122610379350219))) (.fork (leaf 121510733373595) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749))) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 121510733455517) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (leaf 1826911))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (leaf 8265145767599913156766) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 130307766132933))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 65427989127239) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (leaf 66527500755045) (.fork (leaf 57731273498665) (leaf 66527500754985)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579047833768) (leaf 1925227))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59930564976683) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873069) (leaf 130307900350637))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (leaf 8855513644349823500462) (.fork (leaf 141303419363565) (leaf 141303419314385)))) (.fork (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219))))) (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (leaf 7986896947) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 66528440377447))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 2056315) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 67627683373115)) (.fork (leaf 139105067229371) (leaf 140204578857195))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 9335178535360133824700) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70926889590881) (leaf 141304359002305))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 9482770506747171700960))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3178765) (leaf 3211535))))) (.fork (.fork (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3277077))) (.fork (leaf 3211543) (.fork (leaf 3408153) (leaf 3490073)))) (.fork (.fork (leaf 3522841) (.fork (leaf 3408159) (leaf 3490079))) (.fork (.fork (leaf 3178789) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3326251))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408175) (.fork (leaf 3457327) (leaf 3375413))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))))) (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567))) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (leaf 3342667))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133))) (.fork (leaf 3539285) (.fork (leaf 3178845) (leaf 3318163)))) (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3178857) (leaf 3309929))) (.fork (leaf 3309933) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3383707) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 10201653272) (leaf 12483354682)) (.fork (leaf 14228185172) (leaf 16107044871))))) (.fork (.fork (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 10201686040)))) (.fork (.fork (leaf 12483387450) (.fork (leaf 14228217940) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (leaf 17046683659))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (leaf 139647641436176) (.fork (leaf 92369177608216) (leaf 102264782405656)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 131951999451166) (leaf 139648580960286))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 102265856147496) (leaf 116559507521576))) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 139649520484396)) (.fork (leaf 131953073193006) (leaf 139649654702126))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116560715481146) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (leaf 136351925076026) (.fork (leaf 139650460008506) (leaf 16107044943)))) (.fork (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 139652204838996) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [1, 8] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.sepC 19 (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 18] (by decide)),⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,362878838411284,433247582588949,50583172648983,59379265671192,332092513292313,464033908625435,340889143185436,464034445496349,464035519238174,94567933251615,367281180872736,376077273894945,376077810765858,19596021795,23354118180,27649085477,57720213543,62015180840,53959954473,62015639594,57718050859,62013018156,230917039886382,230919187501103,178140479787056,230921334984753,230917037920306,459649822396467,442056560644149,512428528144438,512430675628087,477242006474808,512426378563641,398961164933269543421546555,63089053756,55033827389,63086891070,178141553659969,204529834561602,239718501879875,459650896138308,521224621297733,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,21206896717,261707661021262,477245766996047,490440443531344,477245765029969,490439904563282,204533591281747,490441517404244,486042931925077,261711956512854,525629111111767,543221297156184,512434432610393,525628572143706,239722258862171,525630184984668,552018464051293,521231599505502,525629646016607,516831405510752,31947657313,33021464676,31947067493,31946543206,31945494631,33019236456,22281818219,66311589996,67385331821,65773604975,65772556400,67385397361,66311000178,66310475891,66309427316,67384742005,67384217718,67383169143,60941766776,60940718201,56645750906,302267762492004626020765819,274910391472252,266113224183933,266113223659646,266113222611071,274909317206144,274909316681857,274909315633282,257312835670147,257312834621572,257308539654277,547622564302982,556418657325191,538822176313480,266113761120393,266113760596106,547623101763723,547623101239436,547623100190861,560817239724176,543220758712465,543216463745170,274910928015507,274910927491220,274910926442645,270504289996950,556420267085975,560818315169944,560818314645657,560818313597082,552017925607579,552013630640284,3723878398533908715133967536286,290175846595386509626740896,295012731564574974149791906,2525699939344351588941450088612,2476109802223759500190707257509,2476109802223759511185823535271,3367337155829698736959615799464,311907879299243541086212266,23909610725211147210923,4026765485,6174249134,36780085424,38390698162,40538181812,44833149110,3490025656,4026896570,37853958332,38390829246,41612054720,45907022018,129756600832195,116561923903684,116561923379397,129756062912710,411266478346439,402469311058120,402469310533833,411265404080330,411265403556043,31289353326164871090380,33650536567599693697229,394124871286943072905269454,200133935993040,472847183614161,481643276636370,468448598134995,481643813507284,472846644646101,481642737668310,508035851194583,516831944216792,503637265715417,2525699939344351588937154597083,2337514919485463383937099796702,110874169569,3050428136091370625695794991330,2079954478262363281442927644906,111947714795,111947911405,3733767402735228284338795843822,473913975381508598435877103,494455678061052546466844913,3723878398829110705291095970034,295012731600610359648588020,113021456629,3050424500902124420003460845816,2337464144601039569515252420857,2416744296976998214624686018813,251485055297462513474867456,295010370147117758516138244,2387025268239992790898769662216,2416750342639168027681126224140,102286266637,113023684878,297423793991242605182685457,28042366043830084112659,229723062631056051436032276,478750269027835068952154389,484784271504135513069195543,3819501137640591641,308304126367774272855937309,2525627403204806843238224007454,113022505247,307095643360032216690594080,8600633083084024076584563507335461,308303240906006947791933734,24501764877506079494713451443851559,470287788290532664729211177,1938474340153056681989179226570437772316972,470277161668759962972721453,67797605706495997883648211980384342321,2139382857244862184151906390322,233348806621753069284561204,28484961770008722477366,233350725533615477018628408,111948763450,3050424501049752422387882791230,111950074175,102284038464,3773381483992414502928971338049,5397352080218443683328783474561547331010957636,114095001925,284125610047548079492993351,10385831768338971542009828030419273,302259054529800367040696652,2436495720376259463441191571791,2466273982050450724810612576592,36749283289814641971539,308303240906033336071000404,1822452069906183584195434549589,3733752895034952956849879781720,3763492480381408740881655828825,3050406367162458202950262493531,3733781915305984538622387294556,301058836456188620449812831,24989077542822864908519858592584032,70456386216624323759461067773664432484,372358007887384040822149478,2198811232685478125122112393575,115170382184,30506011840789780536677421177147754,479948568225676996370370924,297423793991242607867564398,24989077512599129068293976579412335,479958604479581744309408113,70457359891139638563532955323616924021,115168022902,116242682231,3773381483992360453135567294840,1911609144309554032844085170554,1938453072505124126963317885607733932200317,308312981777792938081489278,1911609144309572047243131654527,302259497341767518455140736,24502240263406274219370601326875009,22717170333583424789525594194350466,253228318989209752806616308309103350153,1911609144309427916661356007819,37930235220483615756684,3723878398533908723922275438990,3723878398533908688737902825872,116242878865,1911606725867618993227567108498,1911609144309554043844301951379,2436495720376259463445486866836,115169989013,3773381488715303467134850044311,84567298457,696981374102783336583550534367036677165466,5709671416650001142840271284790201343992959388,308312391481982579375706526,85080734083956028483959120700346536352,113021063585,2079965361398698948907810525602,33650104151658132509092,114094018981,2476107384224474260752938897830,302259202175810550217937320,241814238730091270764695977,1822468994867658184605565194666,2436488466673677744486849548715,372366714822651027402133932,116241764781,5397335743342004957008384139956039195459457454,11463922543632225742556658306125954070118666673,34831632655246777520563,25475944477188039748974511996178868,3050424501049698372594478256566,111949287863,2416744296976998197031158059448,285340734711801393967174074,287123632921345234632269049637967237565,2436545287220325404174139560382,489630011036498777707057600,3723878399124258614864468775363,9317956058027188911068416241286539404453251273538647953867,32470161148251430588877,454574999821002989960434127,2179007819572186580172700783056,299849025120701883803275729,3763492480381354750475570647506,114096771539,35420667275173707649493,36601258895891119215063,23909718829193849737689,2476109802223759500190170059226,34684040540910610682332,2476113429001218344082526769629,16772098722737419833344466591986353492928369118,23909772878986988360159,32321614270791040504289,34240472037204135481827,32026394321216353145317,37486702611429177889255,470287197922664710911758825,459410703171527897864081899,680637185043761743939122031412482794525164,30506011840789780536690616122511853,2416724951802412891149093474798,170826001016398964404366886536046186991,20852634759883396667092250922586608,170825270938805472972669362643043619313,51629138002004795868825791989526338978436178996456608138531314,20852842768868255083983525243261427,20852595140965845960645782653112820,170825270790222441276136739165202551285,170823972706115169062936444145883419126,170825352009016718703371402695264440823,170826001046124035556824969007305593336,170826406605177172797442622854322983417,170825270790222441276010530623496655354,170824459424518487088456659438740705787,30830530399284500837729461193282044,3763492480381408751883483222525,32174472690159508328958,34535655966782998516223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1422548830172741364305067754333679170184493668942040413305478835472865010977883378288298018924700482509724858289532190503337675037962263729340136923157851563358482103459468124070507271154588403817691279714950482616295990277103856954945617294258571829187339255704696281079137887792667968427177720422008649669468915294280049126616775278105350885188402427957783583247936601824802064550307959316501461306120283238545182250735974131141789792975400737052302581821689045775143715746819870607249005208435498518333983700041947407537217596680220181714983687436131809000799308458749299432374006204757805221018218793132236332031344880297983673715112337750742394903391786942687475748622930652077900199900150744061091737358580842472522289259531435763301929920247264446957584624057929210148822930777713286191466602431308442736146666692598185232347461692535979270640223302560232713063091791390290534119221164822876197769489361798885981688305792165544799510892810052043004772805246602917629105143562983066226675753395586686911828555672171523412132556237678989531590138138020134882907599117292724590001561356820596152499698752317615540856620679140739539882051851640496169313288324678980256025946709689289362000115690312349944913879720769376959726080147142866720466947188395793671341358421445421568044931047555080270256830686452740493180549028000484613591939274852882572409016308136417623650802151328811967209118134423087481238381897849081099564298495287270595923751350447013989894690647086958413156216102700899458831763143922582608227380459304441661769921483640453619940689776576723923660522265183038895831177929024363218678252299623114908107191016413653301250454969495056914690469723677615673229344337946543208354126344876192684063557994626968198503223714804252555690917015956923194207462271494501400872115497428521988202423203925825752656939327523970971073412489459323925990648812388080043219001910690499413464916703594609591105224968088188729881232383235653244818192650882396837689266809331729630043349383989074375560843453955140610123333184029928379826297843438223301507328536786133543738889912074574047719603557668563891331543009921397265797801976977692305695255334507247602706029806487979211534328831250263151429412066961619480181811445403582949369561695531868921827768878069361329481572458920533350380319422003987503315667629635740717243278334269904398097137476452642660520784433125150308461553920250804945628044223317756149763339881973969956857821190780114381424351658830094830304081783855420947861189012814051404194653540410148874905841313939067842271677868283983682150098895381178224490308614018347381253883620169431274092906025112902943960313281374425307834347356075766297862435360557236990698621982995524529718425233131697057275272593863684575157868182196953357049354795446962910149474747555822616059748432476450721318777020433721018544719961431259802472735506522323570667294999969916304915261353057218481993833865487003603866453237234474856161969428595925893311941880608051283977007862130453906748656905730520797263204135211690461749581407352974936612058039321108460747276609413450885727242256399661505636694327944751731303675266410298086069634462104677240850586026575535108416323199793798378679077682220628524939157402702952310956479973442434020115864434771500374409532977724346219038170660737864475494538473688847066691046485957181910677785019111778735504494028418062974285051120544692311912253830321812894009433229393901334843222566346443977457069925756505486624066318058049099476265969714219655729206237897774454318983391982199715443926507582903141631994681082300264472532946852827910168405506342444934275680899060048948879193722077544876558097659891558428446460649932701882742237070466827158239426271186351849059463303980221130111062467403586864802203421421802573963889156940811585948042331188181824195026216073650821872997753247132948780748562085227631763449299268265100481664284009331851144698205366882145879674379201591194348516277629361749161498130368348027608244188884577745210120258351745700483982036200175060337104609532547920503011896676781251806237004622216339117242183986340183633597150179044501937041044310714729727874451281557596058486083780547570415407254134028368440753859336388791860041153883668650474469307907352779842609949251798441298668349480767210644042248754096378939729799541251944832923550811267196015752427601922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33945143970446965805568,27451890065298370400770,34535655962384952005123,29517817271173190390276,31583672463447323906565,30108185121534821667335,302259202175839138057458184,336094070185633119124132361,324003336069812544786797066,285340291935918021595533835,308303831273901288814711309,253902021276796855387787791,297422908529495076428681744,308303240906033340366492177,279289906697023172663087634,1267801729533547841065361478163,3723878398533908715125376586260,35049271596843900279592537636475415,236630168396478300677392952305434890776,696981374102595161235098419262847787504153,493256788495342665231176218,493257378863210619048628763,115168219676,113023029789,475112864947218479671546399,475123491568991181428036129,489630601404366731524510243,20852634759883396667129634317931044,20852634759883396667112042131886629,20852634759883396667081255806308902,20852634759883396667147226503975463,20852634759883396667098847992353320,20852634759883396667103246038864425,20852634759883396667164818690019882,20852832849634561675385886930899500,170824783952964785497684410686248915501,20852694200350161712795098228986414,170825919926375841604671011006010888751,170824783952964785497071921136925413937,30255578934535570723378,34682797512225863111219,4863988760683450934,2545438069134641808685663785529,2545438066773206365671708430908,2545438069134389607106531037759,19797969280834683930489893802906180,295012731564541987458781765,1399393970226253510685665258281383797199431,3733896767833694501869481628233,291385954105665107338072650,170822998853280874472238684688670659151,2416735833167861145145346495058,422945898463389414567943412215501099218371179429197026741607469657,37487134913011061199450,170824783814302202027776018454245020251,308312981777792936201654876,252573927969500865507000674673435218526,3773396000105323926129932505695,167502525477800362327216208234809528930,295011698492852656843919972,2179007819572222628763344966245,2416739461273719753907621892712,27156778182317086839402,20852813059522141571217234651484779,11463868093799597546948432824960198767797604974,2476164203885642158507327033967,2476109802223759500195002421872,2436525944407211570107343934067,264782796933714012697236085,2416739461273719729718365950582,2179001772729533281170834887289,277154422952952319775224271699651990142,85080409565402373451361176314947867281,2179022327420179975438831587987,696978715322273223973710376501422668944021,170826406704209957350385671105985122968,31583672470044662272670,28484961778804815499936,3763492480381300674281539539620,10385831797359241744817104956592806,36601637270827585770152,24795162489736195117737,34535493832798366831274,33649960036439988277937,20852664489789661387284323191231155,146231631894184049878747856996625683126,3060328028448395935792596390584,2337458098201018016701543387833,11463868085159615465401709646412531873185534655,2268127411667122595333709861568,1125473186273193690495435806302118689965776031868654276,9612937585880030404177053209725538007038655396531092525771,11463857195457231697078797728040768762885444300,1399408595060958116970391200742405182067406,2129510769002213370487967945423,658856453806637001160085835856969646346960,170824702932277183606006098201398481618,37045314008291889779413,5397357526731373475494443725714463767805498070,696981373615817330747753549064081286959831,295012731672674566862410456,32911838036754411623130,2337507670653596706381431476956,295010370201160965587342045,85080409585200949090504828480282989286,299849025210844260129280743,1350402617231220314772453588674158735266536,302259054529806964110562025,170824783814302197895669317146286494451,20852763483885194099946247658410741,34831632655242214118135,2436495720228595419067758449401,11463927984826295944974664734172373524667699972,93912453433873065707850454872818892547041260999429,1399393971362068431561950394213674857796358,29518339723916216668935,286547741313379242513240849,85080409585228759254296400410623382294,3109856503562993133419739550493,308303683537808117436683038,10225193418219527299371861103900852836386578946086748230450,308303683537812519241290547,28042438110221288936245,227305653569584767202825015,20852664483744589567392990707061560,168822178809387606603971444087015478074,31879811277092125315900,295009779833293012843762493,285334978570979689565918015,85080734113695610434880810926968804162,1399398625283003033036583386045108710806339,264782796933714014039348037,2416720116099134423836301366086,85080734133484510092530887390011888457,85080734113695610434880810926969328460,259947093583189105867264846,3050424501049752422387882267471,696981373615817302942164531988236096934737,290175846667452899757822803,3109856503120091105275994411860,3060338901548675894280029442901,769325702426933169948893115651358717445613683874468696,2287990063768852693607158780762,290175255597023407560463195,301058541308287839143498589,229723062631075845329589086,170826406605177173240164480623352222559,769333741132067734742934864104985071365773180127417186,36602375944750834127716,2436487257009826217531498337127,167500902667128020416826783050263827306,3050424501049698372593137062764,3050424501049698372587767829359,18243686561005654557808087485114705637470835572,3423140386208715638,24989127097901136785827552086332279,3763488853161210035830299431801,261155133526676654541411195,222466703393909317098967933,1399406600569729231646755105123259792233342,233349840089919731243094911,11463829971538650036137252274823568574457058181,11463829954922813162415912779651084178492494727,23909772878988867474312,27599482034482358162313,2416716488878863553430177354635,34241282748907394601869,93910089309850802273697317331514181044092859323282,2297837972757563686720450597780,769327162991922871618693472284439634605898170155668375,299849025120701883803276186,37929982891361134187420,36749391391605303514013,170821457083133404721810896113284682655,44214974365898902536844484252674918008472383722401,2387032521352044518912463147938,222468326869545973668156323,93912587309132961585564942426718875447342034064293,3050387024349290319090063020966,37635789863667294770090,297423794045288006176936875,2466271568626570575564973413292,302264220284781517201019821,2416744297419774144188357186478,170826001046105898570045399622252762032,2436525943521749829172438274993,35049241881443712377145271124759474,769334107042776641935588743584929960815432774102553526,36159095574643086365626,296215310875440560202355645,1399385994290064278425526326123257749050303,696981373615926269470767868599715203158978,284125314881608709078586307,33797732162838648165320,3723878398533872664338930373578,459410703171492704633394124,264782501767774641478079438,2268154009510857614275298366416,422945697130189381409641621150298610400806262294316868438905197552,170826406733930190437661512869715907570,3464771154907856523155259849318156764979868262041973369501187405124607]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11069150755087867453067472083445984180777911918509982307958359602922506626557020193736797099210433605091185532795084746267098048131503295621308775061557570914761915172143235514116144604871185289506157033694791936149638796220749215199444396739149555504728858949014685146889027193405626897903054019909996469469969009778170774561938582506778439732870262163578538612548752730702984083972972986890417168859602466677314428415437316270979166769378933903447408738269531416247731642099179064604752299776920001372061709850421231926298144409611352310845553897058527135576862963128768994672773492056938214184167371048522505676532135588913932511449074570867196918818577839467632559522802126311408134821188730118975804343454861495358670335906276361529944035595239946195286907886112882828635691953984159123167772190011227756205810024422344789902941763669264442898896503898153040323847897666854959010822197164025966945336777311702877464902108438900526681267977218433479542121812951154348704751671787548734881905352749771363247080447637779052297709099565926716084267793564414755066091906800542917791713423189689837806213779379958069956630947338061007404872623764106320244559276390151989358366989258351757322632232526288270159507787274043942184076541873137392481545696415983799430121013101133651974549448094209624689846580924729451972559953687858615157530517252853668406284113301703518772695752028112700366839862035533656375503939725696533136963756044033792121990860971020984935582146018018190202239746802750066963404118914728995014025803951339213416889934140906436541869133034173623504588277112496121987116927989336821765572095364620700247126310127880247716020976433272089257386468453353713217450325882667929307613552782262317291355173651125449942162724253146182484872176631610849585172212496131668161329540540968136653755985811401725552412520274654326306868990427177935857384884990203455709831250337466013082976657642592661625536281152243560910251324844953826675639417334644132346453063071438382748080392428151764732898051729349386550499886765663489693539471311419720358200282521368718242681861449377339925383015716311405230922420078211070537755347115177142186216481218696998384581959605069846908236118800669786563651601216916699151041855220764244931502354158193627962242450442909401209685657590520067781665409481916211102475778088960125707572660320910507305712217800823778171265101108693336124585672080309505978729677900906114697949665473744795765530209391127654412615495556397141722010346567506688953574867453730968061889592849053676363997857257828847948820640337806780083754434421729844086227966598706921819383598627723438816070074981722156445489289023628733368091925659511430335487468981355365194238385389205594021281082179768877267981045693122478569828407210340797881696355887151846503131847424022242697143957643837433881801141757706811556378586507159917796920393103750372500980313545045880149725376231904004075567595605811218107097969321771193061031807878540202050237212065714030629781095365883578019070120219419389783067249774280705536584677473778533332538714146177433672910797980028437917160767866581432366305467545984500832235023054037691880094326392502404752900980024322467979652731066131961593482997199419336392983332781221036073277430502914088440704131944436981435448725734405277418929957263057557723105602332631098580891904317322384702640594729946035708194088088269162518654738898071720132772036454624517941467386756136170923855241383730457349884988777485079779836731210041665427170293447906568665205431150426563614386342766760080207609207523591849342732518938028042970566020680891684540284936632908055632196091907767781908558533594431590653496770509443727756252480130577683591424084508559057211509631111670568945043311955186)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [19959713518990767974763075358463043,93912364209112207964205989611036425678152447563038,11463966088474562781881611374985634601875707173,3723878398533602450560311924006,2069166696128345225447508863867476994954535,243021246520722781740602671,85080734083975374691255843334925358387,924931777783629687219590047155542843048823326352020806,15416473566350498960768513977292105,22717170333583424771511195684869451,308303831273912283930989902,2386996253282290156061313078609,3882326258719940343936451810643,19148456740462739556785849406526806,37192960029470452225368,20852694206391100867521176774645083,33945143977044304172380,3549205980934083934,4594082886394811743,29518339688731844580706,170825352048617498677074500624997422435,20852624863617375369780105043252581,170821457083122523651564601502330262886,37634745028553745962343,1399404607376980681464435450022762812806504,459410703171512495842432361,276876482798848542256010602,276871021877967608932832619,291385954105702490733385070,459410703171527889005483377,297424236767143568129856882,259946208121428378947196278,279289021235282238562309495,454574999820965605759784312,411053227052551430178739579,1267801730861713414372449490300,2337507670653596717376547755389,1399405271585241204220539966542559162406270,3050430545678850488933465331071,11463633948291052547760478501864616013415847296,1399393305044288718534255958788545611044228,10385792185696870026159227760055686,10385792185693475230774514389128583,10385831803403870788840456084297096,20608176124192823071773857920718217,93911828909537740472276991656659999688183116207498,10385831800987052239343518724789643,10385792185695836269885367168308621,85080734083962073113039159651401110934,169496854308714830139764693340192052631,2047375332365407684828060050250197219022232,51629137996013369371277303272934062368126972662739943483250073,1248192555934793988723529972610682611881254232887858586,2337514925536680037839022495139,28485195987986680092068,1911609143571648241102979339685,93911918145185642143470402429705160279913045431720,146890079366030557442249367263327884713,170824378393916485584163244338954376618,170823566760749778637886283241116669356,297424236695074984881853871,265991427046897935565854129,1267796893830737750308275656114,1399369376425068478863615097936123897845171,16308968923225959535192349040285111,1350389322679107626046644106750268573062591,11463857194128003711181685690989112757969229249,2337464144601003531920529036738,93912364214548750385975306398644553774109623326151,11463764620708120983031081375606664778648917450,308304569071606643158717899,15659882301934459951446084327216588,268410017024282097609381327,1911606725719918924455430034897,769334107042776641935588743584930698685195722484618706,299849025319003227543573971,308308849382854663074551252,2436525943521749829174854391253,85080409416844729344488270072202434008,37272306354354142867972021413906551431710042625498,631635859755516942799583328910709858899419,37634727007558166058460,11463857184823407740719917496415591367311889886,32322569069099636364767,275666375576688145007285730,308312981777786339131889123,297422760703314519340652005,1822452069906255648387078723047,225993748123297664182642430146966754792,3050424501049698372592063321578,93912854885404910494191041048967809200414971663853,85080734143383198392956350007671035374,2476107384224474260752938997231,2525699947904541684425098728944,769334107221155375615945319268605166382438268949501431,422944090461909243345695749145297928324718561282516273088270177787,6302382007352962235380901280375262042936373537784148268543]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 28337718941965727297789837471243064213109646518900079283824585888538082606169760779894272247646083822288663558599618233467950414206490083294290503308236055513528319925499644892431053485785685942242553583965175158448644478713481866844066849056015077437291375381731552596987632057540596602217636437039669203574079142603830090148843949452469991059514943227864819284665559273674079733723190761021973485791035994325704357915393599125926081279111154114048116540308578104007612106796451343156281464056699789367476204851729802010874000682619183097881730551752725067758860267435845371453386874981150712859587218101098313305768777148937864728707298061405016296997767747805458683510085656572124617733392621299945824833784026067120318767108414182459538715889960407168590105373010581499556544415822783376392007713244652262655572489797791644541685358618729186748071489334776015802822746317048830776050050940671034915416638946147097851183849877380283714001900508476369359111017920569486585073421883474845017533562558733726850735616681573169728724169691231391974720205876973309790246263528589202999917308456394382971587374359724083072174605698935333239085286176606022332957282915810422846075840739602278021889538750906861835127554690921741468919049081205953565879127542881550798287266543539809277998331362983145361560802608773929762276154328233374252535881219597502522268913073401599755464230192415869438903209485631065223938254430983098498337665502013211817140786491205895938050865518407019225257882760605029546997052465719261810915777355239816111428596348508902015591905694048833929021977702306332755742636660364190164191020197245701305517101288250745127593457900357770613683766071531766653922404144411396271617024680919702741538267778151448679116870355355336596061048625797724959703440522539380737320359257520557313584727873835884131823472704332845392442448392146288427799423295431984425915645131312402821269004630567213217633651617115226613596729158131543997358860670076165758707757849367302114979572106984470280216750048973948711973476290617843099532847208040867582068786691420111521999865783285152700752002750248983264868363743567511416336166640504700884383759853444941945684164072516988407493694604359739124502455499524837490257337515530461433338692978932516060004998605051851053654137624447574021854199878971870328942088321578124521474875220520399251928886681766977137195690842453758319341665670173945304391000720478087948288949120440347244739985427848417178170894336773892331298008678698370728575964419165417343794087628058318119692495317155693777618249464848130863657113149619350516850449256199396678789493496644130091934957783990416049258237498176617193913909646039477456600484121548518767056178143776930441238687339578547742655417609077219913953330924713442808355294776377593138929425264853173797773737229030310025452856185108487517501586148959616120126165306543393001729893254391721120747966348764594386941951378105895994380964119841996379225169832413148866301909255177516157897693915704719872628849759235109351631958503136849242675754106435316167860331066284938410340523976640167608406435985592138506235454731900677698880287824603982149035968171021926338015526343798523175603128411985868594683982032654597860725733461156989585749089351511034347859755116)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1911606725719864881259901588994,305895130102515090966091270,4278471909355921905637561996808,302264220266753909519619593,37929982871566163482123,6302385006355704700930883445079350763845807732907992159756,297424236767145775206176269,170825027450835677736083443647644177934,3464772800613820625136893801922483094002934040107622660706205208942099,302259202175839142352950804,2693850619857224027070871639574,301050571432061099081242136,3050406367162458202950262363674,3723878398533872686337485444636,3109815400085126236027799541277,2466271568626570575566047319589,618761341170174692034650452898950002004255292909788276915355915814,6302328132018105295412276182700982764484737619708687685162,5068892906866071077147856331660556430905208028349051559292235438757423,3723878398533530359980925163056,2198811232685460106325556401713,11463857195457231706982317894749858372402026036,297424236767143569740568117,233349692191672781339006520,2436499347153718307328715691579,1911606725719900918852208072253,93910088972240842071570196264069989714530190628414,258555697408770453035780097896219809344,271183363368727153829663460010569897538,263207995394017658592240617648887830083,269189521375049780020307749420149380676,261214153400340284782884907058467313222,271847977366619611764818168499023255111,263872609391910116527395326137341187656,93910088972240842396128364004344144476841688831562,1224313086570467260450058652076638755986397139533239884,769311448860667763630628801310032938330435403949217364,51627617395228757572232328582159811211863137674670547751016021,37931063882815051929176,769311448860645985558577825027659139764003262890710623,2139382853850607218198875575909,11463633945631866310207080784678558623432447597,31732093114755835893358,2386991416988733892787251746416,6302310160297712620384547936814663640824500129540704048756,3549170796561995381,302264220284781517737891446,27156904261108635735672,1399396630304837836720286611782170096178809,769321316985362649000770956722915935852828350838478474,2525631030572381333703854167696,93910088972240840610721661291432236353026235963029,229721881895335532666099351,3763488853161210035821440046753,1285058431381456079921341849630519538652835,304685909207077049893131972,37635645818847963879115,36601366995456180787004,93910089320723221204747877831099669772979683202881,11463971549606323031664884470957399927558772550,769330816746016195551458500065889103193656458684667722,20852842760404739869677369628596044,285334978318753916881770325,233349839945800144047216471,11463938845279903304552854598171637706984527724,170826000649927606641804409332288722825,170826000649927605166064883435524593556,1911601890016640474734555731861,2466209907948813317560314271639,307100955734112666447189913,307092691448610669678827420,15416453767772203485967539201742752,93912185841260913882519003666497043619533771413409,31436548886215157979065,2337507670653596726175056697274,13738500533282650768622102860910267494333978555,308303683627880109984094140,83767947756389665498435372747157940797608384149447327982229439,769311448860645985558821184223874075644107049998096323,506867031272326693030305965208359226963170216175771529517522425796,51627617395233507898672016456413611256040215811865634169624520,506867031272326694491629180241460939479853544118682370905022339019,3763492480381156550302202992588,20122368936631224314107737525557197,209169109764028547329693647,291385805829104797376518097,6302259276656707187873867099839333400699341200544752998354,769327164196179445891985721774483711147405281261524947,5709671415984170200341370955048542657315903447,4165734693516524644027973229377821683234605023582738350786380789127145,422944090363808574816821085868647243570874239671763248142609815530,11463966088473102418651782513342916290602866669,422945697424464447870011642112783308508581083661989898477719001087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1197865393612031467310261848067765651479878892733191736222196384975292685394624045158923176531291483376271201709573361834303769894476863446786542519178070515368254369169872681531896323156795238289066424350050986559837343580726113721387213121374444267780642445549253827909256756051679301552588190267600184385189878187287278151542796336967479915141617827235371066984264070888337811469159092823779287452408560942902140241489327458023138327608429857724449537613933791059015947675255757356020370838897348579850549181080596298364063267247295295958508945913180510804832991819261034932540503712881697301815224896858233546831878176058375920643417347996986343726028979431065872329065235093350761223472707122175423024106564524023150767367397054243160664649832229321750919463674037579598809560464535036842454149156291718325330694889581379400018058709303837273961699015259056609792872224560214043010321499690179316779409511918616814972324912937497114636667469527786110425341625569498920256315688112627346453434373787785634680956905031100485821555558243916659963901529141244892734282018328267208267880580281984970948185800248064836891742002009698824851730077340179320068004348334494699606280655062210848055574675318457106888314674721228322468174421075669567893162255103003891023365950143651460014934431427981267603558880783272387395377534459500405068269293389950740912776613127929660849769902411443713512680695408920285901407486795405746603232260876813433125071177883255615637281558952880952463718168318082984773013162160481253399680861807100134926185543873532777055309827859664956921577406585196554664763851698207943204688387036280011430280868512994002820736019218383867289446884763270784312282604587978358117292274557076036536931496889090086185232298483622329687705232065694757917885091290948355917439948259583161138145248107658856691362878253021271458470743904667118930527296885832745820502781867668023293911700603977048046319380509138304445642380961984013795201832087414873245077730923273495618974683120979957030399195154839232819619031818438451578841266412153790308878356672658503093270263442784771923957720482714026776654389769042106520644790765188138987557723903150992135348671851966219632054600935782318082414875782214300712500322210821670190662410404509912082947667418769300414288615857969048790058675509139560403816808705261576573815574254873864619175534947387850773147843009436436543966700115839467476165966774050461842438332124664562417212756428651021708987605921611920068864611454966415900869457519263352884754253444277843982819482840519895447630907337581908737804105283911659520346395926099193375568993997312558296249336442061941651237981338983985146615467197214684550849287083529710440050538782078403970867262871064432723974379439084482857027767671805504485896983991328474572732996860336617208647086324915166838470609890669511198365911183525056703555938829273248503517713658062477295671264662884061407607019392721738968159906123046221529507319241425741728233397873576470118703016225828207801611983889896241911009747498837997459881192965185479086813545695314589406868186149017221089609814105747735572057638023289068559865408046230842936709253923505358281977683859623486360792773882925882908123407045356561951032954620710117390410814273453753010405852542419847734729255981956506705610928568091744067092061768322151874618)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2337507665930563710560560650306,6302310167605354644178024414075844017709661303653233334444,233350430385732287898359986,11463868087151429119065378897129650931308861656,459410260377588336681720025,276877515942624056627042525,10225579560106160339164474212299553319872926703358390245598,61873416903360192198685202666193962338846948329494460657506527,93911472124837153579370715777804326466356250319072,31731696813386354170081,28485069849815329577186,259946208121448173377919203,301054999191141112865396964,233349692371847553833801957,1267801733813949064304158611686,11463846302433806200082766129960269947984156903,11463911647283783006100501269365788054725859560,1990840932863155208015122634985,1911605516941799369802299381994,11463971543628529113058011816280601013656230123,1399369378128889930445200291098454715275500,1881891329073755308344841181421,149452281075496491754117922916832314842777693395182,10385792165142178875053005404936432,71786750255154611560057517348058437873,7577427265489904391921251279887312280823206371980789094645,51628917292713528853170181142261150307037314179685197215701238,11463922511726859145633257483662240300024731896,7552907336835960939975492971129510012530297748342270269691,75532390279562340336261038953968233330624972332715475900504317,307095643288031797257181438,2545513032424336043826134096162,1350402617231150981663492685019304260933985,10884026937243897532069148304969246812118620517,307091953344616541686766008,290166991869980946915301818,769322778486972757313767577861766088606252384359455165,1399406597324206946356106803579930067605951,4468072241212070337,308312391463996776758843842,11463971549606323041585331222562701004460530115,307103760557867024076675542,1267801731894731082500184087011,308304126367774267755043304,6302364048420842675124248737419650161026970007810720045550,769322778486972757313361909825175578415379217194326515,32321992601750800538100,1047162827238329526888108356389156039713764339429137071159346533688932878046829682269388675583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2363406242807963263591454720993895915519763687617718227398252717635375159393580960255465532867217922842243440985185860958353970655885659150604893065587425301533459846527477769633330328777546950699594623468510692510559248061084402710074522111309430888448984860415082914809503895847925791182493880598566081867397355377205955011497362396733523150436675028427259597127146242530460216634297555081164936539909724063171228557250619267968199296368394194525372594273219879674655088228799004688489190431711604267348644147395292105729700908176508026482184564537382383806059734153142879749414396046105809676859476321473054640216419648888813776104333216237046557322589936972247384900780531050401500326729411848879641419622765426349152292323881771121264734457887461413193196978762983105668695012403997211158873703610581632753109051406333171744777175450127045021009047340022958142058593437048029413341510713135819795792162641345850009717708854219942375887962802690534489512304251971483788700926729993495501207338786658323914505350311137827364932441852029511174696554445014058862434990171711459726213882756246479749943697732138336383353315857078523417021262485038044012661142447195679883435283593823960582592565946640866863596727071750067007694374796362988545740127445963122875682269162145506901607302410833293551809734901373168042767257908331734618481151165118155765744707679545337276556393811207552807493555425592245937712057832667223732859929222329398861763040309931808340365873565691145857259518963079464307220471432430873759244933852163224069631844410488743584798415967898391827277051382907980810178260623929462685348006848434329243698616634928232707415646339675776399608777170990680258822444005715483167451823036494496865497937413622916584311032404495347800143100589477265719311110446277988589499729765381818759263710157868780188896727718632175016489400685247310081425843615349279631056051421898141371610149737296191219937749481070646016679443246602431193762964923966543448294941979961592725254268125843997882240549308565068549915593772726837311344002922884258669074706339477373849597333702766969746835983191231541040016926099054205382701460256369450394267959322405943731058119164728438969222994022094440044450149558990884406104780305534936354308728256479593594653370034127858212934969105603443468499687430714125858148347635805133106134453038749321182771008597482601272798353335604840103205533504965514843124620531248706935540394860490601694325875520446872534803765590611026774165709729096320928600543805182402667115714302841598693602681041301782047568361963411548243187945726193647507259866461515807725075121972595134345686729109185176851673445519081820546323512230597502924740005157436927962079991839695439948306310899274712251552381704740804320823538816205784598729192853149350217668497390934782349274066661117777879578109678997539753006997566609360794379652986628256352719430425975349904973135233462826440440768171509836453418687286725201659243247597727824679121028565638404906738733470655103194424224709030955950554698724673176662657122690976540885170604727980723860165533505461874829430056)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2179007819572727036320462281305,1399396629006763639013607322696792195734107,11463857184823407760528169559828704795060345482,1399389981974259639743398856490191353977491,85080409486188720408187519901994621592,168830454864505578771565722400439573147,217632033277260507711707804,769324606300705171771704462887734179891073171221650124,93911694990725691827946010651390812944560974994139,10884026937243897532080031589239174628882160350,164843095772086630362388716330688977631,1911601890016730553324172909280,259947093583189105867463393,222469359995307095705197282,422945898193619302214134911979632293381363930027555855005214317292,2297893584083135722607916260080,2109692848188682590625582422770,308304569143664237196778227,2139382855178826843498389609208,11463802732333134830126216605955282847273753576,19554580365583336731077541856844777,307103759260823715799800811,299849023751484437014682605,2416739461273719729719708130286,2297839181092961383599183141872,93912587276452558916675596045824745178531362413554,93912364209112207964255507212607300454994104818675,93912542587829272159567666489828058695743667969017,304671740017731695132974076,93912185775906095588329102129775149447378493938686,304685907117039565506124799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 40629824824861598508742339750972377987371265043440908142569790821055691748929363203891731864833536103937864378730521494164377721496452969853191063530923477793593393681699819785701076988836793065257256827403156133888294512442904988470584477889721296760925561923216149546303192324274463772664443728507444082401176587938501819249395523953380395113647193846180832934274072148161946660738821681330145405311614633704793417191255968303538992939556806326716199472312465360002014915290383247874222354781972429956117286438602753842239560866114014753499866389230986147007605746657032982250775221397091217842316094534972522990693005942888988524645909737217761347809811745880309025271261689151622948747571588292407337037693305180570185942776495683685412040392616387136137536596049413562545548235554943292008978880958070420345686106343973313732696340961326846401291091454975381622770901360376936836102356066479863344303363762261521341148514912298724710086506498639090260554680728589733436092972766424383150942640328877337568880606921124398686676815432012307294209758555676341391361085175803723130993338905363899846872753568808923169757973765889801225473733013832563472411793529434637931624610895490178074252334005207729500842230944381150325841136110956803762330329882800802043020798208081086844718630623128176747413166359133175233395706347362120188295604844656910799241754826106622500995518061023875485618105186326404897386337128372275798852669794583685093999836010013343148279262969652265408328182558166818225567634795599315756249788676296898263975005342254179689545754725104486511023619436543280812525981269545423297594126627675609869034256948885491555218156408891532087104362743839225472652749192035293101110460837903813273207322945544713786718049959328601910463721099894313181143092156677251774159531273286791890333813777683674062853198823587171025040918177325970222934068300106776944321684113033511661512180205879556742466435420672634704599028538309330697668696420862909732938131531560817153861327411514658458910586017112772028881619162844283647314911156956471003793836530007351761103950843384040468138391403530942267788314122385499263230663104964709624757852346651298497132170157460269819191419367716105127438102827979417831488479528201169730292882075982892903156541958271848418322539802591371813805121933357359096207729316069508749691011679066385237813870298101978048642087443367972129324943069109716287923490960560861436733334574627221578970391762662060531435518044060389472029183897768089762957995211850344170152788794278233125323196501511828818190801550625428833052777987250597142904747549814770564908289860781789203084002901421891569192832729901570620491031776464450992381395373016535938563213483548089952107284773768552068335942147024229508369568015249962677789396903810593946784336653985825678655534282838039353833306720909771902330138999702101085841709884316049307382822879427431013399458195170452874130772979147481836999949030701159777870785840219375915863648109208)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [307091952876231185323957249,1399389981974259622818141675503048671796247,3723878398533872699523302988847,297423793991242609478179900,137397033346522067257885033754498337612918575733823,3723878398533656460770491014220,93912854885394941284222652970404428767744535043182,35130282314424964280267602222423165,2139393737577238715814478748813,295009337021345648611597454,3109856503562993133414639049873,2268149173217463502580470619286,18824027328158990782277870131092631,33832327020622881016240913838120109,2337507670653596796545680415920,3763488853013203726672420576433,51629137996011175736038973716283206056918712829017555165945013,170822025297645291357303330619300256963,6302385006355927877164916180263436919613388754323838246204,1399389981974259622818141675503047597759814,10385831774383895787981550281203016,20852228680489152887799075063602505,3050435389646270299072333749578,372367009952535209028394334,1399397957342283870468608160621148304186723,11463868094462183145402435325790952055698234724,1399397292728305799560919551918734505811301,304684728561435147316403558,1399397957342283870467722716905610245709159,275661653156333624854224232,20852585212052923296474225601551721,20852585212053514168745336610626922,20852704107498876569853949463895403,2545496100378230646274426019180,2545438069577129441886914092397,20852644633178056306231537000914286,2545438069577669873842198551919,20852704107495334794991797229985136,20852704107499762013569487522372977,2545438071348233045745144831346,2545438071348773477700429290867,2545438069577561787451141660020,20852347527564200055955915634253173,20852228641796737825966252130442614,20852228678068940173414772948475255,20852228641797328265891798911950200,20852585212052923836906180886011257,11463857195457231697063081249501742845727743355,167502525477800362327216208232658148732,31561974781344049442844250231414144,33184567549636183076760030334295425,32211011888660902896410562272566658,2545438069576787137511191616899,34535493830598265838980,20852664483744589567289632853728645,290175845820747581702446470,11463633948291052468522644138087283447712587144,1399397292728285991310036568300835629833609,11463829962898668063514745738413581557428526474,170824378057159314508242491768835546507,1399397957342283862005241979603206022765964,170821457291131511461802813740052520335,170825027450835677735759120699038768528,170824945964605244507786278550206029201,170826406298097914730220634518773308818,11463868090476689905894650609098262700851862931,1399401283819767680699041846969487032982932,11463868090474499158048896632682972721918123413,168830454864452385740336607405479992726,1399396629006763639012131475016330893467031,1263279692931679371525645197321452721184152,217631442927400352914775449,11463633907744243238613484044364286664187714970,11463895289137343250910359780192313616736066971,93912230208613115911457661274706857523517280624028,163510703383652418382148109888631774621,1399369373503935967611038601865668817329568,1399369373503935963981899455262824499125665,33103437911221576395213793166368162,31805363696587869488081169084063139,33103437911221576395222590333263268,32129882250246296214873122271534501,31886493335002476169785755256102311,152373009325655703830189618649200996274116087913897,1399369373503935968818193101589293941530026,11463633907744973682740000263268581778897149356,112912465117721325038690139053572897272314330914222,769311448860596978250627645581923608559880702055816624,9220262485298137248078740431352704793277810414058589003186,1125520322912370269540861829429391522711516258549538228,11463633907744973682743626597212892577237441974,112547089708387269675366475747965425400046116707768,924978914244362205016269543514614148223942684983991738,93910088972249483595263447431925826172343294926268,93910088972249482865066977838239520768373502909885,1399369373503935972447332176143341388701119,37930991825221014003137,3050356800613450082207563685315,307102727702548385249893828,93912810196771654770434265654271916268998117465543,310731422901973498258267593,37488323995254350781898,11463944289798098696786924004064833725720600012,307098446130153937917877709,2139382857244862179753859849678,20852595140965845960674369955438031,20852595140965845960643583629860304,20852595140965845960709554327526865,34093528557769791249880,32322316867520503619033,170825351989209674975572260088532442586,11463802732333459596299319831585028354376113627,233349692479940542497463772,1238086333625758402057611091421,10385792173607021534202577307344350,11463633907745298290437432547842510275895664097,11463971512387533541126174690678734371631406562,164842852383184686497463024529152024035,166837667982018872508696036822754434532,86783874652470773016514034385796991782665860548852341889867239,3763492480380958365525487558120,11463835416721702726001402017780779377877327340,6302199389797385810604668159575502567608249784820902960623,170823485631111362112527031004204375540,93912230322951313942294567779563439139372611935735,2545438067363538180638177238521,301058541290275639657799163,1355828523881545564967760753184429538680319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1833996953646449407443585937426093822810893704724449661757142054873775978729125680205365414513261656835099897109198445653923698753729074030140986053841558532680087252720003718986044143536921681195261595368245505621696566872664205994753899001432461048293443848831167883164440382605737181465936699793920044426199687458336007086860316833902194470266099305980285157767723085930850968885008786571616334622720237022229350169391959241396321323797130632608188800282031538974054246214382914806018420771010555112099160027111101978066793067966830145261487484369585687213396074869504670430762306332347876794684993409377785479203121652816137775496063842954321538734767191546328529813075101401064512699814631533694530002713559491657483882858695684069223957830824977012396269706121894103244756833138667045669260815994305425146271447217774398823787832258015870709065261401577744419054291782613598738321923704569171516437144599845963272940112358357499268366964976169138548370230243850358600632807308247849261001404019330908273296195635186561483231460518812650211385859342162076173132250661895419665291466080674673606589648561708221713361612729264731236276204881096755692476826098799408772064004441448942640332084920666766996889464518043303535874568099209834217900841554790858065946495836171154713202375027640224478576996839531991850419731046892184124283620271466512288594141875194373839905144286168394966410123375189130741338522081993652216378543084027615915494366214917244389509981022458459418022738139881010409175528284417400784827237722475831915068899758949794009372637032583377551093744266669495730261290792203537622898862590743672914278081690713592387081416056373291023932367940965233015161869621399661540822543986997624009105971805957098095377075070555194960336574277560881173164781438750712022298709746722211522168868757223362470566490125571193150965033398469672965771014759628662105410045473075871888027269359995721455969367206799734892812801798120689340187069446845634095202449366270385330333754386542194404219355581477109522037064932798038326811371915838836918461759265550439025849962422806873878756621380681725995594407811685862788171159510247343326096857974759760978470037900654081158801097894548025440567341443355087993277787065768378898305059908771760914738786660549950628063841884365577180210434262223702252724695921957871944335622415866081235339149431533773184920676553519505633483541660952454652866749059810951628318090069649827547201796635614856532740296319599522248558065895425260728414344857856553619968178450480929744751152508122602470096521216001167142898823046414777961285930317159827350160267783295025981680467095830170828924102212055267965975693824446187015831203682102474315451387281978646567925756278748179547268807709667603591121389918739959110915174458849124728263559343569569505044290415142063589149205405939088075405423602472843123603501759190106952333572217228671305959695133171425393571080200356149025751077666030372524237992256249826174443343919654073735796413694609802712356677038799289514602602176122961950146213795121392920112462182313526251916472319028209563937566021345379880146050026618320182956504421986702448992125711916279785663167512798934706664902193462856588965347394593409420481869587731444724039830614039907501778970305456551842759131112805656135202253145204789152393825153214708070223121536755408412324853891420663860988213178273416854527604925020799315784285532063892167823414348702263515263755917570069849546130200027715095724332917625575740396431728511901499837)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170821457360448900106866421359355239942,10142403199118309083605799151836680,20852228647842104973959529380716048,1911609144161980080254408760849,2545438067363538180638177238546,170824783952951482000195708604049137171,2545482805293682368240745455126,304684728399037254392520215,2545503354966454357901446749721,422939670229683240286745689463464876472540880215547215143584439855,93912810322016169318052119310905427723106527223371,2545487641587328694710187859532,769321316985362658305934894107352064345505410286231118,20852704107497253256375463023353424,9220262485298137248078740106754920552714292674760295489105,3109815400085126236027799707219,170824459256134461753477123362484919892,1399369378534419259720951995725502907555415,11463895289136937493762636704810284571004771928,769328989868936864816316640774462760975264440408088154,276875449727126210991496797,51628377713586207999244119004936808614246770285783153204665951,2773112635984218767575747272289,20852704102660959682201149379190370,6302340103178016645613495425348714666321682880698556784265,1399397960263000385502982378303508874403466,93912185607124048159346651854686244846168957755023,93912587145776819265068324648603684568693068013207,11463748291807537068645193240572452429360537240,1399397960506745863752385410109555487547037,302259940063625287484907167,11463693841976288324525172922462175227740036770,625353605198961656941882465518346038892075410781046687490869108393,11463889865222912098753210772726487920823410411,93912185775906095588210219986729086940790211419893,2337507670653596717378963676918,769330087199563006032065246621155029096979465539952378,51628770161165331943503127644197447347831682907911619023118250,28383216561633440550472412209491407890624910184540435080756808628269916147,1904772658116837211883678027333455679417821545210233589611231460872344165777317887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 68593410759039352619490721208044858378713649650126015738768310907975409698046355229171845416829407477950721609643620503313225048845591476663790293686353333484816462641232555969243401160957641394239865811701903581977445253918389099873020421206603405024773621925032553789313432199912958391838536994516128339301093658072682986367326817313438934003458282159123292446179938814891442875951831092028609231763684339857434436778211190625820426381149076090597007928601144030307892728560780883947148092356467110123029263859664993858029114758074112801293742656961775120731366698427215629018364803564425686159817699399333847289782648962298815154210885317956459441671711437586718776417267414320869992633402299254115280726418678452006726167513382729380550928586445034201887382724436698755012695491642405076861350254005698511575161387460058714012559156642077808121981158459150669151731508424696023679510009842925040480901301353703866579957214550877816098419404395165794223246449504205657168438259705812546434410307079608496275066635064709741152257828048651136479979849024286905737536472353296433417348340491329078092553380130864502901053236138949102022189693600280512503709913140217211102516771453700211783146820720660654526964834669038201152495346762545093859915084762527992467461863223665741935386945032664329097846581693651948670695292342283373362479505452015080442215899224876041421148916552196104093329257188138766946322666480775974323118664525686852324714255721527962095812590930359344488975247658303672868040160465896737143901432714809142401882574021367958938420620352650908117551594966237613733374626591967395915747075494921463971746454717861479493463953575322095908177582078015464816741182265091690011337623252319038990635040477106527528214637966476259396274206582578232915006630957263394125175274238690785964753810544746174330602195547225670491052119897976450519203943047684828274630076227061162082870356699703403948964420368224531988688651296241010782188401674504000554842992919421932071204119888859108724983933512588709478771869511041431397063048059466026837961527291198214625870676556295979053451498828704783036587670213958751273670166923637457425167935875713043857858186408745327554713882959151695204465232044180211529314469166918540378439182521547561830404926479760056288369377459673286588842522170363046440819059755693865165368425265112109998641209520547615349499708942577748023941323952485023247902872359582880758841690886417990503700898095751434855455907309367336455460110460215902182845292839321845442220526838161086452451336779161277099798214910061000951004289648424668422712482393322463020750352113052647059356757230631892138401644381572189637610386392316842119614214287409085719802341720264039395582411225239841103138933012631120961658133077910033187591603934567274071164043821203941061087311469302608364820841503640612961898080518609848417662297541241536680131420192021227715699332442790001547031694824226225308554935977901978097634115815790188786842793674692)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11463829954923056699910558272305147935024619806,2693845784153945568554172948768,170825270790203095363195134240976707876,2545438070463185660172194816298,20852228647843728467619384311423276,10323659274721577226096750290900904430432493700046052303162,75533640987509379000642403198900455463969990521158401358700860,249917580774117165003100735619352633661,2545511816412966891135941747006,422945697424335727573734761043492754307445958682576754857435603269,11463938858572994707347426736655653557113463146,57454337281647968360972954007784821890046497389172051062956395,769333740998257819033718398381544210659612263225631085,257532193476997654453526894,20609364656657693590833923538297199,51629113404235466319926462675532378829288709777302349468279152,769333741533535593494625513431940989214344889805480351,93912810196771654770434268072713473004047449203104,769327164597761656136340103650209092114913408902144417,6302292201365280751686478994242323584445321897798125003176,93910088972249482865066986303229015264802224873903,6302382016123354721900853938423091116252521176247979123160,127827493411130809434023319868688760013934566545770175440355890963637878457468192935420415]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19007294698589920565574639909357978697704050619093521377982748221190199635082315922703411218183280462344401553689777734247361516375646029992215744356340656369988295437995697755571214086948042839406986398554577924269675250398235304311605303089197485113043497788479111895154878874638741896023709862747336350769493923981871063451112444319099289803262822516807106069263673870637591861975562120866010801480220903207001493190990314666359221273040981505851474841664560785316380283126912878632066550946632158120845513550112725439437533238723758678884558659629560024750001144029469601572541042201175671248516031300267608712274987714871871881272249641619801507187134096970621403910459805652508669144856084395395485131437454935788681198007279659789604511193786382384019066892114207923215849931766135636041054379740289053054282885594128318311145625807230946259379879550629948455770329987234386448574070301110336552172942092199006001855040994250569033313858852048381832900224696512182666509844985696073986458512485526303855907885166450415826955408829889348425304116694585454780914703873597882582089500554346796790547199089409213062772080234510810577289415457247030191828678503562784757062397208976109264192474275950818232667069603356240188675760857192883254591138581515907278582972447973736782652825771134296610627592237873247878462617029611178177384460329734270357264351795058705505693316161501988132118649767689127260373672782464421452375639034298968152415512746468707905463501380527672631232540858071832050791804134910459592207135710955884980946882868856235903071816154619316879409578308396893464390904723506599914444444093591073049252560806990048785264658730344800299749579899031605785203817856067330162861142204332193793977930680040818361235463389935267395040329535459642081881032672904547148802905108509823024809016544779739639780726633573833540885860108667205789423165410535989831622263870331687962522324456190833759180481307361082902127232667297422230471774364632447620148457879320644456548633544213830838719356498390977278200699114099184010844649551801235162028369446144099966172794032823667672751070087711128845322781269009359121552470571596381654266722800483888411799215763667900675186717307968011341296640573356849934087294001138168491875164785728582968655088539171748649559411590272259924266943443727434839524857395826995736857377722215064775968856727202389407285734883669752820611896313650923178284810562450961419963361219078481951008844428763455132856669710210887583543684338925247981478291151695764466203103950173842953261895545185922833166039038962846039999792815781357813409297399930955082181368512499258066004469072815218027632033235227563233846207966993241923983338957132501654998795619699971919204484317548869185597553301277563555528227227841775519762234585520981796848961749549379073755076904942992505081227737441154614187291848775598029)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [769333742202557949450544187835909223118076757295440442,68697714047903646891481162340115259156244784030378,93912810196784947537209590814559890560240028656448,51629113434178347828328069219549084584787912104889450100466506,307092838319819180569764684,170826487734779314463420571076053869396,170826000956948826823330396342023005013,233350282811779697685078870,170826325475502485250057179498043581271,11463873534994884961381228905835642897827242840,1399389981974259644578806428566372742472537,1399389981974259644580577874474604816933723,11463873531671328194088451583485950513095517020,769322779022245093904323398176786734838415177415304031,93912810136881958273518358252578273619811513934695,11463966088473102349323508665385830199969391465,769333741131953393218832092520938203119849058617172861,1399409922909314251629061755975273218220969,93912810196771654445658182984921322865764653114361,93912810196771654770434265650286788899977649595388,1715337484994959446081940103839548714898526884626070148854649820892206546232780857410249171967]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42218206701333649223251494737973378696800892889754152854119929214096316483879269958335909548865689680934253081926010796389609925400769052641052076413545628813561186707698513588200792556122164525263453973574615235623338178577045259087637868965778168669186617160954949362654527370133268936993265771350636716605109719698736549268774220183260094905395103214662225070934907367415235531041812413439331198437720269936271226411384694419751962446860693460589319393767679594498225410890445056256348527589655805551005483187240959838774898206858023483063908816166268576701860021712142823236615346522416039262993758289152381880160088152088767379042099347673576695845949905354264176342101135633084579882091588662377900051845715987831549380526476919054378182440470492825870654472260169169174941410590173824898042044784942017046308769003295760720137461195240018791698294074948344796420526244684330063622235724398645960319948680908652592895926002150607305802492228983184458331436950989269067416003849460329106867476699767914938199467311255289288549984288765476487820062554327605309043207322904851631329150386954697535459662776258105937687823898981815465398895776973177001358246939272513555452991860690072052088666075219533924340771895688395351707959939347826891314294076286917221028536014022995707827312262940120572354794925165952041637446639518140233620685789855323588207636101863914941476833634300641149197373554328718202892732154199509670424002645176431738733228029933074624776983472981709164502380569637941028311845149871706487642191271592583329635248928582415698438457528101666012031956724019100049555990424722827665700859984829888613314008581849234860234460884645560886365377081305255455898145566900281825493161486504889216825402571079558755337611100238771726976008703369716909035682258943360707398571364936765946355283875400198277991483939437699277284438310551005378740647211147072705995545560373124836614545280429147312648855433974641354613335032452543510054476097346809320289381902454573324190164054459401530018821917855393758073010082633106360495031414665009772494954824635692040545300209470900881440742022343523029726516160495689183254909526685163984023919255202969767872093506706565248331132444599945132958221067650556754159949855060721558337520927556067295021614201489291078306657980411065346531581912674248212715248362639815617080653936124531563562754438931036241369021774385445036066033551321904313582609057925906148973769507972698133711750344808320712690007686142399686139580629151068613838543351482194114192434014385674229892185781983266287810114326391766067929045300095001873485192630317057419671164272460997689550919738998118879115482719894309416570762418128065909595601098452864139163813668966682620200500940292022667706994204946259226360797179090834449753159577439664739625732557066299696776023672409443108581011854572093071191806710068256044128642228584502761255304480999960006180125630611713053676580025262014872)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20852535694454008644755408039879886]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 207 s10 9216 (Replay.Compact.unpack 207 9216 893034035017187247155503471345802277340920048267472581497554514605418275344949852319869121089051812621169789054717759968700253313810831149567327425101447923617824801242608282766581919189017221554680736380238498997491009139774668238113724684141210611501784419723191914817111532449897434762324513628891856945234507550744773620808783898774565021211012184592476174379231836758116270411009286679848943815236038211648972570057560413838090983988442338912502080439780449003724716556149743117942130293745903476452941255578250669844368030352174282665862757830149497362482343863558421633450411928395138520598203508085948940025840760430633220674120011158850931955304440955731110545954773709775379385041188594158657840687618944322036648180773263296536304416977053367396917152656097746565738716922793508648249022955996995355718775378948551517456058176151820899980140354849942033442150872355742459958912929719232711573680143017153985523185985198688217636651580052697919677916291051869288731769340589328317747885644365296862622609352897751626418373775695991895596326018319505250424570252147878909027189203478400670963227354481620)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526859073247325807136849484276353361561912417865845924954112 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9422
  rw [show get s11 9422 = 231584178501592337526859073247325807136849484276353361561912417865845924954112 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526859073247325807136849484276353361561912417865845924954112 : Nat).testBit i → i=53 ∨ i=112 ∨ i=126 ∨ i=157 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526859073247325807136849484276353361561912417865845924954112 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526859073247325807136849484276353361561912417865845924954112 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526859073247325807136849484276353361561912417865845924954112 : Nat).testBit i.val → i.val=53 ∨ i.val=112 ∨ i.val=126 ∨ i.val=157 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
