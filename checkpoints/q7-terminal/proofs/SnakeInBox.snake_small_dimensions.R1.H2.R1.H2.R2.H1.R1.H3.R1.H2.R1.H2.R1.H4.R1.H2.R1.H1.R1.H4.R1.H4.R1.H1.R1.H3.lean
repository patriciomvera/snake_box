import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20341569134595) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (leaf 112709673787525))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46730922074131) (leaf 29139004465171))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 119309428007063)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651))))) (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 51129505521691) (leaf 51129237069837))) (.fork (.fork (leaf 51129505521685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52229017165847))) (.fork (.fork (leaf 52228882915351) (leaf 52231030431771)) (.fork (leaf 52231030431767) (leaf 88521357615255)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 18144022437905))))) (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56628003282983)))) (.fork (.fork (.fork (leaf 88859811120685952419553286) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 31338833174565) (leaf 31339370061861))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))))) (.fork (.fork (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 97318390292645) (leaf 130304007577771)) (.fork (leaf 95119232770189) (leaf 130304812884139)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130304812884133) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 106114751783057))))) (.fork (.fork (.fork (.fork (leaf 132503030849681) (leaf 106114751766673)) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225878437923)))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 101716973625493) (leaf 103915996881045))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))))) (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 94298575369917379513745432) (.fork (leaf 106115288719541) (leaf 101717107974297)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 136901614297241))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 1531963) (leaf 33539064422427)))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 105015911211163) (leaf 102816351084699))))) (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504349)))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 68723570860061)) (.fork (leaf 68723570810909) (leaf 106115557187765))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 106115557138605))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 9298010295745849426076))) (.fork (.fork (leaf 1564735) (leaf 34638576148511)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 106115691421857) (leaf 141300197744829))) (.fork (.fork (leaf 141300197744825) (leaf 141300197744817)) (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 106115288670369)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (.fork (leaf 59928820162635) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 130306155323595)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62127843418129))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 1744981) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 119311441649815)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 53332287234073) (leaf 66526426767385))) (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 9298154428528259072156) (leaf 1826911))))) (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 1843297) (leaf 141302345490649)) (.fork (leaf 8302034753247350751392) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 61029808365639))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 127008828350631)) (.fork (leaf 131407143297191) (leaf 1908841)))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 59930564976683)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 130307900137643) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68726792478821))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 130307900350637)) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438291503)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 1974385) (leaf 62129856946225)) (.fork (leaf 70926084202545) (leaf 62129722695761)))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 2056315))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 139105067229371)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224522429)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))))) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023808625)) (.fork (leaf 70926889590897) (leaf 70926889525345))) (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3318163) (leaf 3326211))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3326221)))) (.fork (.fork (.fork (leaf 3211535) (leaf 3326223)) (.fork (leaf 3408145) (leaf 3457297))) (.fork (.fork (leaf 3424531) (leaf 3490067)) (.fork (leaf 3227927) (leaf 3408153))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3326235) (leaf 3391773))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359011) (leaf 3178789)))) (.fork (.fork (.fork (leaf 3326245) (leaf 3211559)) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3195179) (leaf 3244331)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3522863))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3178809) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3490121))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3178841)) (.fork (leaf 3211609) (leaf 3227993)))) (.fork (.fork (.fork (leaf 3277145) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3408231))) (.fork (.fork (leaf 3424615) (leaf 3457383)) (.fork (leaf 3457387) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (.fork (leaf 3539313) (leaf 3252619)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511)))) (.fork (.fork (.fork (leaf 12080701492) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 647175))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (.fork (leaf 9663807499) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450)))) (.fork (.fork (.fork (leaf 1695755) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 85771570872336))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 13892714512) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 85772107743256) (leaf 86871619387416))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 86871887822876) (leaf 92369446043676)) (.fork (leaf 94568469331996) (leaf 95667980976156))) (.fork (.fork (leaf 98966515908636) (leaf 102265050841116)) (.fork (leaf 10469629980) (leaf 13892812828))))) (.fork (.fork (.fork (.fork (leaf 116558702215196) (leaf 125354795368476)) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (.fork (leaf 139648446742556) (leaf 92369580261406)) (.fork (leaf 94568603549726) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 125355600674856)))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 125355869110316)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 12080242740))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (.fork (leaf 116560715481146) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15301640271))))) (.fork (.fork (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 2 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),(m.bitC 43 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 1 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 50 1 (by decide))⟩⟩,⟨⟨(m.bitC 50 2 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81366276542478,151736094461967,81369497767952,151742536912913,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,433245435105303,362878838411288,433247582588953,59379265671196,332092513292317,340888606314526,340889143185439,393666775060512,464035519238177,85771840229410,94567933251619,94568470122532,367281180872741,376077273894950,376077810765863,27651248168,19596021801,23354118186,27649085483,55572729901,62015180846,53959954479,57720410160,62015377457,62015639602,57718050867,62013018164,178140481753142,195732667797559,230917039886392,230921334984761,230917037920314,477242008440891,442056560644157,512428528144446,512430675628095,477242006474816,512426378563649,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,58794152008,63089119305,63089512522,63086891083,34536232497912903700557,178141555494990,239715280654415,239714206650448,169343313154129,239718501879890,521224621297747,521223547293780,450852653797461,521227842523222,521223545458775,21745864793,25503961179,29798928477,21206896735,56109797473,59867893859,64162861157,55570829415,208930563919976,477245765029993,204533591281770,208931637792875,486042931925100,490440978436205,552013629591662,244119770468463,244119233466480,512434434576497,525629111111794,543221297156211,512434432610420,508035312357493,525628572143734,239722258862199,244120305373304,521231599505529,31947657338,33021399163,31410196604,31409672317,33021464703,31947067520,31946543233,31945494658,33020809347,33020285060,33019236485,26577834118,26576785543,22281818248,66311590025,67385331850,65774129291,65773605004,65772556429,67385397390,66311000207,66310475920,66309427345,67384742034,67384217747,67383169172,60941766805,60940718230,56645750935,302267762492004626020765848,274910391472281,266113224183962,266113223659675,266113222611100,274909317206173,274909316681886,274909315633311,257312835670176,257312834621601,257308539654306,547622563254435,556418657849508,556418656276645,538822176313510,538822175264935,538817880297640,279308438048937,266113761120426,266113760596139,279307900653740,279307900129453,547623100190894,560817239724207,543220758712496,543216463745201,279309511921842,274910928015539,274910927491252,274910926442677,279308974526646,279308974002359,279308972953784,270508584964281,270504289996986,556420267086011,560818314645692,552017925607614,552013630640319,379611858025047785011482817,33649887875507965694147,33946116849130403926214,295012731564574974149791944,218841106616742743149580491,27451673835331179581646,295005647204103767823323345,3367337155829698736959615799506,311907879299243541086212308,23909610725211147210965,2416152791,4026765529,6174249178,10469216475,36780085469,38390698207,40538181857,44833149155,3490025701,4026896615,7248122089,11543089387,37853958381,38390829295,41612054769,45907022067,129756600832244,116561923903733,116561923379446,129757137703159,129756063437048,129756062912761,402469848453370,411265941475579,398071264547068,398071264022781,411266478346494,402469311058175,402469310533888,411265404080385,411265403556098,391706724319651455163306243,33650536567599693697285,394124871286943072905269510,33945864629959086248199,191337842970888,200133935993097,186939257491722,472847183614219,481643276636428,468448598135053,226526510551310,235322603573519,222127925072144,508035851194641,516831944216850,503637265715475,508035312226580,101210296598,110874169623,257527913381994995692802329,2416740668871139603660973150490,111947714843,110337102108,111947911453,110876397854,3733767402735228284338795843871,25475964284228668315065503156441378,473913975381508598435877155,494455678061052546466844965,2367220645020199975997378335014,2060145022143449308805405741351,113021456680,116241895721,102822875434,1911606725867492890238977347884,2337464144601039569515252420909,303476392731339920553677102,24989077512599129068293972283920687,2416735832577565334771339530546,295010370147117758516138292,85080409585223917500413821525277937973,278084965896596592349352247,110339330360,102823137593,3793203040733890052314861670714,233350577779496902615503163,30830500685095895032031022117589310,102286266687,113023684928,102284235073,2436495720376259463441191375170,297423793991242605182685507,28042366043830084112709,229723062631056051436032326,30550979072081988686153,233350577779496884898763085,478750269027835068952154446,3819501137640591696,113022505298,102285087059,27747218134252147839317,470287788290532664729211225,1812554594516146522516192956764,105505984861,470277161668759962972721502,67797605706495997883648211980384342370,24015571433298488652639064568369507,233350725533615477018628453,105505788262,102823268711,461828407236833154376339817,3763492480381354750471275680108,10304702164991478401066422056653165,111948763502,3050424501049752422387882791280,102286004594,19797543375053751772243895710323062,111950074231,4129922732009881355041239863672,3793203041324257920268678074745,102284038522,3773381483992414502928971338107,3525797111177821447951515521405,128285918086627443973937051275140534655,114095001984,203122561411852428332896641,2228539926482603772240298643842,284125610047548079492993412,295012731672674566863458693,3723878399419406515654096589190,10385831768338971542009828030419336,1881880445346907620353327534473,101211345290,308304126367774272855413131,302259054529800367040696718,34536232493505190302096,3050428136091370625695795515793,2436495720376259463441191571858,36749283289814641971606,302259202175839138057359768,308303240906033336071000473,114094805402,101209903515,3763492480381408740881655828892,3525793483219698919142050632093,36602664210315653419423,101212262816,29856974740725743986936139547644321,3793203039553154298817187156386,3109780340941191454815375233443,2357267558304590876233798455716,24989077542822864908519858592584106,70456386216624323759461067773664432558,3729382946277003700,30506011840789780536712606355067331,2050262054748691116086126285253,111946928614,372358007887384040822149608,2198811232685478125122112393705,1399390648860125116480809268251988369740266,461828554846790351815905772,3050356800613450062417428124141,106577367534,2416744297419720059198232465903,23041411585044945912668983036088816,2357288110486246110096935719410,30992789678531565876414272769593843,30992789678531565930457468298039796,30830530399284500837729454481379832,6302295199636335881608208960029368948033979471965778252287]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 20079472868985058644513107338466497898190765069388144356872986906214974699100124513846575810281557784105352870754777320309243333068367191882743065448058633607800570319458677405071206649462716089309550848152507869491771050300937418822644538148849652634646335984270448180457522009792114969338406909521166614369016209223234615066383587167907026221443007805445083673266279294165766757491942527495552566863008444996090026818138709151831782905250034161639547145378800850974701409519214294758870307069549165072717677395032166550263900275690827788164661653634022805996516744754485240419621212925629577083167747419313122438577606473150486889811110091485440165042045089655744504915737027504269995225278225361346776876842901229634137359341699175599074835003925395624128783467471795517304303497418273986219937929387832759822679084222795794740198649294116360663897366034660410470594977255641659333733073808446081610135157321192097512294434991922411792011859716331106257335522769968736573505183711902961635751829952440700168752659048638340917433755571156747159219800380634946570541935635627423311743194615436265946728044651263839962257325389102750894469791211959091061240965415133156679139715155074468625325473885693742990075708727146261043320630948149374564492074658166088415602812986487104658140739961625492607378065058231675935349087017475472462115524820790562753773566059516268494712568018394539491709454391723685760055628915830172905150528836276050669568689626340660202420612831272307559965458168231143566942477891416580937272587955892489485086877804261246715276012511219366697872012275860885625348307386601586771644277291112096212194713801963238302069564094296488742394088351345497965395187265429289077204695547050354918386566899042163569122859028962195450829027986500043261633735650707411352331715352315102012500058776109670439951778872990106870771649467491685286325513468135616578130668363926136404055154823878964852790459132561740440707157643067471575302472627835165157488268819678216876922985500225160850492827158820049746107848506364414260993166205212981158333882416681240261920926694657333786184065529279278645896984135612938817419835439667233709434316081512460521971257349297357679189788421353510077358528532616062999400566378780080204953901626454960620747700638875278405964928317358316401419584807105845386833391292201145320928688046759903024445432317514472519817641952929252660110583931023112105650753922312322152293973802362379228603003811805056172241396148398586102168289401387539121937285203013427678382634779307750854386446333487665344004153156282287273240575854990206713018967630763374663713351083461043728243875333280889630205955866006927472809194099511438769519434712525248057404557744377515592765672038297152243718065385164089271548019575392033830619725104858033378728762078035891581837130215093603952454651033480840473607811498377462779319619477763429571960027292123325865982966144143437542506244158781065392796268784567126197287565902963178121236978463722966650916939307539001573864364042575378950631033764106865064567609526793808739629562872079414633752402525888245255585489447600225812699954259035737565185642236062776181494558616249699448694878317006385153532956221499437397344165014600268408677660681253301315451720856208810927075883559556919353996327450441104170096566839098749978025482813885023331905649025151303680774078000077802729649535289870967182222301772865341661476947197699627600359340513721103882661519954208051441489035585510692362771510794819944766318164217092071910132626832722425279364035657486976056570572339126373249651948993393007135892528459340465523912588796920997073718653920165723220127339812814263278037982693834466033950178268843310913925705275576717415440095937222763975611389922928478746737234895566798254085132249667674682677801595648132891793369817509540482766870777919898039914286081517241259821973232604210229771087465685633062272625778926383690585044590697189224928996229482632633598236560050790134454664896248986748113115885587977862812156045978396329781804078024645751877350077478112236926016049595444674404805005205806971540931618169550675538442061871598920077819403873937488626440659158794157425520355012035543479421586712101785721453800111213466583392934775545783927172617197322242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [101210493451,479948568225676996370371130,70452816175774495827795735522111001151,479958604479581744309408321,70457359891139638563532955323616924228,115168023109,116242682446,3773381483992360453135567295055,504130922225378620865122897,1938453072505124126963317885607733932200530,10304662541229516724192954207572571,308312981777792938081489500,30506011848043778176258150432543325,461828407164757958756635234,302259497341767518455140964,24502240263406274219370601326875237,3733752895034952956850416652902,30506011848043778176258149627236967,22716853402797709424417319644861034,22717170333583424789525594194350699,3783299521304960605267365433965,2416735828444972180940004954744,19797899912666431536179420566295161,295005647204108173386584698,114097164923,4209150892753042071183292895868,29856974740725743986936139279012478,115168154239,2047375332365407694500056957029573159162497,253228318989209752806616308309103350407,195868859424670205243167382,227305210955793596409877147,27585315141253940271372237661835962,101209379515,3733781919733707576651456385729,93911516660993336191796807819200586762314730312499,3723878398533908723922275439455,30830530399284500837703066202313576,252573198010793134010342736072371245933,3723878398533908688737902826408,116242879423,769323144486857407423526394631536854970544608200528862,162182611232512240872994390403446510569,51628402275420863542205253784812605646231566542264545764611064,30551051147263113729018,76536604053394798914520559393402906311088947445103263868425215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 113064389363235900256789099461605280194623739485435890865085753842430336855010864666848724941129383728930066102482513484737326138036822285164287173449500764906017061490337093675698329804206133638208750827691094378278129069869873955886403793529211412087907219311162993987914572772012175841795026055686322659257770841576254084680653797154080179366604581898371448449220181729572528698565751110381981437287783167822233281063160768466454095101881781752919584991663289729331849402944761652375432972169271585552067941187510927284021261704058533757038902134977073867593185377618778665129670459099295130351295861400325978499690712052071796185068823628279869977448626678269063075193554794812432701267464763158965537898986891686471612118094690017134261261250577681802742470903773015782102461251534886674619999842756206537297874938196486092451209913700277649766215627698519922673573973965326065084880981483217828676322377191166576948423388443757853597671393978445021726021491041191195079558682640603142506674682343381938634566563046303656249504061469788877732875788658616643931275100668074128816914469755941579691371622382158421956013117433928900735446184179015728347518267263101408766861996324537646488747832114088697380456024250319714890229282820452219238307033613043101102746535336419043318243676517119105596240607229073575675235080672697226092566707055380990871085157526553158863138434409336390844218982629421634638919202578394157366644834924379226356601536281703227536801987446029315272805350077919203773401649795502791748320639079237159588345654322046431072772686566213709676185626742011100051573133389972320709893099743556542676681484521861585055920595605378820750947103096219009317171311815615567436806530852991890966383124005586049332544451306284658223752918185411646378929765370252613599765892338907553649866969946695002002543489370923025815088605482545504965180521167028090401783232129646580607790236439015303709766280138305394168526653158644598457669959968719239325688594260103634722071869650260583464654028604249615276370342745702285727398891112965587946827592638549665514253339188446040431096851513330757288033509041701867329980317583590176453307901280180888268220569157909027127972068217442603059691628241354824269215317064815618040366584510821823715213668765028631788446808784845715844290883545138678810632826781447712715265552427448927304604406040825469124088519088057648126196221862827887759420326644074412298190393971372838237812462974585178850282431098193482111602431441798931192236147243815464189149420783603219618565089704112185273993468480604597549040166428663538058236371105797778005886642632729055812604064598576611585971771273701098603944893191399299043567439881566593833629993563177210379770525142652551749979306939577366550399491336814246586579709905989048594653083766587103341098721765157084685608218400517956775719137757817009649197625128111161904428431665577770175055328460639469650461311779768234794714747973434767060807093949771260024337858883851640065897027880656)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295006385145928715806053400,1911609144309554043844301952025,30586745259800272914017127693325341,296214868243694372581610528,2416692306967892101700038824993,22717170333583424735482398665905186,3763492480676610742045980365859,22068380834827200363113491885986853,102283252774,3773352469772257303686535320615,3773352469772257303688145933352,2436495720376259463445486867499,115169989676,379621450313938518376617008,696981374102783336583550534367036677166129,85080734083956028483959120700346537013,3367345621852282965716307153974,295012141268764605510226999,301049685988345562901713978,3763492480381408725488492254267,2292419178002394448254877134422637060822081,3763492480381300654490599134274,113021064259,3763492480381408776077034001476,257527470516024240295744581,3654553756924295329479977210950,33650104151658132509768,2476177510334501825987165656137,114094019658,295005647186089369313842251,24015403004543193405159708329284684,302259497341767517918794829,2476107384224474260752938898510,109799773263,461828554846790343225611344,2416716485041508486718147040337,1822468994867658184605565195346,37339633152170875229268,24015403004543193405155310282773596,116241765471,34831632655246777521249,3050424501049698372594478257251,111949288548,2466271563903663596975080739941,2416744296976998197031158060134,489630011036498777707058283,3723878399124258614864468776048,361484464525216039005656179,70456386216624325530816945786311742580,9317956058027188911068416241286539404453251273538647954552,32470161148251430589562,2228553225847625515833628431484,454574999821002989960434815,304682956502802060767794305,696981374102783361978372380764608531010691,3793203041619459868643559347332,2436495720376259463439580763279,19959772940113096557003625862894737,23909826915584906826899,295011108088938300936131732,33649779844097590301846,36601258895891119215768,23909718829193849738394,34684040540910610683037,2476113429001218344082526770339,23041728536384761322409794609124516,4540129834176255142,23909772878986988360871,32321614270791040505001,3783299521305050712447506158762,696981373615698460698393135481845781009580,15416493386690639906371913330037936,37191554706249824998578,32026394321216353146036,37486702611429177889974,470287197922664710911759544,459410703171527897864082618,295012731564574974148908222,3723878398533872701722326570175,22717170333583424789525594193958080,30506011840789780536690616122512577,3773396000105323967916474635458,1911606726310358863196350616774,15659872394787220599591808007345354,769333741845827721295102922916800811241067378631906508,93911739766460601119998594999189086724318790292685,769324972166861586568622667881556414643841916422460622,32174472690159777060047,32174472690159508329680,30108185147923100734673,32173968282603196323026,32174472685761461818579,34535655966782998516948,33945143970446965806293,34535439789602838222038,34535655962384952005847,29517817271173190391000,31583672463447323907289,29517817253581004346586,30107896891158669956315,31436639013189729227996,360275538129065881879254237,360275537912893099765470430,340930363831959589640279263,336094070185633119124133088,355439244482743809678218465,355439244482743809409619170,423138205676134613663028451,324003336069786156507731172,301051014243997462827767013,297422908529495076428682470,297423793973223807016080616,1257898213499540007081870234857,1267801729533547841065361478890,30911660032861337989466484223644907,35049271596843900279592537636476140,493256788495342665231176941,493257378863210619048629486,4120007120223468589941995541743,4090272371908672979719595070705,4090301392622498481251604567283,4209138803052015969734732485877,4209143638755366494641562391799,4248709354123799555275068380409,4248735956100614165207198209275,4129915473879630650048376542461,113023030526,4169481191609535217681524430080,4169524721794883800937960510722,116242486531,105504937220,475112864947218479671547142,475123491568991181428036872,106578023689,106579531018,106580186379,484794307758040261008233741,489630601404366731524510991,109799380240,109798921489,109798987026,109799707923,93911918172424848145493850775107802354666907768084,93911918172424848145493850775107802337074721723669,93911918172424848145493850775107802306288396145942,93911918172424848145493850775107928457655497397527,93911918172424848145493850775107802262289407907096,93911918172424848145493850775107802323880582190361,93911918172424848145493850775107802328278628701466,93911918172424848145493850775550740387417074046235,93911918172424848145493850775107802310686442657052,769333741578142545026611501199708110023651064223765790,769326433668504356007885625564191997630252335263782175,769331549325686548672234195672459035599108386185418016,769333010827323879575152399357291751882136838210983201,769326433668504356007885625549683116835388112864285987,93911918172424848145493850775107802262289408464164,30255578934535570724133,34682797512225863111974,4863988760683451689,11463808176851005713707739641135393072573977900,11463808176851005654274528201876915624202343727,11463808176851005713707739345771315111107368242,32470161148247404025140,454574852247070182097589558,423138205676125801732085047,276876482852898319552910648,19797969280834683930549271726265658,769323143862382090704435674938445599490360731535545662,24795342688717003560260,93911739766460601119998594999189284931080906216773,2060145022143449308805405611334,2416735833167861145145346495815,2416739461273719756116578145612,4576066273292424526,769326433668428125446454580686342822656217571778762064,20447046011897116604632826269275474,308312981777792936201655635,30831778316589461103425851427263830,256319725251937743998358872,37192960029468036306266,32174472685761461917019,4169536812676645655884195435868,3723878398533872701730917553501,85080896313483610685307660605618066783,2416739461273719753907621893474,229723062631075843718976867,51628672075462944050813540411309025871665039468130452523849061,2476164203885642158507327034726,93911516584763438644434531146671109202460164887914,93911516584763439374710227692617621650105292952940,2476167837747515523384649094509,264782796933714012697236847,2812787166336308824630218069361,422944894102585839926936003592879057039841101014102162461087372659,85080896313483610685307660605617280374,411048357058066173695497592,26566049920812311680381,85080734133502651064185549435918652822,91546621342,85080409565402373451361176314947868071,3060342538067312729345789695400,10304612958346393861710747389564331,84415389364680805606876328701983331757,696978715322273223973710376501422668944815,3763492480676610673863373526448,102285612465,84416120135610192093977317069605344692,277153449228916991009379161167478527414,16770857370669050256152377948602193532389823929,27451565702741575243195,1248192555935000891037739943686800927867485701320021448,84416120135610193865603353880189965769,2416745504574418062178744145354,2416730997464582686614689027531,3842681951956134581177951196620,5709682307679990462751960078178052320597382606,2416730997464582686627573929424,307092543226093552830649809,4159633292952730481638818846162,244588337076039802588686110220977739219,279289906678997778231399893,279289906678997778227238358,6302295194520634119717844273505838843804487752276633851353,769323143862403874758418320067557892099336438776468956,93911516584763439293580584440536341677361428043231,36601637270827585770977,549962108708018707482251286044621739857378,32173968282603196487139,3060299007143878265346250642917,277153449228916991009307096971806905833,24795162489736195118570,36306615475246240863724,93912052025901353843036938982012133868134634755566,84415795537818699746357208496049624562,122302606976214152304122268360259016181,1257893376615039338133994116598,3060328028448395935792596391416,130087651254743321167919277344825573102409376142842,233349987663883286235321851,3793181271361012626553894802940,2228553227175809090344280790525,3109858921414632362678089487870,2047343430893508856518516177117276456228351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 37083996239002401131487158384746747338301648600426239693621661360557814898625172770637063688323537686684693253465475428333708738713765029917553676442327635024202558923193115634328290770376633170407426113509322841683502068695083341503039536749784506025582413563224559215653318213681863752227025591419732588462350590667187341379691688796849992509811548854282067810617202627874709785554414026021497387977679402526326266382422130157800212738067873121946873655373214815963652144466626226141265575045272802609839119158481538056137795606094198791373954210964370668867503925676188703038878643461757175145228705951963615495852708963932956245776535259622510368693401722855428194319294347646857674769889744090444197684901394294975383687281324958701518306381941243439393695046139229505451107284409971910271812258704160400741317901098732393725383086171416794759326831691409128332373701576259261906753203043270303802076702141802758759589346829421190302959412241219411912085288726639276014375036334289821795098073378287436430894685827412572969686613914270623895708858194355215955829985330461879298313430412572533011930096410688527405643128609934907822979165377850672185685802348312702926061440292992906377247441170578866056298206835147716536069799932270019008694897645728792936572966880175534880877271401267350756789671481360538131968053902290141252075200908708343896475656611494306056127934788659942241582949206753759618540248778252609087521615979147900420089590855112247887949637348936437383999809955754745216412831182636562792891869560101292911379402350393150634551601779622579920222333648350591104870908775501780411025376982144822609769499868161955126052760076615984861711629153059385953227626143366301036580231088408056410651333949048157011038432561096668976077159198915398521020936340106099117148961229427351010408371172264953693427794645700801350645982310889522387869057197006097596452458032102322256984342157764964587706252753715885872292710856721922316955893120154529644930269726418295548001717100828348952295895773327519866185623008746468387972924524300341932599742469867587411217569496193139583517969726273436921468919590754811658805367316893649647283959341852749967218586714712289598381673770024119126993505584252860906543967882801153714732965129961932019239009697252456989788870352092249968423200953018860310514623937536712662964043991961710716920382975492623646037242907113388452460650640110693266151358546154872952585849641390693606763714827465662292166779910055452639879365462667008301097048869907751385362302219365873381589352123489591921702294652308292743586010531635467233960144004338669883914233238687299051978974749274936622236896702424103757114504186680889379735172685151890822905160584483897519833479028898559400622180417157381169307157337785342461797007553201716440456796761897381085614587503084007368453069545978737555346497105998785521239648074517376808140197350128262317072181639435110768427029611791147215820699823227075588152696078000285813778731348023146324733866953162729000097408043323964795502453224156151861244378032902564916718666389817061983695055427122093788012938171459377919595610390509321923038410496359921073899467411683528588020482866865643371871082054241991302782970631031802456912128936364876375671036283258010408026805541284308836577629037187428944755846139205548383388946489372108688878707007254432657080296833744828139860878968141776854501332277365726451134425532836207549958189152914889286787531658553352889549127443876202077165990324205519030560025518068914299394116402932950115432456186892224920327191843594330688871632654814922603492285151742647405942617641654309678442729563139221369404943468114935352536277687546855211818624419004800203423376694010577126419524676900983359515750445688454145438556776951599978013392923574063456016766154601567714053877654928322465467284053759961772134303284768995611444197328765)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3050424501049698372588841571841,22717170333585195676965467746670082,357857391305911442713318916,285340734711847585267717637,4040787420632753455921579234823,2287986436843855914930518726152,3733781917667456045622029194762,696982703330828670540887690939094566999564,287759176754980183470413326,2069121502376488532258625379062502541661713,769324972166861586569190674403797462481828140654401043,295011108088942715088803350,85080896432399607344587011642351162904,45677323562231731524274072920384882694458347558425,51629064403304160647537088067872114194929440803148675878884890,295012731672674566862411293,2337507670653596706381431477793,696981374102783328122250460749541778822697,276877220776704463463421485,696981374102783328121069797064632454518319,422943688482156980212513756692232073233731551117769692169576519216,1350402617231220314772453588674158735267378,20365995605281247586097345128961589,6302361059651600215765119283711610842924587450903312078391,164844069486232948137899918192171685439,20122596786517113258000764537804354,947429195426357972899016057920064030119495,6302295194520812542012986130725740029092784443760921941579,27452052210267646137933,24096770406033785638477357816878674,256315593253331624262571604,256317953878056323930560085,11463927977513189208643602363458477760399677015,34831632655242214119001,3377240671421038765167847544411,297428959638095568348845662,29518339723916216669791,286547741313379242513241703,516713542176878468666013457419403722997683510306693115406431950452,422942081519592785259849906721897374170493037885334623133690631799,13955308070362652726132898336478840,3109856503562993133419739551353,10225193418219527299371861103900852836386578946086748231309,28042438110221288937103,3549179592655148689,227305653569584767202825875,2476166622032429292946103637653,696981373615926269470915442552304879703705,45676966728519847455252540986664868638207768663707,10385811996363685016678019982038685,285334978570979689565918879,85080734133492979066594167933251491496,6302331127367316860224519174437613638359127074400453924521,2357271185524969736273956116138,2416720116099134423836301366955,3060342538067312797528396535468,259947093583189105867265710,276876482852898333780481730,461828554846816746537981636,30992789678531565876414268742538949,123626479682905264308842688850356737735,3050424501049752422387882268360,2228552018249989541686609057482,380830377250577804051322572,34481304692310739782954165007095502,30506001937269466199600823354562255,769323143862382094692119662293193218201781913987192528,3892234614885201898028365321938,4050661917871631396599383660244,3050424501049698372587767830229,24989077562165678022353925388408534,3423140386208716505,24989127097901136785827552086333146,37193104124854432077533,10142403264407387126731452154418910,1238086335987229873867779774175,167502849877453740868260321308180289252,32617194547928806299365,93911739766462594393985750131950604448684978869997,1911609144161998110052523808506,17525824341162468728607610947966717,261155133526676654541412095,222466703393909317098968833,233349840089919731243095810,304676020545159103629891332,20365421138231644363140675460994822,51628500409021410148988496407452177653536988139607894074464012,51628500409012275496119003986679237725066736223638066338076430,769333741845827721294696957799986248951788524027647759,34241282748907394602769,30831778246471320627713809648097045,67798741600669224645452894423341995799,93912676397752292698224724895859548811875608565529,20284568800803837126079475362961180,30506011840789780536712614946051869,224886768570367602833659680,36602447894566155884323,275661653210269060995618597,24989127097901136677734560738088742,3773352469772257303688146196263,83086161844304760256977487909752543019,24352620850743750104876,19797493857452180447155474391045935,28485195987994196285232,3050435381382074904257051629473,696981374102783336583550101968689448753058,11463808176851005683997178403120329304946644900,769323143862382086716264850330879529206967588776974246,10304682343441378528099473394309035,10304702164991035805212681543063474,93911516584763438319856549111327774709058076809139,44214974365898902536844484252674918008472383723445,2416735833167915194939288623030,20528215254729396253992505972135863,3050387024349290319090063022008,3050387024349290319090063153082,3367345621852282959114673985467,479958309151519384916858812,297423794045288006176937917,391706724553847431879595967,238184952586128548187150272,2228552017806835285576793921474,2099763938661282206735015778244,2228552017807249618943145875397,302267762492004611255801798,275661653210286653181663176,30830500685096632955841576960923593,51628524928940929171853099058356016757985042822562272853235659,295005647204103770776639436,30994037593426349195068616033834959,166172485720110228386743467371007907794,284125314881608709078587347,257528356446190115056555988,33797732162838648166361,85080896432399606901774991719746803677,3723878398533872664338930374623,34805427028982903952681496392341472,67797524626382444011397843746247808994,3367337155682124784364033808356,459410703171492704633395174,6302382012104448400938696542581513113005951616318145173480,2416692306082340262380816701417,3723878398533602450560311924714,33832327020619486815331351280916461,256315298033368850871621615,1260165177169609706096111527340017896493736958324054001,13630789516704225927292148277975027,2436499348039234091454317664244,1165253116251117068620707708585978672945145,164175317381546085392101686828750542846,4090301392622498481252409874431]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 28978337026543140261721635972876092949799257091692926054033852093906383929758017998228768190734954216999391680786702374195283901879523344803580295116150378928022277645666249464308998902890978319627891373082774762444986050358054684620707601695637364981558559909883084644568751938241314970181318498423138199923511517228294138400596302936681580183885552349237958653647234705695739719475139347187485097717723679821420336538986134328555918571674499649857481208669225210159743689672994864462680883946287415941956926088052897948869574090180184390374023291952928052119436444854376130817753306963197289061261306781924466977658222470770315080239189692853035624555631977768371631432862272055687281362755953547351780726331569971180972347556125383867252098548813370972116206052974834660403652797763558594800097407491041209606777046307162215429918302479557888792051468878992838232148337685274410046768403413034579001935178221510834139074026274380853613660692418679323339061487279494395758129686083000445294199539067886600144814318797882752150341246521306171043877315958621428579723312507002604591719039754903732840122004646178616985069426393968797452302293516675439246392703118234976937273321076172766038796174585786252666515441740869970012727301662725886479020950796306405007071119688510215324288134931840964110515323695305537008500705539851443599275027208580003739895227839119064381041282092357902633297595151377270931797915423150465246427838488954227260690901360151782416638994513209492487112017431594896718192847357959063434593814020467124860915104038491146057572094208545468580326003498104699712182287645091363666537689536579578542844333871965704724438015401610456700999932894414748022714768158919560915384244021867307134087809889886349542566552981602045801822353273736134602940721173765919693656896814612737389356214819943821654006389382881765858271856100202124445117496651918436227755897331771534421572331191612496739581575508576763598573741320412567363453827081449943601308692528589361146736625201688411082163947752230183499003496802341900964368634843744077522766168906620706814907032311343631296063744756664790326202297918693717736278470431742349266616583860476893021121851919644754648517482832190486645401169281943968758719145820572014792452226780938039304839970441232325404105550349953570142813874763025280518320275136260067954046337497004963117272662508503460561287751678653400670080891189656801860974571266438056217224506211925031302895648373780351553481192654349211058199917366640983506425700452628934105195742061178158615007575918444340739293278364209314772199372768060097684189801113680727604408150361260797116108709408212129597593848830735499706200005754042056629380836655170340283122165299721703146267889928847981538682222262019293302795306566109426814067166458858854653924318568702856241068660386721895958363629056879549875804176197746121739109061863231813779765019438863802180204976433403769147660348289877218188534170563625693177539792082049062025142502413593290172727985802550503449661701604802893357011447948287262182128490337256826031661735398703279887102426161577965365914558809728965080331683302587956496996358341840407074078111406974844692869626414462232186671789912035420302847286857123861733563791909829718132705482970133000050906242465354497487577437327134549425685086745496868558544236064694355897692126905694682164339214810416932748454449471338436533936257227728975766445700837803594)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34156845574283226997105035301394437,10385831803404314033131170755811342,233348511491954676949620754,493256493401476282554914836,3783299521305122776650427078678,411053226980487224038823961,249922448552426884191353136115234936862,34156845574283226654767691946825765,3723878398533818590357076351015,251485055405562098671294512,2228525421439308221874971842627,6302376029813362012610706595070329426337948694989984110734,45677323562220431382320058271890768614548440291488,3050424500459348492647939053730,1911606725867618993231862175907,33797822254624552360101,276871759909884328860096678,625363248862177752031207093051114491096197287082891502167722694834,2931567749578026543114636859572,22717170333583424771511195684870326,27585225980556892053241351174396087,3882326258719940343936451811513,32616690140372225661115,37192960029470452226237,233349987663870110350121150,33945143977044304173247,307104349916928658944432320,3297028587833333953,3549205980934084802,93911516584766097992961069516102194378849004165315,11463808176851005763225340916970287337886324932,51652612997558112590021,275660471844029208750069958,35126834603619243169991,31436639006588096059594,276876482798848542256011467,769331184039501979463515537550362646838072581385754828,233350725605710460357810381,287752830210208947914610894,272040041290279719398938831,276872497851709278186281170,459410703171527889005484245,297424236767143568129857750,454574999820965605759785175,251485055405562098671163608,1881896165367509754192568359129,2436495720228649453464509323482,2446459694656197445091262077147,3050430545678850488933465331932,4209143639198070324804252408029,1257893376615922043660958734562,3723877189607999037300553324771,6302307178834506286147339516151478443922922974450940254439,1911606726310196707220949702892,6302307178835621356077032376767137957505752780826524129517,3050430545678742395942117087470,51628868207942083354051951552092528081999873061539373894736111,3367348035571725408464978876656,4129922732009214690340228733169,3783298311641415384663353432306,3723878398533908750318340184307,3763488853161210071018967537908,10304612958345950833597208045689077,10304702164989264179202262459259126,10304702164991035805239073043880183,10385831803404904617226887637539064,29856964834787577992600490628913401,10304702164991478743359784409110778,33832128924828120053757393903425787,15091123008167146522075523541244156,20040932297552012376965537136318717,10304702164991035931339861804751102,10385792185695836269885367168309504,10385831803401509677656611004127489,85080896402689045958097187395152943362,85080734143368688774363780433075673347,115652977957319088488649421132820257028,85080734083947566003203784101304637701,85080734004719403193737504735049455878,1328590646215161207247715620122427906005255,5575801602602520441315007444661238847437478152,124232813523199499542396869181042300533244967459081,1248192555934793988723529972610682611881254232887859466,28485141944798668986645,6302379021506544432373830381076894889948255790740396185885,3464754697251131630728731183638439942358828882686111711415231896230177,1677068371670753600593998911891938563758376,2337514925536680037839022496043,422945697399938533270826338666976135546968678786663595589242329389,3783414369405650210799484344622,696978714916070380360382073191302124804411,6302295194520946368272219062147472473745814100625870035328,28485195987986680093060,6302295194520946362827701191412457058331964567292921387423,2060143812922481788996877982121,51628549448869583338366943974439259794895557277010987018099194,51628402233515592470436498167445277297194563654878509350525437,1132576037707100565203196688061111011645951]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 297158609304599319708472632709860786407265696717180934910320114425960875015622460116672268747326199187502270475617675978935704836631889851226244850761726906813982505267604334719587138857135631403752048693366174340633996598300866641798627088574754286251926389806262169302426393372465323417729588110365524480406782645005453374864966489744513347481033297081746971947893632203294623609591647043598515449643347678466525817911444774566983497785901409105717651332196901146954209935901168605271757514795710836447427191342046324066841423559261381586539035801878762995171554871034774823426198272580880265505463255645181610146597542280887136267720503541821397482105731380027639504877832488495143887732342444858220574934298049475166037436375356572720383251431796040227484031891912783633268764247392618546990038797226913270145741636324383290998041739800563236327374625078734960168051886886399511199045640363791825715866969734316787070904108352758853071044283854013102784651485904284606798845238158378527491167738343890239905543848274746466635792212197051008639509238086345875432558339735708160731544392407800287758814753215724460936679523102820255934419557097126085011122281986698960348878227464927793344848584883470416294263392713800042317094052588765654002016862980916356687388638170128678622134289769254939100225887436405452101946502609215779844046856315969039120536565315335206405806881396507007974026640988028955233784969582155663259852862311253894481822197777814477158024702413075329012702434100033371816970441102066717106587349853757459750516334107642589521072064864223287552375248774219794676143675577063757977483913827069967348410131734775210688270417168455224275936005133468517126115356572414873026099078680362028523728910502163467397786143713886541447599823043323896884299956163719603781200834752167827658768482139994802884304238446819342021964083768869986316103556036881423143505982170684683994625748126397588158858618260199817936269884946089179762074189197141349102732744506298416260119004655335637860666021081217578715245737168322134965202402336794283204935800268237375783420307256749039797226856132189446914989251771036960637965385918654491831203260287521685595271199924000718769090328190404602684566511194342482657875908453693071419055428563151667758109777093273624036838415071849656281677810114082319687436417165399126199796475569394987603046724619476872649737268723349190183552651705201332593837884747387400459493787504577329160476383078681094978965522449602008295786687533713324410486488917368174289995071762245118855873968428299411242857252931309724009870463942882972806422071054044226160848145221757920062983625744599550163296738449545988160579794037276178025346136527670091628139955273758356272397999060927055315608601193282306098350632102115520138247707295371504583344316904461846500795874762511333063301653514619801701243565077059019102117605600640132033553787793411881541520864600043459038796929754186852078955332439482201890325404048272683913461706209784366240383660899284630560442943843799972526368312454312173152738306261269150363232398620356231564080569799546903312237353286371682203900359892880457277161218476879221496453467122353925026225095710884502180407341146514997221703006045282168171635687314111814710243122294)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1911609143571648241102979340852,769323143862420208311624767972127311416205543404739159,2060180080992452322434877004377,281713808976379604833344092,279289906552890390252821085,3109858921414614328486222699102,2228561688623078371256443673183,84415795537755828520043395090938600033,2416730997464690779602815687266,769324606880698791445163494064513404903321469166426723,307104350925728376260303461,272038565226472660842093158,93911516584763438887823442763713677389741182163560,19797890041790804217986280237177453,51628672075462944050813540411309025875292554868794882467961455,1851340786573205404646491160354512563903089,372367009952535204732902003,1822466577016127052733388954228,769323144754466349806948716135252399544125026915981942,308304569071606643158719095,268410017024282097609382522,3783299521305050719057461844604,2052752064314461085071299255503300124777089,30911541116865416832086569659439746,696981374102545613409348063619647491840644,305885389230764286928853639,3367308141019678070733075487370,631635859755516942799583328910709858900619,32322569069099636365964,33832128924828120053757395245603469,2003751402991008639111279139738506539571855,308312981777786339131890320,11463960644619845651846072633628272318372780691,3050356800613450073411470662293,3050424501049698372592063322775,233349692479933945427303066,301050276284162521898818208,233350430349677100989061795,296214573077765996479421142,36159095574647381859033,94229994202,1911609144309572040646329932507,83086161844296297776240185505529600888,30830500685095895032000235791358931,170824053538605655048371911089956690902,24015492190628864643013307981306840,3050406366572054293003138374618,769327529973176436703010379053958808569175720391482331,302259202175839142352952284,307093872184388361979370462,3050406367162404153156858846175,3050406367162458202950262365153,51628402233513034173445328739232687114587049395870896234830820,422943688629288529141690801975038687295859585320581264740944583655,3109815400085126236027799641067,3050387024349236269293706845165,285341177433676756256201710,3050356800613450073412544404465,19959772941322317524549829649603570,3464771153100296464554609366359868502400767416620791149196808539216883,2727403083306646617939855978306249735599374423254717990798201174421726295445773300,4209143639198070324807473798133,422939871562847357406793474859072442047638820969757321443288423416,3525783811222792113366019251193,4120007120223468589942800849914,379630897064532291407911931,84415795567535306647334745246839348222,2060180081140026275020795026431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 155205232469043746651746274084206878465540382813625154333117624092343164390052336041221490813552102879853773044563421058007747097563763867773375955083248235209730472939281176231905181193005184440475231592598279827396379734023493207107545412810329942489417809179822764038779934505552508240254948740282026783693666248831928909212804571713445518626283093453101589583931186977345082150506080585458133050818905143745288089591476094276899734334054652207541132866935433097082048846981590406134085902351672551465711645439110981958801027678797288619273035603963118071966729138195401834575439264645429060900485016171318729555938211751274090700762229280922667127783034789291480960447219718784320960112135861804869128218132450299746778979590974515550530578753037414052378773786234164172821831912920747469733122118169964836080322497271990360458369519569320272141779150261887737021340271373116386327286481071784948856578290889420777158491634723297274041082932205935990469466335865243628706949692645473862138917967371149839764820520411482032852561895373254873804350166610581585333802721050632075949257276134797895331721366201345364763505970508170923889324042846662931647317741096156065884800611079026675280830229336514123080957820810701581958825015363407592132555511603714681658359090929630297173608523136323564337192372405474291566161403509541424148794426677071196488027340719978704378821156188269349358431846996915833048145854368041503436098387958132060232299908026579470907183604976701425990733628529847064788304940505565413654308952228038533013668441813518811157018855893458214888809623658133225303678667457424681823087291715142585322429160789341892338869995572429744650152505663820594649122591006429635829641854185354064646569570077859141504952626889075105797191280235664743717003019816475285227146258463667832728705894420966491834993484758715524329958858381917170060484740590780700736978615639469678072333014808803580460362118511784230790961493656138475441290149150251891575100705409686707354524511024893567539085347608433326440333244028470819506551839531322183185679787296127579986797336587868294547536120210378088928275810028764870189263534512304521658310953726389166901410387412676303017902268804994322958205635299647897879976141267677875875214897545344055385910097350368300648380770392965059422533438050000833729273189392235638583037522544076628338899390938898586155041045063224976271877274622849102854462629444930233889454446740631722613888343833702370226872221280006558068904793827130279265217594653292490181447535303566366386822579897855963807554020251413697365655362691773478977165559751136910178000430748955719756728039479801485267148139473274310626021311187692988049872095017954513500699293295126179855495878724101334914221730085041874105535787417352362230993833714060758079134919902115816355489045858870118745535010565043035809687463331941583231232242121449639397993678253472233103807300992105298642348583809776747085660472112448668665874161911271341484518068177229921777931189327682932208287021910886813272077112491577475574441544225232228524030809358975647777985128422263610900620358855976948)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2060180083648783466846270790657,297424236767143569740569602,233349692191672781339008006,2436499347153718307328715693063,1911606725719918937649300937736,146896732600570261931059134124626910217,22717170368644487329777069427563530,2436495720228649482054496197643,284124281611710407660215309,422939871096938775948864133029138962373418612182854641075680844814,46051916349210667712217264208759236122945085689921029344300358027667479568,1176403965345284609795410386275348993856595180342352913,1185383431405045677324853825887566987323360066542115859,1176403965345284609795410386275358144450594016998071317,1224294450997343636619108730873796155844680777910590486,1188376586758299366501334972424960784353616579734412311,377257298732733789898483828398155662319166140836028045359655419698013368687640,19064343256810838807479907033509369007364830083765607629588540863238712180308088855577,1221301295644089947442627584350910502009767903045753884,380875801521399921005470421679676981033639181439631843619919855847529473317918,3464723424026122452573095513052496128415041372184070415970385816394783,9637101284108571523444001884486584627952853457853192510496,422939871096938775948864133031797742883546938058667496868960934945,6302295194520634054375651616846743783751967902610555804709,422939871096938775948864133031798716558062251386711610562938346534,422939871096938775948864133029138881293305056834756695738095377447,23071831609742835780275906873843632689441648234313717009553588999288174285302232390697,3464723424026122452573095513096054929755852781791195309044788956961836,295006385145924310243318835,299840317266700586930936885,24015492194255641885658020816919606,295005647258153567938288695,218841106670827722264288313,3367337155829698736953710189627,3464723424026122452573094977774706379762767968806367961793691681758269,27009276309283224034366,3644748160043960787231164603455,3464723424026122452573095334646529887547621793901016162065037784194113,526853808706131853345199388699550772369555317488884803,31732093114755835894865,2416724952245188803124070227027,51628402233513034173445328738745889472222192017437709060676693,4040782583748739252703300099159,9735180998723988410378936094105289627233231359701833423961,2456330563051509231603507010650,950852806093569372071737760861,22067737062483081221959263700819039,26045809588247052656096723260862129979620119079511263758380924517312591916628208458851,513810151120622790387407972,5513815960464363002983422489249070875541508299735943739314516248435814,299847252377682208361978983,10385831793732464285973217432345708,19064343256810838807479907033435809220307275065816153286926612012579354667081080642670,1851221156783989188807646457891859437591665,304677791504665360061701234,51628672060497167061477746199661904525566432616136898709429363,422939871096938775948864198375983267960846523407931512087931722868,754336538868821091458530592853514318263034937271557241,85080734133488140559410610212701117571,11062411080211254139451560693650012557232643213,4129922732009881355041240915086,233350577779496883288153231,10385831803401509659648809564413074,28383351359720467517120457942542776154251822967961335159102113632310664343,3763492480381300654490329717912,93911739766462596016677571762885304480166277684377,453170273001893937401057979857744879168518145036536666809969569892398582347225498848730095305458009428094021102148767,2337507670653596743769121791136,2456330566888990515666221800612,229719520423813146034936997,10385831759876343176705040727317672,422941478819713548814327699992258826850655448728038655795322559697,18700092839518514647147112906232930152685395243989650070173910010789938832254892645592,1221301295644089947442627584350911977821393175289666777,2228539928991595186431574940891,304672330313410112980163804,297428959638095574791593187,37635645818847963880676,680645825918229661659851106907545137880295,15603727121385874085372501009903158456693333025390132704113800742054614553227239300342,217629671319171210910768375,33797912324418076843256,46773628212513748399704158986458145880950144900346,455783187248401928799526140,3297028567968914685,304682955638128525574446334,2228560480287986919146734951680,3763492480381408787072150281473,22717170333583424789534391629159686,257527913670236370182446343,1188376586758299366501334972424962998269207374146444553,11062411080211254139453978545289241812091936014,15603727121385874085372501009903158456692485597072588297015785698336637443769469377818,3090491791218555206848379522237691186075611532952113704591250936378345795971390764,2282726176699037427573548330817084340891200119924605129851994830339143803603197242,1904751845872299082687072877185444147545572894363526228529157464984566907608964426,5298254863455285011461121526334067930546473604480427809163627063057743,78947133719417417920053263437714101275817733847488706382830928,85080734054256347578266549795394035032,36601366995456180788571,36601583203448168160607,422939871096959733517503533548954209748086490410847824090288758116,1663987281216199845507476790630,203122561970316361427983720,304675872881105928195972459,28485177951572433968501,10304662541230549940045854631140727,1911609144309572045047866596728,19148506262900014286270827792375162,17000257558824204214768829439738555922352543689711409273190678121070815105449351224700,28383162628575265561393452978352382742259373088783397193140599152568573309,244598073632957093009733976497927462272,2003734123027004012875890849767616675093890,3644649027684030510063299108227,3773344007291898349834795392388,28383014289621995131478799539676784278610028507844654566317607603090431369,4159629665732531758986687290762,696981374102832879579648575971041341119884,473913090099949039000690061,422939871096938775948864133031798229829754202201942763652095352206,296214868171627981108354447,1047148401282196115516387559613453914907926338018417175285241395780034439665804185785109519773,14185674222701933544836184067971823723992559248982734617269546486067513927820940414942596680588708,28383014289621995131478798442926031950422406943666625834158207867342167461,85080734143402544896157597950016789926,10385831793732464303987615941828007,3525793483219698919139366247849,310727143257440756616666538,760329427314081696769295600283785561095742343030283694,28383324406358029018398537358903154184296090424108767025069655277262216623,127825732578393080507371528273126698621110797775123067618049306375618321211778597154233788,15659882301934312215355111972314563,15603897606244774703573408909684664955392361674243690723364772795340444519373888298462,127827129108810614421717414180902452654120273850453263503469848755136069111390597614050784,783578022125411894842365773546932366056087690399733255136602661719490303068294506900048584947257347563029194605036278262654625743096538617552383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 887700590447073742348823525356853902259720326264859065742453853834480912591653876557361916004631140298069598051577365334715075982597308520133034500242466018300472686089815451216275994354647434401435532703019047323460766003537955931629187970208317552080567785644745053558255280093862976210649508095781354466671365637621235597410047019642972865803042850962846350509202874368850694297035316670192007266533590000720654927204946894909699586762520241245440055390169913959536091289776660773580795636976039031759358747592536690883758394047678593729500559983226141196353924073053519743463040375258109607167135901591008051153840517293765095693152364334044078378913239040793744094460182034183817373942432996909739362309487438602960851196432722447267411705780169930757965728094992001974651389440304113089400703404086111442931025458750521611862190046530620216337090692565814706617700425673711830434881085551189577079062231921380181760150447425633462132406733339701751841425459584477617398713522028984434724089468853136109149649366536782551098375289186326508602947896788369768284998497701188135729570792741228336556946380634896169067208796845774531342896114808481858462173438028840885471253528693401468397052652829588448365090787371950831916810288452318045600486949115371395948630085776438728040124234870422187004724944445149576480735330559429617509542540069125058193200291310408172413987386051047673907803874734834270182835518101703359501793763881476202474794730274657000309711612768300795479738594053336844351317250759683690200073044415435941284439638060410063218280478688514840529024545780318713362830955505075383947498254022417328083878316399380370008366018265146889946123914402309122840261824911863249031276186714138673743579811926052832249054955630296623440995106868530271955352604916703592247019653525850869368714257657255112029560640853817572787409893239461201864561265085483451102405148610363239024208355794184289365925003901347120586908563708355356299869069233489144366884563753343693740006662613119189111180118486978998562658818573381375964371827773751834772960478409889040063301622551864638342033042202184501856180155601818793595751112250765529093361061184282163323315264076985740387834840320068469890082864079250660042975508592531878588852178686995288680469663608044788165462812173382656502281926951572687289584984962659278763989010441022438027023464258100033778190492569631387363131646653347936885218193710096795689425066182223453298526976359495072070164691304491457804077239329594585342809364091413742494187400114546957808573647951875112975565957832379858494624563642724580090665087234745717051113794012701662041221808532141466501339553854019354515207738439944309552190805455390618043068918651384301879551749467935493727456773541202710794790223225912412422721224919395587416039493672430627405734831463454848302289076145404477622343805162961464002915292678368388358233018024862971562232101448221058745615002440773401704123577860948389932835746634888003729487130905644168557109870570564886481728908669933926067502166526207184930051596348103976001446772672259281660720083707776580592000262389107254431002997543973139833426366005307790581170786381670545614226638505941550868609359648451233081451705782901720826945614470989937695151578385941245748576658293042220993516768849289524859134633947216067072012838500818418577120944983248)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1350402617231220309936159780299466836418098,502931884887518183662231131,6302340107563948859748076855805874678281922788650529332864,51628770161163869059056245602761725364485511682935255930904330,3464761280073001589159977704944232688512706350599214724739942514564875,164838389539902347829720223648913825582,168832077873166113074428949717641895733,1904778083551345866113887893659912307383707154267887899508876536945256903844503380,422939871096938778141652041041145030669116140613441144510217101196,3464761280073001577175663877379296913644853758049435763777262025318384,310727143257414368874078193,2329322143131604665681060842867719872370610309837690804937423404551691639672691370558406607262521934392791502519710575626979366871039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5676865231586006370792917744225418684124214195525417095676106608607955116878155381018818862324069817566731260598704996851411662266634935993127969294510564022531649168038405716680307911833125392408576774820717159202909962303421614224848925967042058905674848308726581282674876787582147794836582608990597251397719546337735549842234738267197995895591593759856546433581656130961285452087160380758443508403431159295890497368736967590048388387926536790192848871051941145767215213173552901270888423675059468552361281172551915582620753916121395540535061224403748684766024072736442226526173155976298776095620224455635117768268630381226974854567330570282032714172662950320418869819369312317991139837444789754352155847503456990364760626996121739985476381565630487738770535638710058841914482646026633439533364892691584112920866706076665898290424580463970038275843181817739737157588384215297924622508127674314933300502959154014709740068213842232419087485225080530545285374187682648134233391202519115941276811269389945174434874188269979493482258334568135749031438381501220832406852769329554928103214997348531887066889566266831121380130537786808864626141579373929699808545646827499511638578324072149048717675672626714419745103011038019904637541816846502342329573918164927706688453493201715390966309337154658035296609954813569699659956760136359541616700368542477508783058283098269613026322265145733870121690095488898665694665198628258386297056953878548632382187216531209465255317716166016168632329321282558239132152880974715002011565494177629238555149046956485561859733090019060201230149850524230305392600617274353469842019154148362539337620748276440906056840603121519465804414784117359868762791410798681329820101507944231516262201150567320775592629755080684050687712965065482009701144972527939792621688664111239469901491048140900887987390284353886122339731441442922108860716472763478462540040628924827089002797675982364872098934066994905932209978616770164537219076575933623482241408909523491027126416024259798656936192683837258738322750879691728295363579509346928874900408272399350469747688191609792766263639443427939368493918938528152007355683922476556193157181887229841608094391416785169559321124570400792794114119315437876945537961560938572884639399621454341311534782810687689511549773994884395880375276496669723628391828127592597022715541932858297088741104965628633717587094252535034544095052794013600427505478961987432696763327726090893268469225644153936231209252069355049276556554121854522479492235815210161685768842863352185639639632877334755132659527337871013575221793480861933990155183771879706616614603654874760514351558154145427722549888163470258971102477161121095791634452989094195101180958556958555011121120273911830154222385752296149767761686920647564876808)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15603727121385874085372500809035878966286576039634809694906528763430226414815590686734,3464771154707013733671088914315039415508810895630632218441154133139605,422943688629297510069787532613051112007986551487130535871655583896,6302340107563948859748076855805874678281922788652945383759,769323143862409319275802217831364223458918728440619358,1350391978051865876213542984664092141953379,18256080250012371000543558459433317,51628966332569741862649676691343744836181611999627275924283775,28383405299362066830712070821776209385429339975206234304085174881121903004,51026462669616765780921023941315277234632327516019495162257842,1350391978051865876213542984657495072186815,29938104376723827339099971391496641,15603897599007769126237855686596838973420410732402166393702183716284533522829008609787,92085665562943715400302228200576526813223305486847]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1498996012046399280724506198672838650187389831537504188189537850979231628782212140094424398425547445882343296172290422188940032825534009023787644020599297503967360895542454077173372696143516780541587881611866256242394754842614251158248204480306114092652716572552636280999848233933218102355689303531919333353854605339542572412524999869129311655151350315635202768585718374567451639731923994841747566462960060896901035066024044952460112861103725937636886629566151661074987470711845019101636073500004345970799271535455333119803116340835302864261407997877777497442870307470631700164101573162373779956826593367044656911213584849775909879382352869072096058867327707992285363674812219712346970554776377164698514926916043664243979246182276237352611587279150257324249283042285815794255481115423882804033740010410300462488372495302699607318174774076717508705639252416571883400633707192574984827530564853786943681178728603446982176195116331963842643161827742680829856352985801022263521122083890195810417505699946777357318921733248287673891748828197075423105839409842565984695803709967237452794840696843764900287852215738012437606343157038719849653582606228224598558219696414972427485962866965943720112389452612490709339940488229893262710034734662402158472142054252586237130931241690942935624350252081253581361196985114624262020630418124780764792687441285730956572793511917726785238026935999989895083560947502596993489615265288809238561367233802973611780373727488286698685567670087752556854888660502368988380081657238851590205260629442821643990785890922376954556353559387320075527495497119250462949978906513154744604946767523670131573703797501355698323101426443303854125627880974324791384605581451852498670636440689967130350095507597020572881102009083293091357512982447378717471398800044839952949537804705869283167552583840457118554888648667282501932482750759183021369252862723659787332442208788565938115334515563162738294192529245801381409392461774660651388395877590840372010231484256433973236568150353721673493239180179632253314708746804937629284630955794431700550307658686925478492229640448403311006586995867149311820215966117216492583884378411309469772775406329616627891871170125466887822431982444806688595990054392280888514977522276754371987124865851463725459872431262801637801491857044713283559793707797159043452398460816643519839566737213026291556061244031124512168429468260888916014205014684375019411457314141541027854931330519027958861429395015706268834234846759158509592394039859514682089489101826536252794697172608458117391358578006026481002905583499103080964110616602170199640474898760488019015272853694881418204062896464695075297333184719088260163414548261221218091793999493803785427517736283490197578347606179738541920905061067072073513919008870176801585426854284941067436)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [127827372112899764532892137881277294347253905844013395382395027211385126930718096421200385,301051014153925468938707768,769328626411614851043466413062240561313711277911450425,93911516584763438806693811603104833485859311723346,51628966332569741862649676691343744830136539404945283718456225,3464771155511046809944248426517648475971303194664041259174453036065723,1677079002573745835868453060621628267963326,6302328130921979040191509559193980000742088162574243079119,3464723424026122452573096717368970735354924012703729080049741373285345,20852733803551824626469559977255906,422943688482156982770320120551003476979697599408641569109914821603,1904778086091619897336343303354940199788681853252418005883503145967898439499817983]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 41926397743150825191231272125402397088109605968777166891146726695667043749181062798601331964772769382078779770829765319607380299112748128522444744618901582405001858259075457572075907448773481013425735644458215072661490709104145810939359647776669420516315451648003405934477429939336782498558019120414911696914026875063469148768069028107634676453010689845062057704155233609853212253936109407737375823781088730598472320030238174611072647070742886566161189116477350334185801644438147979922467972766509623467926187277020167624557475688350467870701477313914478544651687413438875880304121561281462642970879733363724542977980531698460625408439107704758335605202610399005596707285949115500329626359574148145683657559703239804580002151235967929160813798935452194689413471171616343073458546177327956478702295481638217621243345215667071721735174208445551327056931514454332302936339685448039271854421371828701811759751787359323295466808131438541738901768288809402440604938372568073904897283451232940364379623320150866606402741682013858580489454561409346466948001968208278594367438400298205137697157050501639768210810364092866637234483680227814685584600611027482198034576196912117631303262266106943640246963770693657877340658271581280481623649149718458565539973440639897698481440138261468613966514943421732917520949567362727496281985720245650831053409487872050584012213823850041451396904087696522001064479381525524248178095407184188003456582631145516916452438162643295623034732392359678045905297599523798605534799446270328346525802801838284368684841633156760685011132487172150637721491324994993367271894542072882170881814801456664072366652870024431228425858918322090566857315948281326455422605608631601700711962383718991033958172758531967046725767776084174912746772503194467776100930166006691444596154278525465360707942897142988640918133453558012840798061652897255277861960531546475808928023659983449543736603607290369069941849183109447950331785214815409648097491279102603604485556059552389969444646054040262629002767208116499127420782381686136252887915148512611464103526007288789274703962255427904881071445703397228394705857438674310500078918809455778552792772125604825167397459306753145759419633032282796625221259460521211849717081678156847465835293095552850411784641159901916970570933766455027623161263659954623662783249257089255208111482256369947466885730736594278248215640424324982148707636402461853918874951312353396296835692218921537542482915102040106556813860426871046920642431765266986795041273277957293469900304744505234263844514911882833445081044386987716213395561595200567055212893671787610286852017046134510438806520707082688371272736041299533620797302175684262091694527885906464357244987145489337877193123854214921516770126734275466266886670300605938411374248)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [31436548934595548849559,85080734143368687593267697176254227866,51628524928940929216536263205247687933840952841737422968858012,279288873571240062810695069,2228535091960331296396007843230,275659882106533243115152800,3723878399124258614872790279586,3464723424026122452573095334646531881146157190283556556885225287853475,297423793973223808626894244,162183666145628870042725544627421128105,28383081742150835473122854861593807039105092020309299308616960130078352815,233350430385732287898363314,22798696196238291217357231226660280,20446778557613037031151645507855816,11463868087816043116957838161783222536521524681,6302382011008143745200861248695371125601243773114762274250,303468127941406178757715404,31436512846421143692749,5621571819972005335964021509858305190789195013582976731838595773703630,93911516726327550640616998850569073431154334770639,28485141944798668760528,37339525052583531095505,28485069849815329580498,27451998116492703868371,372358007833314454061360596,6302328132384908088559295190388416079781058666757629552085,285340291827831633759872470,1257898213499882300444222694871,2446402867910741228296811521496,3723877190198438989235613902297,1267801728500530172937626363354,1881891329073755308344841184731,10304672454430092253535537210893788,10385831804610435641393031767041501,10385831759876785952599403114964446,10385831787685473950608843332298207,10385831803404314033122381105374688,422939871096938775948864133029138962373384761817183589086144013793,26566121987203516966370,3464761278064059266718869397468499122791370986501895049283061805360611,28383014289621995131478799539587564964262294038036201827444479024817186276,26045809588247052656096723260862129979620119068622228016891047958753999142788847052261,51628623008664679910740784026083658206148795015319490846402023,19797543378680824523145540501349865,27585344862694772468870785960682987,28383014289621995131478799539587559514426781153135391461700269774358128109,295005499630151183516181998,1350360072766606620770122424884635897210351,28383405299359856506242545333830226852019577787395298119846878275167364607]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2270860424919056091212659894161461907804845319154314312162699190917038331728155439699213567375511409830498473765714184743814701009546184961521839245887880609833797787935297314827436810491505412327125171496195355932934175489022750847859403486110130412930925355191601772489108595904134766238096924072602350657819194384334481125178392938269936758146109190178999998441454363251681425179796820791969781612538507376402567125017792106151254721311151289375381144426066006385890321582174974259138361081153434318224264754389843120098060277527049982459618401728918487375459090926272549385121399907956887528432904165850425173443465864892175087177938746188078172494150813987604335461245288225758510680013824253522985030900617319353701662171141316346340820194827580365276230751093565963343810828420721224991819056863294695365459085855419381030079450266736852295526198243603290698070071047870361470412885257410989647509560070906524999334177447143115105503561668470787248825651866647832320352312078452828103462422050525884846696948629429182388118384896934403134018046587777250072861614533953536341047808883523104255666448517603887975465448998707576752643583559285446747581649963417214907717984742367358845960661702926654622124474023945457669330432418366803554399884006353192812487688637061415684408217575728959489767309228825520456423601576577932145365390292974021259431672469466756882513442574002746396293394945072143152808054115401408685811300060640660696491388098326589984633654771575704605357015702254487343243178104745108243261951293791291315485741792708206548280292793627268774835425408091783437934699198146956515417856112533769936195032306280624287579703351964360754804676342798031231108381067192425974986732394128594901985032976748320862948894112029540538166633541191807179553109205775259330794254780247938590055663743769917179046538704939533222027159446200576953263110934776503295432672314161809635890727155049532154853571409390241431820434980995542614964088879253899956407194507570178478188075832834972598888561795015147456544653106101846515386476649720594917175432381294929450110788194348043436849380667801128951693685675197498177986269130913482391431236788735223774513023773944887151388219313315982626998998460363420187147847925552547746209873909110740579357561258734862880525486755346780032177450844478300134092522285547279847877968991739982081824822502372592927675659154636430960751687120897304916546765876870515224756730259426801408281178700439012041042390663079583366849942885367973541471691353355152180948476841238393240244858333153630750459415168320039119434515968633772978560890720132886101492415519359296495525403788030486970117029666377086034815252359384679210084724094903585613788887517564732976822763538675395484914125105093281652716590970588169313683564115762951694174883943407269863830173230909407448616599482253568878710829637972855499774974246079711625176877812485828094647859473160065753531718658401371532646497399434603839536063466493655671535886754987882461530160)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1911606725720008985452592539512,233349397223942375017850747,51628623008659564164377393291069022096405705742654496027584385,35273201455162630580099,2347382170106660546211473827718,5709671416650001301326826543223673085729482631,3525783811222792113367361431433,4468072241212073867,6302364053172150434713808154229311657654579926466490148752,37488251812315718526888,20447046011898444968406301624444845,93911516584763438725564165934499953710197009426356,301051014171944261736048566,19797979183146072394007623774644151,307103759873319880445732793,51628623008664679910740784026489494592914421818318794737985491,51628696580425821138706936572035688368825129230196707534710742,422945697596071012411021661331236770086402944971158949083439572965,422945697596071012411155482140634269752872998292362842923932723174,15421772390361607228046984462815667353029713421664763936374139625031614641174851758071,2794030568417820288171816503891791632615962717705654900583838468324315020739356671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 638286684635203683382817829066202923008892441075773425723280986400927133780239099093939004155666482445926945119081251101146803017318124940719459899398886345899423088669168932864137809743196781210085563470445435827722878478198088591738651633051754183333669225241520585856005690647308343032956683285012234384107960772144902783387817523044876231696949581281508525663639992773072351234460985492291243278026742714996712669498416282210823643403947894711782321833419464692115049008622750624383429188306134028064707940717633695826991600579441244717848886751593796326399964340142679302435451717993754195591196510508201623581250078253452504340237032043700087598162296357398211163323295412271975659348783500841045231312520009952281722630995684094494052103176257826176226378005138083201906961245963538228258659436439772709907042498347554161680265295261919326907884553350580145886755428923181498696768087109073342813801302269521821894730191177923664021950054830568060834947519643621077652265738162246102680818403198291329509119512279289564870143748092490112281080978293564972803462111203309586501361441082377105541167766109743782074236672951075734709452487988402509919300224488154954016347070013415174917955315291453450205319175134851441444986704425296714302526208493723791596285978976185749477971960835103719806478166162289908946569070969787789860416287471274053881668121583252137582565704175878703110540490467420536519137618545978618612158258177024047406969310726578778275955452584307451713416773375733540820156870166431822246475069381990269585032122793519390467465408898437003509288955253159833872475591906448372417248987075775773934458799109036975796402041718040606881606038847124843055049373920857752508521201711442668999009288987722505185428948040904545674479719163533648074101633286976925616135019419187120733940058954394726379976097939866488274661483720104091906565972723018212194548573475344380272636104579657647923547349486894234985961058297285656060360627709513048158835839133509970908499632218458108865422256907166348521240616449529364258080664632440254022564986013726731239550588464404146282755153963040609773432217220496518859589653426872987821493837707121078625116878342402871251795883800614163566005360355976036924177228701390088284136709930676060311753751025440329773670472746933700087331054950366780681738123145916213208395327251265334084249450858922978016191936404512819225030722952876024514164462964298927667636469570226206832380524238241299702042185330759406180464368939648658354131030471770006084706450311726786194487619658789587346395700219335027389224589316682886208136155857745358537600536308804667434683912066269645372728196153875557387892810513099819285915927869536117021935673971476044465549733825156140255106436019075076840492272304271028193250299714628042269594664102298751212959541840658799500900891838550483871125493595519314165979313901226366338600)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696982703330828668123036808334367241250918,696978713942792017952130642326770531477692,1399390646588257532202663510061796566640942,3723878398533872721526152505648,276871759909884330202278198,207958264762254177512859974,307103759549111285078337900,2456276161389608552295063923062,295006385127916516320356732,166168915966501173867060172761350678909,6302376025793563313351585784538271925624711564268540406148,299841055262570898324761037,207958264762254175902247375,299841055262535713952672210,210378477620868030871775700,307098446670588099741788631,6302295194520946346492817783215021683921075177993398528511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3501623782196033852048033337777309512056777945217643634566851115647602749829824908536650653500544206721534407310624064963729842025209836927138091053441149399906870319532171694296526387947657851619293187656300883500143591151493659346202914966716439225526798937912217102822614706515484798942252508494618081783867112832485598842328358398410739508192999603779896436487260261051011057689551620689447874949182750725728034278390725872298639495642452852942499558299200897805753258771286170988361117345479842037360514462165024627485628934467993053674199179242658048857940899650472376107905870157497797515492277349820882981914258032740320117101809127231384231389493885512845018639513061563232075667535167172291455830460212141290326952245845078886758117333370297230132157288773545125239656119630420643921074599520053558829594827684240004941170111195903851108041988534420680558800936975718909527684626854854789366804802789939072310598808821287943698151241259014996512323788479021143850862598856792199988337175063595589469593528538730218023872030142800890104361060363826811283855583393292902922864148578060142893489296471482263332810809928782181934573357078324785838112480858657785271049659015376412228291778889898249847656173427076080165015818868156297414234435471279707020562050118373239616895133160211286571101043619065963930840695624025348117185024791577944913911099318805006052912482493461114247130875342437453267554668454049571817905443490222438885407664546324945665372382742595742530810696354453336810007176790190653243476402249621790496315232056083230006596110899902021723713989827807618637856808234576745848978061906930377113739464030943643760619062743493404867519569601038225416823977154113272364969987552100960216481865227739443888138343347719025697292114215339832148570789411508087973497071270475360535005923947184662814492661233653831467529105270760655933655088395908417773692968703514807545202890064398804581787850215186557485749915230441595819213455344046898454661332885067166924106712972956168490585136828146360366043057992841615111514876096051617078227075854438316721316287009095928410215603227763251153631628255726378809170247556561314698131642467748404336671296142003878633232819161911485028558126834572990754593862250179686581458502582944570285532051358800419731227333093848593420012580793322492730496350824320872464409849697947067528831604153151072617968602527058477351256841814203764481493872057134010383927065536484343453593593359537833341396610968655206390395029080359736953470454262071801052510330903234922869691801464732264854939574194772603258772779758787600120989089067299126388691748067374863331086157355883678259712984869573656375623378657397239961837967150887955651339216849351538543371938072612034333306587287482559506936301614264311840867693643625421837725584896323716246530407595205804624592481321010964419915727880755991958956108981918736891246985750825331902409986916974457887042281666009982271679257323361098581879166651818203080)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [224885587978687512600521216,8609122229326007457482697016486310136326072840,2416730996874286876269943761417,3783299521305122776650426034707,307093724520278011135437333,1399390646588257526156706192277575044573720,2139403409131369572242070612505,276876482852898320895093274,3723878398533872699523302992411,3763492480676610742041685404188,276877220794718876200479277,297423793991242609478183470,3723878398533656460770491017777,22828264235498188882386364478053532597195825942640721730582672462933791186328741947960,769333010827323881569724559780397021373109529677802042,422944894028969168300779257413484678654010482813757233043135146556,32026880723170248698429,308304569089632041884658238,696982703249649497591336151901919766653503,279289906697023172663290435,3723878399419406447471489755716,30830530399284500837738257286867528,2505867516734332337680407636555,10304702155317857622291826936687180,1257893368645937763517066947149,696978715322273208254870365990496103869008,1399390646588257530993737636309406078872324,11463808176851005773133698705851564696270154551,769324606791321568797834213092580667263177231290477378,127825732578393080507371528273528506682981309962137120632458160907954295056508140887681885,11463808176851005693900698716646601824696413090,769323143862382095357058238160429695848900600618429439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1866031711276865436233236520498339293066304941480716011607193230255816927075397101836012215753516428799587668295316261879071913068813519345609833142491925908063587519097505247485099396578417584469077644448173453537178774142824107856323035743073732063771146277775972431471890476908381594943473993314157237466549045226225218911017466066943032329673463590912184001048670361541708454066830355064933882334665952827583661010522220204908912654077997771422080962635418434916341531858485227913570334547861573711405879890913010342279017998587905692890446180857025352046620216576194126514481985296929492151327464012186401158749133677316005774159199958308254673931569029544359479882409813193423069662825177990631081231354978510946178774096596438971529127046749745621154135911219792914538153947937986848661973992469165850163868776513987658306120379316421002143535804863740139914059154820367444053390041444620098444836650960428693745519909638138281393514751994076049549809834040353198533812766971058183677797371109559827239938895096407214586034137065739851842801405807421578047791287484990803379826088607542740301873668095399078026678890712516956774663301615419404082872774117879881470190746218703250495893145081070701777244567914465155431057929790222369708695559824405646726759423446214881053856448070773150128996411438472205222826205759321545970422143240564416210644413849929592661937577526157208263504638293166212151399748432525376984203030649678904365240272099943883170165858127757217457568963861411833262835559188718306204836740869990683061318857610538533543888060769688454477381864713568782922765065262254838198808644308884859714816094211909120948647088550770843046896583703413870049711004812572700556712948910711317632175064669900542774022937329288963143672542022579911610012192672985452820536114843090429944536408714237533458965400148489666739640426955006931196078417144496514359766715017328681370396898637056759733417239969271263368689274460188666811953951179307510723209538989592759710124057864149549331327227609079162420387601697380405369860885242912553211523378109597109242679805658522399002724709397526145693876334960708332297083043621809030328008425561079541822019703277841232533467074499715399664407724967178382579281286169584637459444788899787021698845183546541702151954844252526459664936906805549270821136450826875763666674668863368442671342873874531581519617730015860407651641379994920759881131429570833570556654570050817613202252731106145381010221234298718299609436447760442142799495472529610106860949339960579439202328326227257582143178740682677249670305491408386498705896306024379078347616403646654084874161633252592426986595104491868750642621799508866773274125722179496993582331362085952958879511988821182662281715406875131905362850506748844868844412720047325200651619380103841764430764163822583044313840178364500220984129118778309573190272068602167426846974696521933971921939306435727376376132275006)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [257528208872184745869028418,1267801728500530170732697529412,671442195246449561757949724058436909252768904175531488757715184710,422941679785081730378799877326242743077171785758472768102897953865,37488323869908682714195,3109858921119466405711731141794,769323143862409321935069604829008987888852633401044231,170824053538605655048426048862008257800,3050435389646270299072333753609,170824053538605655048371911089956564235,11463873534994966209873980379789460211009727820,1399390646588316965415726027974535850372429,11463808176851005783032382874134334604427275598,769327164419186897877940960597478170070699975342697807,769327164419186897877941020021018497848143160003669328,769327164419186897877941020021018497703992787555724625,769326799043777566481845222031240193669712112522767698,769323143862409319275964447397633231842918069951671635,11463873532333913851978089721939387317126311252,11463808176851005783032382874260485971528527189,11463808176851005743421928837345047628328873302,1399390646588257537038366734452928481209687,1399390646588257537039399968318027585695064,11463873538982974913852792710888508531731213657,11463960644619845671653113262194356716758773082,1399390646588316970251724454338231902023003,11463808176851330321401545295824443460763921756,11463808176851330321396709149734055182488448349,11463862643298172381944841042312720242194132318,11463808184827185073933063478576505156040797535,11463808176851005654272108726870142693651393888,11463829976190947971843885192079316857617001825,11463808176851492580669909813850236348581948770,11463808176851492580669909814048515678465305956,149450006225261674391981046249242694805258883968360,145065501313268965637369991751093845746291086339433,93912096578369819661228773689579709757279733951852,93912096632838927555528365796952311203385501429102,51628402233513034173445328739233241767341583421229444648807791,769326799043777565152536056987782351898264243667348848,11463829976190947971852348115538477030869183857,769333741711968798942711980295594124341482623478410610,9612581355454717301710268332012565599610121409722240511347,11463917088476879771722748436234805513983241588,93912408788802599171122017357939131487656166698357,93911516584768091834974563603718065019679965326710,93912765600725775336534111770862887940108838120823,93912631796254584477353432715121857971271226502520,6302295194520634054375650480863365126292364428206896459130,93911962795697969717832188445215621065456601148796,769327164597767100654210838664414547199307359676935549,11463808176851492580669909813850223154442415486,6302295194520634054375650480803941585964623049003626540415,673073237361372436887624815582161972112000524870110319740541545856,1188376586758299366501334972424962112699369062463614337,11463808176851492580669909813850236350729956738,1399393307640496578596142782022701347646851,145065501313268965637369991751094115999659103235460,3464723424026122452573095646922309511038425433732347590539583712701829,769330087422461559019244628474580984641031046006451590,10004900213916384849450005170963044750616788858580197846407,170824053538605655048371911099353017737,93912810202216172316630933669257462825433278328304,769333741578142547021183661622813379514623755690585585,6302295194520634054375650480823799406200105531486561775090,143238624266605336989615385710199536921198426729971,142142498038607159800962622085662324656456477322740,147988504587930771473777361416527456735080207494645,144700125903936239907819070542915892007245563964918,143603999675938062719166306918378679742503614557687,83767947852194388746679149714981096845701881552200436121218553,6302295194520634054375651454567659913910128525017670364666,149084630815928948662430125042835754639864244874747,5675491713306306615553355540032341793680774888986823612673613388918268,1176403965345284609795410386289866287591901047739559421,6302295194520634054375650480863418323750811969158738226686,422939871096938775948864176592593980413528051013307636970829819391]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9064633742154970124638367670972268835367691750692095815642839298884878155534495802963497063332593255425564101960366165108001558755467225842011804165647335729535952785223493781372800752653182131537323503928572494664413341405375218743630655071149795172108664798742286365508312043997356664711929155380285831915882816112871111090844239077049371296926859603884799890248434424373181880148210918166813179373181243075003949861006014899603636424947017863394003972634398120596016555737674788225451665054769428739873854237052621786723615479868669980522746223746446345101888981623938663998511661629202838520231208001597339852653537519294828072088646051580156538985372682026609022523251779219583216674938855964410880841218000936229920318707940237929537360614525078752269369374027039404237305535376445232267757972402987505513064358278647785508328170979156373083734458147628780206300401189240332512699642311842059433704957307633357287988857893222898732816200201560466601483664682738543013815613961195892194123574782804082716416540150882054608721112960210495534818276441825272387977251419175736073697013680068353839436346169535095394840542987538581653288825304535935197545529941860107116603745033356454764788096844506934944705527747087256183411745070555435797907776179400487389583572305404299010125044287546282322796153904048747212714459035905996215247925278329880581694112577606872269600258930810580360480096781382599185350778629793764761529931018939069945979706762412122803973648441143315649512343431253363260316362963102820452981751959112584233141355991294514305749412036121760390744279074017097376232779555916701945478206289634126161884995197835836701768683541488040188091362982378344288289875593005728524417567933620088303105016169914666237205932844858136336877680182314873611400488315647848858428367606868832993387630764159675557979064177287620258832116088313631680229597812716041043278421755551223269679979696802562824278248206071957343989332799600951624416363014874436339025436845610501822731399840260987312007274890159795729409994817921753338267325111790002437541574726069860161302064007480598866737351353962350849096952325532549886314998190102523331695484354052968223541620227682376241559886929576849880489379846969378381387211422582527625097152975916856942256606819398869495079581491804015112684066953246649224800554107266340284870341953166973264518791792042791645829859506193948301063209362620602405084770632806969399313768008512391880448909192357719500597049178007550425784062328840657976119488261090816243011834512108319892355539159796837094560178444429488658130877459398044225348297333676623316315608268552640600568452580421482827397395486305882665508423983480146357143852499962534945424288955660219058203457918036770124750100461232295236678642221941827744092456476926494709339763574452146819442628688475540903228193916282388929695523911940084200678856163678834574925025324552913714562510670760838763822891193624930201765505076470796198385858755091303444770607033700215412809357783210743170209829946820163431696328792720734898773229267996174011987581339958425684763786198493290164272858517427452139817690607491891647240697185610973)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302295194520634054375650480863432832927439378075176283649,6302295194520634054375650480823798198898103820496620629507,51628402233513034173445328738908703401805349002275685042105861,343797081854087647501765293983275185368085626279022053026166145260794968944135,1173410809992030920618929239747627636671157389520842248,51628402233513034173445334056713162081626362606362404952616463,1221301295644089947442627584346074798659275983712300560,340167645148905946051871247262560316878495006898652338506658535001903676042770,1904751845872299082687072877191431919976790397795097659071161160475051656974315028,81963158599420112519280972175102161774019641622989678853893653,93912810202216172316630933669256976408067697290774,297424236713100378507423255,51628402233513034173445328738908663791352345284656051742584344,118758471841312713109703664762200751392484300566041,310727143599769303879659034,696982703574217583366856853408537700707868,85080896432399606900838214405924564510,245252951054120384636087392799660191264,51628402233513034173445328738908703401805349002275685043187233,280504588657459513487666736,3763492480381408760679576809010,85080409416844726540150763723418021428,3464723424026122452573095646922309511038395673602199510256217089683009,671442195246449561757949724058436909252776158173549297083777724062,84415876746694950044855696171990298271,11463808176851005654279363905191378748664327969,13203641920893782702312004390577990345501224742,41966082511910653950055888738291237061078638452119496211562163149161508647,3783299521305122719464814522153,20284737160649179937807856760139563,1524632500164478726214872552871754740674350,11463835420710522597656078491111949057387802417,6302361055630864868889393832648278068775831456354091282232,1399405270692527979570752241633109321592634,11463857198782330095885479830945776643345887123,2416730997464690779610332049300,11463808176851005783032382874134363191729598358,343791780194002863088193292794527174543135121937036603704810947196374769119134,31731534688199157985183,232513653060583384117074325829032216810373354104180786255283955452057666334626,11463835420710522528319344819108951175292399523,6302322144612387624520255758531445878244428551924422684584,37488324131594597609389,32470161148235592413103,51628402233513034173445328739233221960299479007517357761507248,229723652998932797588090801,93912364187312202028716385311838499084084629090227,297423793991242603572080564,1904769037294738209438495514749288782889981164087866290809211386963182678879645625,30923288357050573439965757254149904344041572568158228733025763841861627838,6302295202194276011835190247890309765447043917079435947967,6302382016124380752208552073691866142350447615623029993411,11463835420710766115317086396836585013912154052,422939871096938775948864133029135554562129005973981998404644155333,11463808190144097096704945804381300524531986381,85080734143406167983456963770077589454,93911516693660443091539786594989127407779412586448,15416493386689754228425211498803153,302259940063625287484911571,31437053287174132051924,1399390646588257539456218373653599528300504,6302295202194276011835190247890309766480151657199718248409,30586745259802043801457001245650907,2786699488504518508390045282410542509268487172142297984016363718021679109565394913,46493628115405263794613088583944943975827155344233049668321950920868540393,340173277405336731981206699513005677400938375505641705856683241130369057697771,93911918172426843123500548451168384260405290479596,696981371668339543485387276937086462898158,769323144754466349806948676517543479473376803635474415,249917580774117165003100735619352637424,23042055352555132662802367977926641,23042055352555133149195526585757683,2545511821136540349701912440820,422940675350688426163524383213511775509867361607174872055535775736,20852832838750539301373798058864635,646759626886631471125625186320076651678027866191315981596923703294,307095643396118188314669055]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 85410876580516977833012834479385280107963933601584351714067234280736979861566440623216318049247452929165353472688019665605276687182892256082167489790028686531603874758327474105243450815881214171246516273019361517583940708148076348572637439401579107131112962381515562464218438164157885503279189831465084971824702799724588713752355268608426041946908263464124141652943778959348224178281423428538059806518956693976077715753673795707099741697521325028958452780152550514637808019349268415561545242746983317678092030290262837990836524953074146756000067924123694921144253820675617716982330823189942895029067399258844540526703645649250313693097140446668961258154381420079824203125146925081177936686594734954760758713821089728755002098873018320996684713888636765730970690553645415487272721682988468441194678402227842685326160969461386541456790212642669802888966835530203470427817603496866090447471097981845058204213503398472327239141335610152744903895602098990271055657627511842788028546996552969853883975272899270262435166412013034601291627870814770323163180195069825222895782419456526092072053563802442963373440284965537835066083448699957164555993852496805139682271298494007819294651689115692686495746308696283519109096561722671592548689321547085155327562493485121575335477055309850935160995751000947837087409162468884695591802436029458143594029510774952780904915383744693932700729069698532669814983041049863565779823917820021095829714830428659726853300357250579165834788833705228923873632077747243169152247829674535044947024131751108763451039115276956185124872904512381483941825955231238992587653053577329377894510184790905081702619110022189979637688290721492708922443065612931729819825605787558350423901045829879006599919636625531691606934658970105612628294825412427185756511167586399617185526040617270096060777331712646720676254914680043002585598420978083484835307526003942230924625998163228166783386990880214025942414907409062100330372905450533602137274586073105228944258599814957959821452414223558270995316534868524671514853808560486167908752769769158617581369666399645993248823375831229844881006558380218628101500754256320357963043783840484088845146435889073815000059329881468317042089653816364548312440762938205840626363750430029111449729442621289583823347192289960958699117018313525751137019941967429995256697505100825335710952927081719911376334670904775248880039156725251876815813809315292034396748983096806862959125938594224990868963612223232166866699351282786733579801231721706827533721216830511547362608915499616200198611324507715424988782982669256285800430811355338292173652962890058118953171069883238876623906174408935810062829963917860715365694620730842407544272135302060329368568938771123902776860079764186671605151103024723313762003895549084339124829402848385011344348410988475943301690766346253978520401660069607154738323895362675298715593020091540525946338084146780720361835281791801608924119390978900805319875209898201772966847123907705087058916612819991667132570433683864019816541616442028628710646322353889149807499049122488541450625230798246433333237558359140065926526510995641270712831535403408287326447078401605907350307715032843549898897914423170667098204715014671371266111564501360782395974086002797441489455942532166316816643334533204974979450452490924172609213691758464950920166553124)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1399390648210949347789116794059112725229578,256315298033360053704994912,310727143257405572244058213,6302352077627734134419553743119043357497676584943988650090,769323143862403875423275726682301458186465993261723771,85080896432389933723465926091082084604,51628868240879947405029677893655088134212081675487120150900990,5621571819972005335964021509858305191519708380107142358427653653836033,93911695164956246191141871714812401494525935497476,645113318860288135588332446156473130552129787966116557632714879241,93911918172426842717654273880377293327358374588697,93912810278466675494363530867920653861331808956700,36602538098514862846237,164844069446611613178221938290722386206,295011108070923909943046431,180784175798904427588505267738562015520,310727586555814253532688674,22717140643576434645281518821978404,10385851615278137120480061341610278,499305107032317927720137002,51628402233513034173445338710147160369689745014280661576364349,93911516584766762931517138177974562403552832401727,93911516584763439374601276878131370602734172909889,6302358062475823841967879377027716426287667809350541783362,1399409922990443890042635401988536247136711,17850659869129711178021373298782664,85080733776903376082990629034071470539,304685908990675565065712076,170824053538605655048371939695782146509,769333375801145551556887443638998774071368821373284817,43843357518237687300238142332830598875175085845309515267544060795196191191,692809047034461256781415471195354222861394904152858598062995845593,422943688629288529141824715343234480547808390314115556227029545434,310727586555814252727939548,310731128330676405767254493,310727143257467144896131550,11463808193467167076263713253680217329109447135,1399390646588257533411589275604642910581216,11463808193467167046535016652631406028074136033,1399390646588257526156263254313009631605218,422939871611887217273021982290809037776048567316960455574762697187,6302370038752105987311769452838340782157833337313529573860,6302295194520946373719396038010213540857000844925626364389,11463808190145557489617528691672519274852135398,11463808193467167046535016652631417023190413799,1399408593762448105126762498152870141964776,278655638015649140989857842956513613992487769036068132282815392138593099887087,93911516584766762931517145431529480082531787616755,2727367802352317415418317952240295076325555128084071324710835830648837492475998711,3060962098120073582579545429123962284192760920009153827196054198534772522092311039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 147194695863150850438119795654249399674601471875017901352034427440646999047186666710358509576285797575064969059845024306347695769234079583790943583813537500772020435252902118224196956712679488047897473087912417845073860036020632736182624850834547259325491448765457403943028503470212868770611938514848229815134460623125292932376042912264821643520013523911011981238817744780174927721425862989973524939343204356166829244286816619319550642038540307328228919714839627284478960047844668288681622740741531955964467454234041055027594490955721078496952458982599157471213489279764461306467507035263642890007413926612423673792104566987425181912787631939737687698771143208620535377982537545798535447400103479778137024321855403500433105483250205228107553856254864340235811987893848586909307805818493807488753926404764868322789218226646269375310978684849645750505898133562456544137041601811412039060595711404856629512398995827022120214864815196045198667639591598652508109288679680913468956237803008104218984348456911687859869756369128555922901983514976439395034633804165578033714761647920366601115706627233847030662997136207926743699841312657640655414728470721848747086545686225000372543807980265794552519063709816801449330879423713391846933010002885063879010175339796383253121825812446962285481185747364369409983656777699440184341369565711261875187689646698522779890978974342820512196756631444875899815165670103002172068016782793142000956945631239237659467844290112131644350719824246023986414804045200407773882857063435869086426597524058418602095391585230520924795051976390892494244241660003378786287010498063669514359228675020421769665041272380413152380560587475408456276344296620856769919185779753792442069810164470734066156091594557192681092451144217547677242006647481937214237055283982355218477344139747780865227491012890378663499970548585224339203336449638852083247520517566941578602015457483776228544499612668211863351104375989494105582786463208957272380246975537313920815519436375118116378095772823943698122725430269905862443162547563735677308679094837133811891326300998778353903973201761132161007840185355401716136161751267726614383015023308584111315867410697933676765812990010089085170682623929442159187813706742840033748608648383721010025494178863620604585574356593335289558058855896040204715941205016243806017035614767676728722350729994673327915701061009206965968737773308516885159226921807403777517848566421559013013578941762852862037102354996427932510403584515050027520045367924858473722579726901410038275393123914192606951335367993933352112619809086155804339813338766355283990084360487868906238979545850399980614165415529030435882472799182521316638044065909081493846800531807582551568151422426750156161324049062446411637595715354510235109100097789533309786466906185491057789699176306052141083189300050862251393294239214980160062994621850176351424321993357202401258106627800864551862070891928003261299987488672144418529603292809043568288227188694967337875905755931749944265660979435776185613362315153254343901275359562345120241172969480604369872)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [232516635356472847201146785294306293143074654148761294852435670037055218397727,11463808176851005654278154979497889098311807520,11463960644619845612229571606179311218274480675,2228535091959916952034807558692,769326799043777566481845222031239750947854343493530150,769324606791446809325022381958232776536634073040695847,769323144174646979297693997556495671279347779897799208,6302322146074201619309185107275001610339411236411269329450,2179035628555872946535811691052,10385831804610435425213651778187821,6302295194520634054375651616866550820838074535923315290670,85080734143377150074437397927974023727,686227028805176432612795594465125145449183151278197777829001605680,1611772695421317111137172450790784971354673,170824053538605655048371939695782146610,11463808176851330321408798407804087490529604148,11463911643959009036707333907684802143750337077,93911516584766097992980876557911784517506333815350,34092880057020468802103,93912498013582734452787585304225268280568510296633,51628402233513034173445338709984861478781635539799145655874107,1257898212319074416781253980733,5068976840456377446371416740313256940259581497188963836457995786138175,11463808176851005654272106070034438971865838144,11463808176851005654272106070034438974013321794,11463808176851005654272104003026283410609779267,11463808176851005654272106070034509352421175876,11463808176851005654272106070034438975087063621,939944692438243164853399809837451276068192977219924550,11463808176851005654272104002810110625274376775,11463808176851005654272104002756043243711672904,11463808176851005654272104003674801758024741451,11463808176851005654272104002756034447081583180,11463808176851005654272104003530686567801401933,51628402233513034173445338044640617547141089601239411931918927,51628402233513034173445338044640617547140646717234462251954768,9367382068916175084372932807737857699901912782119082799698,6302295194520634054375651616866560496377404662821072286291,86178354918582874159992092852275470245727588139248241882018388,3464723424026122452573095646900529445956969725902477466827725637988949,422939871096938775948864214713525537827764037898741827130969436760,51628402233513034173445338710147160379365283533757426578010713,9367382068916175084372932807737857699901822652955957277274,6302295194520634054375651616826936735743857437218995745372,60668213465971403535763444636359791243764115993621449415373405,422939871096938775948864198372660197961456530319447423478080877150,1236267072410358393325033317040343091446003733220995679,54642195800000190002481086790080065037129117191747617501229664,422939871096938775948864214712195335919718871026773195010777854561,60668213465971403535779786168828575219925130954525512743563877,11463873534994966338619744465469008800518648423,769323143862382086715777785262030129496828669401674346,422942684243959025650608142648371347263981216206137792804983026288,11463808194131781084059692537649006167314543218,284126052769405849864483545,2545476757565170947772873749210,769323143862382094692119602838216538316712807903933148,93911516584763439293471631205836979774989356381001,93911516693660443335077277614884932289156380767082,6302364048786218100797174787151146411092321335114661770093,232513653060588323644049445385327054757298603915575318646533701335288694715291,205417628443491791669222586015038001674902521546310591985633797907746803321771768633275391]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2093384445955848868172695913315488298519559679966339284011139432509526852124866036653108068644456642010151359131070347730811042030931664799177260678019769830909996252229736851803958576715516052617674573876335644197790097584423849412969935798020376555517599558255647473127720192398601154308623596247482264550137843400724387300046462262616864324091752020030849179820617399359284902933529760516573604986560924271264865401112156066307672084537685441559673543881208191054681459641284263836153494358085992129547608413593516155549242045345752678412455111246633624060832980804899243028685674595106104371603041829384006074053828837572203849696694772103987088484008786925237345170441127864244333270975587372930287483135960310924561333083794649455933046452454591006411913531662269642401831704937329235435642629744656799654255978967343751745461132468234078752812680356188595980976467679860652245715502762852463308414340601607220568546328336087200133752053439460855586825870239759468028109734839629445901811026832276876367040471171352149713529627692484290756078826576314541610693913843137827963398361678100294975347458605430885739258218855272722778964424619470870688727129826342879951381370727057576470227829959362684392845771816660136239255157267437086852891876941819853994822445324436047703257773950435508135630200379047634243348123471077644615451185376847813058519880441212284748845993628557667582511157329466707342918820037346721196112563781624722933217484958964360484042188443725772264702226092165523148112886656295653814930974249847136071385355305564604375577297000708016234882869479855533338072674878120076065009482025893118006546725567889142510155358562662902283242718310301348971094456642600487608372192206126365355014000647991236340531682901177293559970493219191054070672461199664107553576914641678109536455196593868634574079416611409632482296830656539565959103795843754562367174044758012152309592801799020183167344642026916020745009701946574861450656238420908185331924622293864527567507472650863918120351157483957609064326602851208755539469693430815551675419408493163864320574289094221037861501486221742243493351809191772827038164361444996367155531530140388375099596029105718827106804186619765735964813460106691839222194219888219031672814721123422296634087013024093414074931340220071160491080010797557837247035223405320964938163560781993261753453089153228021974961475023014806278865017054884915291925195025576038632252195605547887196545856194739657007629059342975943648449178848479348777844190052865992306495622945220528729518984246737335257034632927693985158205623918307350681543018614572922601093900373066969857666986263556959864075004913781977166170273838490761613782422854760733536569596520700138355359621578623540534481134530499641768784995616640173082198213304578502641623301626460889823459249454993904764228664837689728790549603860691389023585005602019633332692521156404457841054781405356586097495117388523299809796636123018773128579395994704762431248262158254424464115328813953221290953393029818547849058089889258332440467254794685465756249431398949354917775265)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93912631796254584396184162082565853754214875149401,1267801728500692302524211705122,6302295194520723339032191521148296787118528520111155754342,3723877189608053106897246238055,51628402233513034173445328738746206423562597849118259160429930,6302295194520634054375651616826936735743857443820092175723,41966082511910653950055888738291237061743252450011954148014066679301682544,422939871096938775948864214709537123594400329044227923680821032308,6302322144611272554593222003033610913453317956646246692215,6302376022505184732808875531845877320538657507369748575616,422945295861559947663586596642134437125164808813263595533899838851,302259940063625287484388740,6302295194520634054375651616866560496377116458832393844101,232514095203758095546630140672077371034990772401847667820267406358855732835723,93911516584768092240682185261117963097419900401038,2228525421439308221874971653519,3763491271455481086051918689681,6302295194520634054375651616866550823199203720968469919125,422939871096938775948864198372660197961456530319447423478081041814,51628402257461931467339054302181427544387817934636242661946775,11463808176851005783040845797665602949252265369,93911516584765433378854223827155927662618391524841,11463808176851330321408798407804094087599371756,28383378301560156711481183295448537530247939687359302291807003261153883647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 32228530885190546610705999381387253374644153275192408402910561196440560467749080841921717006410353725762926705992539325635772100976220413497788435324458920160352162960307012434785741033595967318095454707940055901953738783978138556143526609721939539837605713715252320364245612556604649303899048407784161048386437522410718447677035986646412980549336235639838208340385767597737358727868070791079690206605014978735579985639598027353200913947339869139818178245586229168657356275436474868496338793497310129465075145435624058999341890481563889117878917049139988882432907299578253639599678152738902561815818699060831557349681951597783921815751744113664939736165939011743238559336370665215754187547184006354860664471516799919050212628570035609757296103359707721354350319496592938815540329653692919973563895547776825954695108857280820638329053668621249145998795860231612542426109691222479480800889989759360479366455143100465028600846793020542649560435969965442884378331345048710437943628610658512736333256254518618100438500668982103391320865746375672483703846264784722020955108308417017849577682656716308912031575321619293610041719138733889533547786892586161761807196816115162990768684976828351612547618731122841320510034003022851815406773878529171615028940556313072511818953869024824742401541439631551918485689732338036689390858314500532872745829997498003404247083231563755575198561507652030690791850288997225926560124463418315038468806396398480319732951636226588128243840169982047993586389674622850337951198553995043392659830770380157639522656129407493242526304562937170063514205426623836998979557838759193349359603015741158080779047308014584485277365627774787161298300962650433817424262728144293820742403758771690546730261526487092623875277413264826537799512289805978609356270612883775390822554308067532924270548757892069650371424725354724947120801279015572105485352872930176092408096432719507592523192843005635645552481833229657676180786982928044936689920714361285997426709598176272307990810608066666284894590440168562288157607758625064310670740854639697770682269562952530662634388584566398593302063320326252520231290602043598709938927311429502395555074628888828788415978294411507516432361200722056367957744319036678874734759031160834827364345127089525107339150014808934854048575315255651162822617977017999275698235164301369974163953890244912476349624064708923798101760728591154350950081401120936035358497885199889500770866502093958279340425213026517321075338055068062774053750541311127914339155714301714366348188422033671027391548930763859825576978874073074384314565695457128628602001861086919890807482475472487535257779711371139375652487565902571918926343103325231071145577824725305539160571535360343097432163872516464330310388320223240729999747482816053281566707173638097283247094441741119712344915439837253929338580025146918016043388)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1399390646588257526156262893959050221762225,51628917280737255113435020443141465071795510435948702167611062,6302295194520634054375651616866560496377404660621243627198,6302295194520857165292090202759241628195130950071874893573,1399390646588257526156262695666526198871894,1248239693823373150030957903191163807132045653197109088,93911516584763438319797075992791529905486428026736,232515972532704065986559832779714195618664193873977399747273482776191268435826,769331548924098887262408498946041721104761181034166170,769323143862382086715777646564380284295725176821954478,6302322146074201581180942633882200768010650810988310706100,6302364048786218084453650422969764057504550108423414265855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 586672005216024464754877140107589677152958916797627643311750478304076962217129395749385992681801635572638836284636311664023543294088025415913139628416479182801679996802591328910189148211667389318290651973129169773860383144882225552272613750043627897904564083259809226569903523552824389594587979958044568196665480601402590813324594972493609061825921433530316733795496459873395650114625651358399218726018940087890592902826412816562266484320451872898369422688802901651532630094803001648457511421175068644561400985573467969506033538705245783696963294251214798746773883638315382065854440314590267885593848653246507570321006661869680927216806676712843643227797557940755812977287630999747792912772617231887716335465898844609843773554792693081674861117204753593471496897346713364083059379631719995844164943228435776475871451294632650500930948976023968034771843990208944493387603692642319378698588752725505707187580752781154429841875518397958746933504998149528153410226125871924761599337709920019144818142342268391678001515680004384499436930654528353357857952751455328698325754208691628791213251009296791333682095612372311164886727571498156923671286618392779871390204094941346612437449730430439429217170280299818946024336384996241915653744144142856038183933918583836788978195278818161672711048216452905945828436393056391229447087305126599429070771346105868574539470435844235611426231080471369846836082615071626693385121139288929273190271367504453564149746913677443988484477737464907776976155122240274959599525802537241036400602965687281142876906674278359546348796430271618850520121235289718080811474305887687191973555876762449542009823946457609671140567112211388192771462454852941829800182433741234255292328040094008017859370009853556370074838625949088702682927608201335981555792161890034815343504871701908926779559493031464635237060090758443284384391321979199311476021255042934321940178016621085814845495941775559404144376221260063203151281860373707684509155310366290447407403764229664589291522073740669901718795020717588253899446684812284268238628912516275296389322774008396990399626143831981118832003580030059644848921019752606189696960334696882092312481771544797171509099664175009981853047791854361390649444670113202972977402016478965582795671565943818126174663151474575552408817515554223740806278016984627453927401766826870232730604365411430426655514477222787511299820507703404997672365076074076207086696802203000028343693385167592593934232274658529937266479929023402973298767339932699245168890947686210525440415314044114268980087433762996266093589775018674262569771035821630067134385052288593580505910800729984534684218970733987146358318446131851264488085408940608007157179540025364581624839624458444004584587749520532928259485676876949774362631182237387776807164693201912)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20852545597974323126021961802987892]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 373 s20 14336 (Replay.Compact.unpack 373 14336 6655014246004618179693758712220488803300332736260142759159684918331047089551185605996406736965602521690308632908585531498808318816778264209729149771163830225957188747111853593261115909443903478002008969047775147913535968276647988003179930488235531372735280853426763171578355242515520638530061814567507028051188216343343716042642472340538053117031240354086773571880231351263620838222608851554649968662639790833471635006512512457020063202527403647599579162255301384282294834444742941375020310562356466712375598109865383366537918983421453248082956761936149291443160952104620955147896911687138010766855209984051876916180583230975168785055580751127449995455118233533454348093404295327875985804539000709746281899334179837960434961426364086129062570389028497510674654215597482137993053085358821007794843786792233514087570489069833741332457047027843499871481242234939033438495911809474973840627829011608259193896183175719359314771252613935742538600681889067486591158748237644268313142229701274454806246258728327612929079665202773400905635941952266422895714113301878806521776236670600919264830472034214030473903491476479414156521534633392576455951724681658406290752548718489382366916493976315768568224005590357246871101881717626555988709205407020042827121277912038151818400962003077291885099642455538179939772107142059372434153848413007261056144806356882772032731916253413259717010497435572021049363614332001598631951758882174930024557846433636885236326727572823659505511652378387703510666352896733024791910793946704829898156965072547451372452069198573900297717123927340865169480101408267752301440960543849619968699706452643842151314779023313429865927823918822867963706754358328692197389405551815302493067946393306338568781372417714208848629070740693329209756376917450585100004759717123347475154299278204986493881671985841934126036524303350717181547685318212135267806091468933670555876471510655165961006099997090606146908647483962899657824479527344627030787577637299583396900503269441919430354117719852720136157715801)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194009713416045897528162015178312716776738451579171088891904 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14708
  rw [show get s21 14708 = 231584178528552284194009713416045897528162015178312716776738451579171088891904 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284194009713416045897528162015178312716776738451579171088891904 : Nat).testBit i → i=44 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194009713416045897528162015178312716776738451579171088891904 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194009713416045897528162015178312716776738451579171088891904 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194009713416045897528162015178312716776738451579171088891904 : Nat).testBit i.val → i.val=44 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
