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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072136)) (.fork (leaf 88520417992845) (leaf 114908697059465))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 46731190542357)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))))) (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)) (.fork (leaf 100615582834835) (.fork (leaf 118207768879251) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 31337759301641) (leaf 48932092846103)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 84122774184073) (leaf 88520954929289)))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 32437673631771)))))) (.fork (.fork (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))) (.fork (.fork (leaf 8043618172539877081226) (leaf 51129505521685)) (.fork (leaf 51129237020685) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52229017165847) (leaf 52231030448159)) (.fork (leaf 52231030431771) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 88521357615255) (leaf 88521357582479))) (.fork (.fork (leaf 122606218076311) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (.fork (leaf 18143888220177) (leaf 53328528777241))))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 23641983311875)) (.fork (leaf 54428308889603) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)))))) (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 8412526040113556504708) (leaf 1368103)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931)))) (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 1384489) (leaf 97318121824421))) (.fork (.fork (leaf 92919941079177) (leaf 97318121824393)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 103915460059301) (leaf 130304812884139)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 130304812884133)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))) (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 62125695688721) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132503030849681)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 1466419) (leaf 63225610018867)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 31339638579221) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855638)) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 7010591510958326464662)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339772813337) (leaf 66524279119913)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481776779288))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 105015911211163)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (.fork (leaf 68723570860061) (leaf 68723570810909)) (.fork (leaf 106115557187765) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 1564735)) (.fork (leaf 34638576148511) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 105015911309487) (leaf 105015911309471)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015642808479)) (.fork (leaf 140200551833759) (leaf 1581121))) (.fork (.fork (leaf 106115691421857) (leaf 141300197744829)) (.fork (leaf 141300197744817) (leaf 141300197728441)))) (.fork (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 7121298999747529801888) (leaf 1613893))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 46734412128261)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125908377215173))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107668906183)))))) (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 42336231399437) (leaf 59929625469003)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (.fork (leaf 62127843385361) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 8855378520966094717072)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 1744981) (leaf 102762089264516544363790356)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 119311307530437) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 48934106587207) (.fork (leaf 119311441649815) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 120410684874907)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 123709890978005) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 1843297)))) (.fork (.fork (.fork (leaf 70925010329693) (leaf 70925010313305)) (.fork (leaf 141302345490593) (leaf 141302345474265))) (.fork (.fork (leaf 141302345474257) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 8302034753247350751392) (leaf 63228831637603)))))) (.fork (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 130307497681093) (.fork (leaf 130307766132933) (leaf 9003074085041039229124)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 61029808365639)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 136904835670185)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 138004616011979) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 68726792478821)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 130307900350637))) (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324327) (.fork (leaf 69826438324271) (leaf 69826438291503)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 111225898279995991999184976)))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880)) (.fork (leaf 141303419347177) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679251)))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))))) (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9187586568371679461560)))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 139105067229371) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023808625) (leaf 70927023808609)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 141304358969537))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3227913) (leaf 3326221)))) (.fork (.fork (.fork (leaf 3457297) (leaf 3490067)) (.fork (leaf 3178773) (leaf 3211543))) (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841)))))) (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3178789) (leaf 3326245))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3408175)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3178809)) (.fork (leaf 3227961) (leaf 3326265))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3227987)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3211609) (leaf 3227993)) (.fork (leaf 3359067) (leaf 3277149)))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3514795)) (.fork (leaf 3309923) (.fork (leaf 3424613) (leaf 3457381)))))) (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539315) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695)))))) (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (.fork (leaf 10603446279) (leaf 10604306462))))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 1105999)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10469212171) (.fork (leaf 10470121500) (leaf 10603446283)))))) (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12482723851)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 98965710602256) (leaf 102264245534736)))) (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 125353990062096) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 85772107743256) (.fork (leaf 86871619387416) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 94568469331996) (leaf 95667980976156))) (.fork (.fork (leaf 98966515908636) (leaf 102265050841116)) (.fork (leaf 10469629980) (.fork (leaf 13892812828) (leaf 116558702215196)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354795368476) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 125355869110316) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 125356003328046)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 125356808634426))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (.fork (leaf 14227767375) (leaf 14228774996)))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 3, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 15, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)),(m.upC 47 0 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 47, 31] (by decide)),⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 17 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 27 2 (by decide)),(m.bitC 27 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 40 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 4 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,9395867652,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,81367350284304,151736094461969,81369497767954,151742536912915,327691245096980,362875617185813,433244361363478,327692318838807,433245435105304,362878838411289,433247582588954,433251877556251,59379265671198,332092513292319,340888606314528,464033908625441,340889143185442,393666775060515,464035519238180,94567933251621,217713235562534,94568470122535,367281180872744,376077273894953,376077810765866,499224186818603,27651248172,19596021805,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,57720410165,62015377462,62015639607,57718050872,62013018169,195732667797563,230917039886396,230921334984765,230917037920318,512426380529727,442056560644160,512428528144449,512430675628098,512426378563651,398961164933269543421546565,55572860998,58794086471,63089053768,55033827401,58794152010,63089119307,63089512524,63086891085,34536232497912903700559,169343313154128,239718501879889,204529832726610,459650896138323,521224621297748,486039175204949,521223547293782,450852653797463,521227842523224,486039173369945,521223545458778,21745864796,25503961182,29798928480,21206896738,56109797476,59867893862,64162861160,55570829418,408630210234900743977504875,195736426352748,477245765029997,490439906529390,472846644777071,543218612277360,543216462696561,204533591281778,486042931925107,490440978436212,481642737930357,552013629591670,427975384820241810414702711,34536448719079703908472,244119770468473,244119233466490,512434434576507,525629111111804,543221297156221,512434432610430,525628574109823,508035312357504,543222907768961,525628572143746,239722258862211,244120305373316,525630184984709,521231601340550,552018464051335,521231599505544,552019000922249,525629646016650,516831405510795,552017925083276,31947657357,33021399182,31409672335,31408623760,33021464721,31946543251,31945494676,33020809365,33020285078,33019236503,26577834136,26576785561,22281818266,3664450022650534889795930886299,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,66309427364,67384742053,67384217766,67383169191,60941766824,60940718249,56645750954,302267762492004626020765867,274910391472300,266113224183981,266113223659694,266113222611119,274909317206192,274909316681905,274909315633330,257312835670195,257312834621620,257308539654325,547622564827318,547622564303031,547622563254456,556418656276665,538822176313530,538822175264955,538817880297660,279308438048957,266113761120446,266113760596159,279307900653760,279307900129473,279307899080898,547623100190917,560817241297094,560817239724231,543220758712520,543216463745225,279309511921866,274910928015563,274910927491276,274910926442701,279308974526670,279308974002383,279308972953808,270508584964305,270504289997010,556420267086035,560818313597140,552017925607637,552013630640342,379611858025047785011482840,33946116849130403926235,2416744296976998188237481873629,295012731564574974149791967,27451673835331179581666,295005647204103767823323365,311907879299243541086212327,23909610725211147210984,2416152810,4026765548,6174249197,10469216494,36780085488,38390698226,40538181876,44833149174,3490025720,4026896634,7248122108,11543089406,37853958400,38390829314,41612054788,45907022086,120960507810055,129756600832264,116561923903753,116561923379466,129757137703179,129756063437068,129756062912781,402469848453390,411265941475599,398071264547088,398071264022801,411266478346514,402469311058195,402469310533908,411265403556117,391706724319651455163306262,31289353326164871090455,394124871286943072905269528,33945864629959086248217,191337842970906,200133935993115,186939257491740,472847183614237,481643276636446,468448598135071,226526510551328,235322603573537,222127925072162,508035851194659,516831944216868,503637265715493,516831405248806,101210296616,110874169641,257527913381994995692802347,111947714860,110337102125,111947911470,110876397871,20203726429766389912307142815322421,295012141304800008190693686,25475964284228668315065503156441401,473913975381508598435877178,494455678061052546466844988,2297839181240535331792960917821,2367220645020199975997378335038,295012731600610359648588096,2060145022143449308805405741377,2139382855178826834701491671362,113021456707,116241895748,1911609144309427916660282003782,1911609144309409902263651832137,1911606725867474862646328332620,24989077512599129068293972283920717,2416744296976998214624686018895,85080409585215455019622469322819801430,295010370147117758516138328,85080409585223917500413821525277938009,278084965896596592349352283,31288614639056880046429,102823137631,3793203040733890052314861670752,102286266722,113023684963,102284235108,2436495720376259463441191375206,297423793991242605182685543,259947093583189102646235497,28042366043830084112747,229723062631056051436032364,301057360662582140735721840,233350577779496884898763124,478750269027835068952154485,3819501137640591735,3773396000105323967912179667320,295004909280271238586569083,301050571450086497807700348,308304126367774272855937405,275662095950259974447763838,113022505343,102285087104,27747218134252147839362,470287788290532664729211271,105505984904,470277161668759962972721545,67797605706495997883648211980384342413,28485214002356463538575,1881890119114936044387171766672,233350725533615477018628498,27009186215327559356819,105505788308,461828407236833154376339863,3763492480381354750471275680154,10304702164991478401066422056653211,111948763548,301056475002715806500065695,10304702166201142054406405964435875,3050424501049752422387882791332,111950074277,4129922732009881355041239863718,3793203041324257920268678074791,102284038568,3525797111177821447951515521449,1911609144309572040648746340778,83493556651,114095002028,284125610047548079492993454,295012731672674566863458735,3723878399419406515654096589232,2357267556681259363553881133489,1881880445346907620353327534514,101211345331,308304126367774272855413172,302259054529800367040696757,297430878405763610013012406,2357267557714277038278685790649,2436495720376259463441191571898,1822452069906183584195434549691,2495908377567178661045159596477,3763492480381408740881655828926,23204007592449161808782309384982976,25151356598886822673028004585443777,3793203039553154298817187156418,251485055297462513474933189,30551285336651353067975,3109780340941191454815375233480,2357267558304590876233798455753,301058836456188620449812940,70456386216624323759461067773664432599,250276129730064859008012761,3729382946277003741,2050262054748691116086126285279,16795746760967597517120804152611303,111946928616,372358007887384040822149610,1709716201924574594801124137831856660713967,14005995121513817352933712026755225907368989173,2436495720376259463445487063542,297423351269384840449135096,461828554846790351815905786,106577367547,2416744297419720059198232465916,30992789678531565930422283925426685,23041411585044945912668983036088830,30992789678531565876414272769593855]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 252347767783397660107403593277891460327640862119944333765093427348792635011137757335226118069637699684321274815917976685442542018256081363514773965256932756910883165289074279737624584727671038177951318291195313541560878080891333067394497145263524990584510154681832843277511872235255086426151462497460265995216578905889765945940319509042028994945478725265228379575374164308994574896406383275592391815224637250042975462667383051995697774794897063885307864428710431149031894103766262708478147247774783692669589839569874376627390988387056894092549110780659978144414591959094646949689973140285461316677257454456867580629155503806596645615852702702304161072318009555367672195312357341649343092781685678208564868485003096612336881980939193194765443188974430856765438823052973558873126849131908753578128954448196729250844153031581962471045002887697240729667664635002016466075922022190854149799778438561392331430929847325575533657856733483690354927491276823463453433746451789972200441440129607942425467348008470915367036564957616340063289821639760428142138863907628497302320297064075327212141227457153822629833393967890990450707784618469439957765323861080084829157396275074478885538126266857089487545709136656724636584494548323248904128203496632177022731420210038211969486166615491924180250951467049988143604428156103565761527554832219592744473365497529101217513932367829109998015924022656758703467717339147509708673796215199013473813476150393613918914112219708945608977229232257041971699040138380416122517898464689534070229680743154733293260999755328506357679583387980261578308811039311323159692777395570763736347210160750803607608275257047447828833167619446671933384419579405679476072732095345129540917408101731474509649036329803958405144483801696301762394484885103701739306606938162280388572438818487629698344059308324833538681157593514863608418162637014399289635909865927059673603913681279573425541270062818870705179190245941290346256667087777592024610918710463972518861085793210057252345487812310505957472843931468797279865376280406874843433538289416182038685031918867758632190810219483489010461701982022403951542395777631249892817062040705358632422613753047403293560521062804813279432621615425157626220964902289807230088315875204623363728627005094804610383512184895157009972680805187960404290472732202472802326015876857334221676975688950591244478590044534372196079849627198103909969020019157738660876975035731107527981505095853412491020841216968181176773082218003783309920932110254797906987421541781544556925932664984009436371219076832199299088922011051365734369176790868658238531220100145190756387852709860609644789543541517139760024478602627167600293344226165317128532599022649662673030966695908888120231738299379657254526676927870224387505306772040754729239419661772173391542622818079664683360249742526333188010058633988126538852446525199099791673220410635726236255400478919559397264943403781586988860668269660998053130979083297867197989506251298679527337875183692980504858006049712205801101862484598245483757150418566485677845131181862614373416509629611679399957730356799432987035378980569591128082750554612201733798090291055347469101700525674805012859182010748041202879636667343141807666812103698713107747229804443546416726345840263742719058807596710686545135376085142271365586925005489606512090850551470271185430781808662977320956424546648662117368828392635015648758439119533074220858518062859439998457157613746055012919865407949912460787445360303745749301383937063126998896599788797556690265636841437951006103952321421825666758158917488838793533842880776766848123831015076757157121658956081214326797855314204159580600381827352466623212709918405544579966857848176057186168095137515678526867229084888643742484633181136603598958624201690642743322290599022925594318090641055541310754389358951535344897867982111711385457437486632369034491532992889232899829395557889411423862711545084130710110208256915370891389062601176945537824375349198832925331183622147563348533602665810391690598648407325001918627526921438633081128148015366197326256425627491807058054874704169082695858479395784363109183383763806796453459761498585420365597131233840348178886639305291896457627757558890556489346396256383420831747957065092845898270442747332279357204917075641680848328572679359319346691164469119521395043178913144994202220086780955888435885855911968770)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30992789678531565930457468298039808,1938453072505124126963317885601132298506765,30506011840789780536677421177147922,479948568225676996370371121,301058541254246842370396724,70452816175774495827795735522111001145,297423793991242607867564603,479958604479581744309408317,70457359891139638563532955323616924224,115168023105,33207868737623362900546,116242682435,3080135061992547499192057729604,3773381483992360453135567295045,696982703574227489305465605738508566008390,461828407164757958756635214,302259497341767518455140943,24502240263406274219370601326875223,3783299521304960605267365433995,2416735828444972180940004954764,19797899912666431536179420566295181,295005647204108173386584718,114097164943,115168154256,3119720129029576518541408604818,253228318989209752806616308309103350426,30551285319059163255451,2416716485631858346873209000604,233350430241601706659713693,195868859424670205243167393,227305210955793596409877165,27585315141253940271372237661835977,276871759909884336914338508,110351848925352269406626803885143671411050260403097,93911516660993336191796809028126406376943905018836,30551285367443585012693,5076202977202240112194015362893134556616840662593640731611,5076202977202463261207453479079428185552537342464156931046,422939871440247714137834647430496858651790310640122072421397861375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 189442834747161031435555021859550647800621066366620096269638668599151842569927040475089468356607360244172324220602075011486008017292633450559691362198974396795718213414659649006383099513936383653150860801273525062462818421182495860731959676542083252886624237382224269612514725110590905419164914472690820563878470168575789811497502214360948159375327580183348381566765493583470001605152449951567842679014040622807386369474965703908057723406951678894930082181380750505745682554561298842232941435884138818591086972381761665572961423164985724919495404158911056319675730919009888589638850204500624605996675467322995453561476527597290445325069764264482853175346348407132534311460502463390202781413742468123973926970305071903236810826697521139174807514056014955513022977133268599291306585844715600528378307036026146166868979334392233301548534802123469646460062857086718168445675500696584250627042535486794291755101239870765982104050991107959118592636744183821780540995329573140839974409683046132079358722332637809396657013438641404129874121868231335252490097055537810469832144472111585443720442332444067636460809927139448335513890899490656403600868175361381454913264361503851694080387341345056177208085475614556827492385078079071557805787475187146014798647576830158655776137202573640786686298036418902958228702529086804286378035196567558169932713673080344574200866463746141616884205799656394453396574369596690804636355466591601665113950133565600299310252253370911048360405479739075509363066664233205223735835436744099542713983201690508742450928217827687603164904818865103666975433826550187676107193743989488511556449074904336753295798413650867211048942945796518035400668118730338406979221281137682351696646584681706659895570781342723531179692315298218455944652091085454056871599235732802527386545892556345565376131448473130407540198417639226464636413947419355506261759043913318511799029329170635694812487843079741704687450200025947168861176069477382463413294983157698715936071634077172105952678322071351114453234065808085668360747039557845158085469843072786265745884766775076020872004592971571752372327995357870710500400076738696630627429558355474910558845701501641945790198371619010457256950825598263664494881616171289957719921374003604133567787657113638331348762543539673094515699865014550484797769529964546614085025722577653211041276268479840724212290571783919915716634085969806568771091949591611173379678100480208423016345183082059593284674845331248642161462262766084590592316016418381789072924972715169708964458085222015494807124471447139070617567373281324463554276293771875122927343429060485956944445876128223897564719252615982730029241338446858942694605904019974797683168619104961750208071630448263348569595573545917222061209540325949446732553578493468286724389751743295057436357986730943873285942433543969797233552008592676168598811486429261825413026488743158483178058603305102635710810734207619006576887756803944490211834315431958748266978445247220)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3723878398533908688737902826521,116242879523,295006385145928715806053519,1911609144309554043844301952144,233350430349688099058619537,2297893584083135731408305329298,29856974740725743914825768682165397,296214868243694372581610647,2416692306967892101700038825115,3763492480676610742045980365980,22068380834827200363113491885986975,102283252896,3773352469772257303686535320737,3773352469772257303688145933474,2436495720376259463445486867621,115169989798,84567299240,3119749143249625618192473396393,379621450313938518376617130,696981374102783336583550534367036677166251,85080734083956028483959120700346537135,3367345621852282965716307154096,3109858921414632362678894793907,301050571432061101766022324,3763492480381408725488492254391,3763492480381300654490599134393,162184964378319173067663356096038966458,3763492480381408776077034001595,2476177510334501825987165656253,305885979580639835958940862,114094019775,113020540096,110873253057,295005647186089369313842370,302259497341767517918794947,2476107384224474260752938898628,241814238730091270764696773,1822468994867658184605565195462,3723878398533908730519345534158,305885979562621037255627985,116241765588,67797605706496000835523644320311874776,34831632655246777521371,3050424501049698372594478257373,2416744296976998197031158060254,301057360662648111433389282,489630011036498777707058405,3723878399124258614864468776168,9317956058027188911068416241286539404453251273538647954672,32470161148251430589682,454574999821002989960434933,379620269776376397172643062,304682956502802060767794424,2228553227175809090343743526137,116241962234,114096772347,2436495720376259463439580763388,19959772940113096557003625862894846,23909826915584906827008,302267467254038449236808962,295011108088938300936131843,33649779844097590301957,36601258895891119215879,23909718829193849738505,166172485690399667443894345174160053517,2297839182273679124903812666638,34684040540910610683152,51629113452142761114208077269928143569004403034396523188589843,20122527447360128641001240997893399,2476113429001218344082526770461,23041728536384761322409794609124638,4540129834176255264,23909772878986988360993,32321614270791040505123,3783299521305050712447506158884,696981373615698460698393135481845781009702,15416493386690639906371913330038059,37191554706249824998701,34240472037204135482671,32026394321216353146161,37486702611429177890099,470287197922664710911759669,459410703171527897864082743,3723878398533872701722326570296,4129922732009881286858633024826,10304702164986902995967419068749116,30506011840789780536690616122512701,304684728561435151883965758,15659872394787220599591808007345474,769331914522689919144212238494232983291648913228305731,769333741845827721295102922916800811259081777141388613,769328625920911351701994322460434660746468822802109766,769333741845827721294696957799987134431532859105088839,769328626545468347489612331973092375119458678311621960,93911739766460601119998594999336660676908466705737,769324972166861586568622667882765340463456545597166922,93912230426418423649379586950245123372005543253325,769331914522689919145834930314655139746018355028825423,32174472690159777060176,32174472690159508329809,30108185147923100734802,32173968282603196323155,32174472685761461818708,34535655966782998517077,34535439789602838222166,34535655962384952005975,31583672463447323907416,29517529023204852634969,30107896891158669956442,36750039967126250624347,31436639013189729228124,360275537912893099765470557,340930363831959589640279390,336094070185619924984599903,319167042423459685991585120,355439244482743809678218593,423142632912737698656752994,423138205676134613663028579,6302367049981436225816748362368571054082704119774817162597,285340291935918021595534694,233350725623694065024931175,324003336069786156507731304,295005647186089374683272553,297422908529495076428682602,374785746963422407639733611,279289906697023172663088492,1257898213499540007081870234989,3723878398533908715125376587118,30911660032861337989466484223645039,35049271596843900279592537636476272,493256788495342665231177073,493257378863210619048629618,488421675800973269150012787,4278468282136083506145896502644,4090272371908672979719595070838,4090301392622498481251604567416,4209126711137056274081923863930,4209143638755366494641562391932,115168220541,4248709354123799555275068380543,113023030656,475112864947218479671547266,475123491568991181428036996,106577565061,106579137926,106580186503,479956833592163865285170569,484794898125908214825686411,489630601404366731524511117,109799380366,109798921615,109799708048,109800363409,93911918172424848145493850775255376307256584181138,93911918172424848145493850775255376289664398136723,93911918172424848145493850775255376258878072558996,93911918172424848145493850775255502410245173810581,93911918172424848145493850775255376214879084320150,93911918172424848145493850775255376276470258603415,93911918172424848145493850775255376280868305114520,93911918172424848145493850775550758401815583528345,93911918172424848145493850775255376214879084189082,769326433668504356007885655278379865512175411653907869,769326433668504356007885625564192145204204924940195230,769331549325686548672234195672459183173060975861831071,769333010827323879575152399357291899456089427887396256,93911918172424848145493850775698332354405259941281,769326433668504356007885625550892042655002742038992290,93911918172424848145493850775255376214879084877219,30255578934535570724260,34682797512225863112101,11463808176851005713708948566955007701748684200,11463808176851005664178048516159957823395337643,11463808176851005713708948271590929740282074542,19797969280834683930489893802907057,19797969280834683930549271726265779,769324972166769016471728779726024848520440734320825780,769323143862382090704516804576860206172056520540689848,93911739766460601119998594999336858883670582629818,285340734711818994744169915,308303093296032159240263103,2060145022143449308805405611456,2416735833167861145145346495937,3464764571885585253701923955419500620014509978504413748767357828208069,4576066273292424647,3733781919733761615448401384904,1312287004127529658985087727291440072627658,34240472021809630516684,20447046011897116604632826269275598,30831778316589461103425851427263953,422941679686939149634267319180419801364889545989779975784341444050,256319725251937743998358996,37192960029468036306390,167502525477800362327216208234809529817,51628623008666142036858872178847444733512427241156003419788763,460619628919076135833966046,32174472685761461917156,664272391165903886098524722651838063973862,3397354831386724056369099489302209548615416746692806632192673288099310,3723878398533872701730917553647,253228318989209752216104296588765697523,85080896313483610685307660605618066933,2416739461273719753907621893624,89161681022840688581278618384733022614785442125308,27156778182317086840318,2416730996726712923677849687551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1247658903261703462082769926343880163105228773476976061783804247903946769116190745248648494140706952070932951061932799784445347098959600837447371001195580130233208737632465330482406841037723430144292363532016911016088725633954214753327878192346126560645412024982773430969059403484953481122890659086606670899887719492587426657428310526313101814871428630778502863787465660098435997130456258554314090006219691102839977515976291871020903350550639403265829283481394211380136285135352612534940107476745555262790801323794692037120526567527415034402383856146585565075290400580847754959297828191293790178939166245457574028539951312746895532149353583073554938254245582991542400236114042745237331060978942768048008572499526653845401662567510156670360165805984593495528622602092469323849204867174210237292783760447258616624583326488610835511862347851989753908744410036850370503697468233270010774557876331620064734787783535928746391038216955161000472602142562788871568735954561043654856837181205619865540650397184465199412673981702610562342605779018904466350052049278726025801692128166938275070964387005397069986298194008608893730691623400846162222023564465061680417657146246460686383653223135247376208821303304916069331747104979073776152416833232652361534651513447330482547324230604814593044833318245586427614873144911859177352243740233938437345438221267077363946767736728588596718854025370180560768548609936385908862876576155822916083487200957497607224144186143860092465128142040143798771491729957473750938638529071236360498540458634635976063452174546028449023564505333773231657638517014959062091790107134322216650181781031857814466423206781116758396790851820126753227629826430404920317287949268526660058921598479190284665609536112947910463284335344652359246501751321038562014209174449363473123541771946381698674646189983093286513397043540134914182724275191306526876229000581899153106654135020146321596127077092222881615409993190787849173999273055158696554968481459476591260832072985109842109535965769680552131749066540645501868008043679465301245379056080365542115001300357259358627721849297704626562892297133147699590353308200347561450502337816242563981920462477716906382836445938080366224599200860947303169537960212337523401522594844061013761150361832659327440413019500743030686774792591347784882491660901274546244746682386175045398999743112031980200483150581489351433446996049436579167923357299606476878178352656627621961166949246454772557617554428670755902743582982661332765351762949231555762569810762182715463044032278889672823340427892282475117170289313394511511182708827101725454477725443863386880735992992069900569700704677169167437854647979645948138284268241724549137210402092450742297677234982752252444025928704603479794147326406338021021557809150266010012472044694900232985797807976540225399429918900816964235123955630587912702132482234965739278728555205772456176297271476724043160197897997405206455957736190785981827548107193956129511642401729626291777872212871403050352266115195458704426090342260017227827869529106811371737622567629606537523258546327947626379729415567092731601790134130181291931109851154590655840104374956264417997048244228764240921054865176520732468581795868303455437238240026441562602460712069406362128206910277276609791464022488340884242369699905465345300624147763561780523241500078102795265832959584657940002101547196119502864273562032380523031544996049292052526751718373382618673253698436201011078914434015608040358851937077863614582420367218588095183997328162463225790106931055078342874211774422739078368077045929232797544706687385717083397148238670076014213124291217887167845784550752136734908819941961525022268269811499013381800957632480531748452315661452839694058109767754075246055321)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416735833905766943472515978755,162184639830051325739460439622682809863,93911516584763438644444434666985392244659357881868,93911516584763439374710227692765195602694969366030,2436525944407211570107343935129,162184964348604980624268238839980660379,264782796933714012697237149,34978161647371867461278,2416739461273719729718365951647,2238410805652363463629657446048,2436488466673677744489534297763,411048357058066173695497907,769327895348585752812578666467695587439076611580106448,297428516934256593191147218,3060342538067312729345789695704,3060335275214119078536250463961,84415389364680805606876328701983332059,90621710642187161157868847214736169485022616229599,279811905220486822755186768686405523169,3763492480676610673863373526754,27451565702741575243492,84416120135610193865603353880189966053,10304702164988673919436088834692839,83764784488043968416589407751171122871818587951989646331877108,307092543226093552830650103,279289906678997778231400185,93911516584763439293580585649462161291990602749695,37191933081186291554049,32173968282603196487427,3060299007143878265346250643205,82955769606,93912052025901353843036938982159707820724311168776,95841589001,3723985993964926174641591162634,3109858921414632362678089488140,3050424501049698372588841572111,22717170333585195676965467746670352,22392978635996709780170508754622226,4040787420632753455921579235092,287759176754980183470413591,2069121502376488532258625379062502541661979,93911873592717175676469260717096786122588282033949,2436553755900015493231129433886,1822468997229237788991648175904,769324972166861586569190674403797610055780730330814241,295011108088942715088803620,2297837972314715717163786213157,85080896432399607344587011642351163175,45677323562231731524274072920384882694458347558696,2228535091960079097015898347307,6302334117232685585683481458645651965709546662659307738926,422942081519592795126145646456476582193499042182831156119601551156,295012731672674566862411573,2436538037945628872629344212790,2337507670653596706381431478072,696981374102783328122250460749541778822976,422943688482156980212513756692232073243635071432052734368769513283,51628672060497167061477746199337346357826749009386525049624394,85080409585200949090504828480282990419,276876482852898336196400980,6302361059651600215765119283711612051850407065532486784854,51628402308349592003567844523551153638337546463171362000607065,6302295194520812542013650744723632487029236347291062114140,27452052210267646138206,256315593253331624262571872,11463927977513189208643602511032430350076090210,34831632655242214119268,2436495720228595419067758450534,769324972166845239721919069938211062762315385339778921,297428959638095568348845930,2357267556533577324573147830123,34978918342278345529198,696981374102832883207163850541287111137143,3109856503562993133419739551608,10225193418219527299371861103900852836386578946086748231564,28042438110221288937358,3549179592655148944,6302331125540261369471061268697987053309140482019846133650,168822178809387606603971444087015479188,696981373615926269470915442552304879703960,422942081593167550153388596337671598814690644563108553188548417433,210376412107980105617119131,696981374102783355926363648201103472465820,85080734113695610434880810926968805278,85080734133492979066594167933251491748,6302331127367316860224519174437613638506701026990130337701,51628524928940929216536263869942815464713200827431562761344937,259947093583189105867265963,2436561009897618968197820127149,276876482852898333780481966,2832589366833873467463518590895,1034583358044311649148153289762184828098487,461828554846816746537981881,30992789678531565876414268742539194,123626479682905264308842688850356737980,3050424501049752422387882268605,696981373615817302942164531988236096935871,31288488311733822855105,2228552018249989541686609057731,380830377250577804051322821,51628573968805910209994585974684378651145447841283130229397448,2287990063768852693607158781898,34481304692310739782954165007095756,229723062631075845329590222,301050571432054504695732175,769323143862382094692200791931607824883477702992336848,84415389364675969903850071763343513554,3892234614885201898028365322196,4143813095423580117,4050661917871631396599383660503,3050424501049698372587767830488,769323143862382087380878848212455362358837783244445657,3423140386208716763,37193104124854432077790,32617194547928806299615,3763488853161210035830299432929,10323273131373531958878941419881065943535282471914682128360,93911739766462594393985751340876424063314153576425,1911609144161998110052523808758,17525824341162468728607610947966969,261155133526676654541412347,222466703393909317098969085,769331914656494390335395977343447292927539082264188926,256318839880347985807316991]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 542912602220856171820581048053801079690176950275312491930141609465293071358786922428809977329939965338129506283229164940173638130207993829194441541781822194297617777202533375724152359490919699953948884587486165761469376076878818943346771948264023497258434717491309008973527975752015329560554652533978388011724925874352096446010598945897985788731880441497595979583719883427775927184436385864078563743164812618849876018974137600014197207488402898997276146940618184309574172465038974727795379626405738025254969125419567883749959620750804496087458805401898635742469132730859517408955371045654808135593246905647574303323525460589069908782221989433741159190905014151976643390912457277062659175172299995013999204380570152514919362858657387021682339304020130077818932006997322867939940943526976998170642429381399726893665014727935509725645936949818176905937330876123661275874971540331139515257795921992905704441737389944543734677915098187500293928924022245440057670781840648140285631729399414365711467222023414884608059033340098772014348771198838013853135807394515092372534447260420942394302832317504670080217956023100875562500658669699145278371969673538801532980539916371579671105911759961907678230604459263337134265829320289279664720244476231391882385175363871065305908624739778527835001292285253304125030709751204797377719362462715028343464038105014197142129817451160031140326555508516235950043476656724616062444837764327812377189032213199174270132925025144651384172722170782617175001558308730047186431275687977278912072637980721292039293358961866271095662818741537355300841946916364234040245407498863207438772815923991549854768574480994157084951776311581882925813085625973093455646032819774850845090072450107945777238984885064124785584197415182857157840099524469531757607642600413136739168006328121017017292768571879333164959781176457889638251448611564340656193036949511690614436412206270386157969439310701070119298092375400886432701247828275612998362955322118754088990496264504838440821855133473460989750356347553641485287974824754527869240931567869570416036076834277854561064354030714589048591697331495604397960146529576222050347276818933149589692563979732538061072841502275061782390108659371354064554420874488889982451408677160928468268034676439026895706073631202053184653593933109985736047276861876855872040107682051159620942819103594057540699142877731246479365452766006573427340671158300864457645752553677729492112652174144098287319134119411618816649221392945747067515925918636972453603351846974784627887252258060181795336756953385314990347131299390463126403357078662307173825924631017442665883371710195133006396692214150613813545964508141003920243612629163259947961901079347585044943776278598991908676362096911693033072161948492784416103502526017292010286764495529974028209402731789705288828908212853840807189491027400483097397036192183280446981077206560450750737521606951881323314885449824283494395683845449223828869786752143959318712414329535358789307704107999846844315692026948340352178990395715161841430793776694635747846447600259290359477382142119226695276309672140124242479779277887448946878768487616715714546532519170054970096673643578036144027850251191157935093250980160975059755113179191287727212282738610147197524335082546721894604262180263004091813766465800207822289390396895547735189258444124042749682612054434415210436293297816)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [31288920883831541241856,769333741845827721294696957799986396525741113704060931,23203690676168195185877944975693829,93912096600169159278879231746544781434957994530822,34241282748907394603017,30831778246471320627713809648097293,67798741600669224645452894423341996047,93912676397752292698224724896007122764465284978705,20284568800803837126079475362961428,224886768570367602833659933,295009779797257610433042463,3773352469772257303688146196513,28485195987994196285482,233349692299781163165390901,276872497851704879334332470,1257898203758920411675060115514,696981374102783336583550101968689448753211,769323143862382087380878848223337465658871118917146685,10304702164991035805212681543063620,93911516584763438400986187525934456404847081953349,44214974365898902536844484252674918008472383723591,2416735833167915194939288623176,44214974365894249751705042562472903095274088568907,51628990870460251152080115145676038197456406977416722891806797,3050387024349290319090063153231,3367345621852282959114673985616,10304612959555172107361790160672849,297423794045288006176938067,391706724553847431879596116,238184952586128548187150421,2228552017807249618943145875544,31288416254140858669145,93912587238341600139349851521737485745789638940763,302267762492004611255801949,35049241881443712377145271124760670,25533338594227804313696,2228552016921805903403476588642,34535601934582855080036,51628524928940929171858543576226751773400456816281181144619111,36158464879360094443625,296215310875440560202356844,295005647204103770776639597,295010370201167567222085742,30994037593426349195068616033835121,33797732162838648166523,3723878398533872664338930374781,34805427028982903952681496392341630,67797524626382444011397843746247809152,3367337155682124784364033808514,459410703171492704633395332,34978125583382422362246,51628868219926763805993177075436035345698728416239494219831432,478752777568851908727478413,307095643359964028716062863,281709381649664939238496401,307092100936607737649305746,1260165177169609706096111527340017896493736958324054167,2060175245436675758910058469534,2268149173217337386396398393503,2268149173217337386396398688416,243021246520722781740603556,1165253116251117068620707708585978672945338,4090301392622498481252409874624,2297839182273679124903813585095,2297850062753755709945628727496,10385831803404314033131170755811541,2297839181240535331791886784734,1911609144309572031850236909877,411053226980487224038824249,3723878398533818590357076351306,33797912333214169733452,30993245270689906310527308119415119,30994017771870788473401489227618640,251485055405562098671294802,2228525421439308221874971842933,6302376029813362012610706595070329426485522647579660523934,5575845161403293275908102450942037030537992623,769333741845827718636240966230154945902060969515162032,227305210955804590183979441,35273525725333334071730,3882326258719940343936451811764,19148456740462739556785849406527927,37192960029470452226489,3060255481682175350000681490874,307104349916928658944432572,3297028587833334205,11463808176851005763226549842789901967061031358,93911873598161693790593191376330824966246984194496,29518339688731844581825,275660471844029208750070210,35126834603619243170243,769323143862382087380878848212456395412576507962726852,276876482798848542256011717,769331184039501979463515537551571572657687210560461254,297430878387744801109088711,233350725605710460357810632,272040041290279719398939081,272040041236183747312163274,276872497851709278186281420,459410703171527889005484495,297424236767143568129858000,259946208121428378947197395,279289021235282238562310612,233347625940143951204358613,454574999820965605759785430,251485055405562098671163863,1881896165367509754192568359384,2456363213789078203247221774809,2337507670653596717376547756506,6302328132384908088559295190348797162820648039444158749147,4209143639198070324804252408284,3050430545678742395942117087709,1328590646215131496686773005202808065858014,3367348035571725408464978876895,769323144174646979297612818401688419002060022148897250,4129922732009214690340228733411,3783298311641415384663353432548,4090276000014495575089557379557,2268167311384726566704895465958,3723878398533908750318340184551,10304612958345950833597208045689320,19797969280835568923860868998011369,10304702164991035805239073043880426,10304702164991478743359784409111019,10385792185693475230774514389129708,20608176124192823071773857920719341,6302316158301502711180979733237839190813653300932242708974,10385831800987052239343518724266479,15091123008167146522075523541244400,10385792185695245956060604315507186,34156845569442210263649387090319859,20040932297552012376965537136318964,10385831803401509677656611004127733,83086648750910034172654521025814075894,85080734143368688774363780433075673591,85080734083947566003203784101304637944,85080734004719403193737504735049456121,85080734083962073113039159651401112058,1328590646215161207247715620122427906005499,149553809427913220158737310360890808828,1248192555934793988723529972610682611881254232887859709,1017711554404873293105251045721857102048736365873601022,162181069680248262222935516628845271551]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2378226379409023614599716757300970247561515450708003691280978042556233532134877557599549022555107985933885001820646879118187837000032520379872623609286141436393020350779171291630251099287458616797650239188172641346328947588540383970597734216496800036348860981963698788885723908525315931006300441899331850934966242585120440060880511792127434298471280229507428765508804715260271937273982255259805603423964544548291271621801802938083501372363933111247644035331805417209020892666257238546480933385827120335769053375459910161742055527538504789538079988213913169356717193674008970399021045504507490842302952911403166539200885802525221378899737739605490118758730437226669540382413709591608896730829293169604511752633394579058328229560313496317698180518201568175621014656257842743847499917138810781901225420564967499681858907518200827751855192854909361571543648793628107486819076674001093939189303031394637068927845195172436880920572497042646211540866389941643979407705726278730177608913214531006020583167800151293517585916072963604282102807919752907241802093110208433086481364119576450501581158791850478470642244063572627214674145313391517706436261137116029999344758388897483120327148855243763389575518561384058301907721972592684189224418741489401455889074326084123253121468285589886880590858073087428864403401710306178556799917895405816269144066338155055089308885357100006583265184490013245619572497037726680847737343880433536233058792323653926532592812871717567249338079048822070802870853083117155947141458599534201307939465223781923434519588131229871891911316928138078170709473816157661591397934342105490110496129387126090923820087192730303473132597535292813651780587836053887052022996665061381017637693653580185152523343717221471246967953849507883535548973721595824863995331417661858293771941770630420137263869487971322225583795554280966074943051575718201797908884312800901545008619263230138003601933181302291327558792798996665834078443877690394329235282698672913029238243361407612419162734026499620222996296456337635131814648115544737688617606679984761682935261456356472432493302810478549950441133423296702327208956432942521138027715071962919154690279517028264925649350662913378100912141630427474594849561456008982958185101668411983758666593115789701242375964302073293400398233892197702236291535222819343752179665570615259812403657457159562865801015615207959234687194933376073270192176942454841849542835054624238225817435275885513419742875092769064307622757041292541523953530068098672286548443858200928986014663645374286799791260414116211655896172281707469533294596303174252408763978397790658584172267556636919419076047432156332754435386835292996124130336393617538430033480308501795962307022689436275302906749964959774076188985415443088049452906280460739875421859394651445201631082189235175715126816157712587919133816774539473061674249732456044159765952070987979317729083086763763758228543920390008848886275167937157304479699352085819177346529394895537700738344442489160761739843786809640999071145949461586104545368812831332990613342990019083147896326319856792302461823917867839765604676721630320487850465695229564691793300597219554341855715229025219305710440341795467951672874853912093887305567078929454576779290094494581154768898969899485648718903499652216699622513767750653860498922286207800489009353962977579619700668829891293308453747405984688370932663325190571325523322666567197769573291746470989381084831935363690841292030725673165205867914253282672208926901586825381677281)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28485141944798668986889,19797493857452180447151076344535566,3464754697251131630728731183638439942439958521100718393111020901374482,2139417916241367092773257386516,2337514925536680037839022496279,422945697399938533270826338666976135546968678934237548178918742553,28485195987986680093293,1881890118967272017599482239723,1911609143571648241102979341036,769324972166845239721919069938212243407981497302784751,281713808976379604833344241,279289906552890390252821234,307104350925728376260303604,2228535090779487476296339364597,769333741845827723288944916594174620614792367561906934,93911516584763438887833346284027960431940375157495,305894243703966059134753528,297424236695074984881855227,210375526448060995361053437,1339473700024912873737001977855053291756287,34536502762275232357120,1822460533715320677875035839233,2337464144601003531920529038082,372367009952535204732902148,2416740668871193653455987448581,6302295203290089980395274224042932417661337900126813166345,769323144754466349806948716136461325363739656090688267,3783299521305050719057461844760,1911606725719918924455430036250,2052752064314461085071299255503300124777247,30911541116865416832086569659439904,2228535090779325313723062819617,696981374102545613409348063619647491840803,301050276284162520556804900,3367308141019678070733075487527,15659832764987861434772421641116456,32322569069099636366121,307103760629918017554520875,769331914656494374383848592878937093070130591380675373,19797771191084108875880385015356207,1822460533715320677873962097458,19797771191084109182061381291383605,295006385055852323065338678,279289021235262444668558136,3050424501049698372592063322938,257529684737870812538510140,276871759909884336914471744,93911516584763438400986187525934456404847081397057,233350430349677100989061954,2476107384224474260752938998624,36159095574647381859171,151133585647605209121987472,1399390646588297158373916888283818561477522,6302382007718337633821269253251023510871624820222339685353,23204671235914652251495308588424171,41966689163378059485286859360772895524284657497687370546631195963204934646,31585856045840402383918020783941069634440794969672405137374581250647759871]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 136775251857455919923547116197065351993235044094735501296498770525043794282483067108556331166830223816484704710798926871258802823785114631313560463413381082119714782545486640536806543837934586270651921479283061643151202563521263760380091213286247177477606650536790865564353462150357051664258978293286934275306562241629743141050600797107420079258039571593787986412705139360313141902808489599131118753610314354885500204564966558775731294115819995911291088208175301273910858449414172640122898578080808498067834429848243008072198593615508508701322721629593829759817098836874900535513195314068340485902469440886090705674550205721867381599058650774727046934472573548562651080404658144731749967173249442128420727997441990694511782656167479827756468237431627888347921237643139825419448549843183410701366772081692429153721512664987556738106623741129377446909272039505233198922676838890401917880409638843974808598378363296821283059850722027107821121307772388000834226005112416527779305466036442309893681718256199843373268726125218657417016167930046153050929349077511372657259264549785698722675392660440518479032727054660828191169138109328313096666532155475410138096590957623433718590337397767817301847631630313664689320963600314146891359461412401293617480288294859335506409468288621022190457292077784356219410340710045576298789819476395202626028325490594695315549990989278276893585497515443660051377883987793498225126354648182072225316206445230764853993635114213095172014602840496695933932424211693789262624996551231815529063147538349699749508831746701464258518672989161367802635391642940356967535054885174728065615224908952587818686107820052857068389520918001466324630978854711461406066640344070115859600129928599612950248268653438576489519273084914890048555334975163212236391628397081633895659303301689066177248364681070473694175599380367548254850208569828618655126927831459110382292727957971054252141679385713801273323812469243039089909966090714334099775409936694326468094737603714199199636386897548339864046850348710646598743956395082814585133928316271878244777806257236875662909691265095508509209628073044178963050405740522874773045260200700202589759710428314528655412134339878221522546713559057457795116286862648841315918987326850866931514850314179151896427763596582188709415989695283491384202090004019399388702286178993429322920898667017712338130254854874929251842357256958491331978706817092510074989315202824344554128742171542562946971724537788618553967347182600509555822621257655229158377280763400352300192218722276091389314396510089975392855733863990493013797672560177776387095665094433999205745729306863844183664068816536123613348018324206240669468042298821953742148566154270203859981041792456972079128473400382314659769800923710592846038297330195044233222274051955159205625962318011920779736420397395827877337820547087997532217496548512598503890878880296840821940893950808010072634935232976779602282714932006765866210545224203785993876703982872192724083644065074863772021392453056787430920782661625735396521488950779371236803857553700807226506708745586226594509588489776425432794270563611787657673)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170824053538605655195945863679633104003,769327529973176436703010379053958956143128310067895428,302259202175839142352952453,307093872184388361979370631,51628402233513034218046819136293933397658485941167619246791816,3109815400085126236027799542924,3109815400085126236027799641229,3050387024349236269293706845327,285341177433676756256201872,493255903213783105795988625,2773169452988929417928004312213,295010370147117773816503448,422939871562847357406838076349469503293921892406302618166300384412,23204007592449162097017086804532381,3109849250008075445639591140510,379630897064532291407912095,696978715322154330954464206320450073664672,233349692191672781339008163,146896732600570261931059134124626910375,30107896902154591837352,2436495720228649482054496197801,422939871096938776314239542361864691924339820361925395989663980714,1176403965345284609795491515913763600538290969347497131,1221301295644089947442708713974816965496120053723438253,1185383431405045677324934955525981594005055855547260078,1200349208171314123207340688212996332126332604787334319,1212321829584328879913265274362608122623354004179393712,1176403965345284609795491515913772751132289806003215538,1188376586758299366501416102063375391035312368739556531,377257298732733789898508348326809516540899874388462450306593319523968306322612,1221301295644089947442708713989325108691463692050898103,380875801521399921005494941608330835255372914992066248566857755673484410952889,9637101284108571523444666498484477085889305361383332682938,422939871096938776314239542364523472434468146237738251782944070843,422939871096938776314239542364524446108983459565782365476921482432,1185383431405045677324934955538071885002693090305514689,2519868375457060995801222575325505276635391202823483558957053618306606539294776514,422939871096938776314239542361864610844226265013827450652078513347,422939871096938776314239607708708997274050598471692579030893272261,295009779797226828402891975,51628623008655544588745480504278413738664196764872374397443274,295005647258153567938288843,3367337155829698736953710189773,422944893563078551256136029715841176635001190290127915607009926355,2476177510334664025948669975764,19148862845242949285967996393233621,422942081421417287846118045147332006665923147210325235441906097369,285334240449001960394366170,5174273821584839267129660755574919706605919452,3464723424026122455566250687900219064028768331303963786320387632209117,1536052951888780902127025848530493310788443618243527035228365085328777765249535765529195912426,297423351251339651318586603,10385851610443909113157687534591212,32765309057824266591470,256318839249705473468570863,233349840089919732853710064,16816144910864065208946397971921960333371809012,51628402320318194153275473378904867448408036125998823805164791,1822460534305670535827316448504,664292329748109851069134687919590429302009,31732093114755835895034,664292329748109851069134687923989281119484,2416724952245188803124070227197,1339473700024912873737001941824057249537280,51628402233513034218046819135807135755293628562734432072637698,4040782583748739252703300099332,422940876217884094334162207343208051909300504648684409987270057222,769323143862382094692525379820790259959815391833103624,9735180998723988410379600708103182085169683263231973596426,3549170796561997068,483588923893469157392063757,51628402233513400218007725731730732652644561471622160879852823,513810151120622790387408160,5513815960464363002983422533850561272602754582807380284611239260396834,18700092839518514606684153430243020319554807059345678891338451061193607223456341105958,299847252377682208361979175,1851221156783989188807646457891859437591851,51628672060497167061477746199661914429086746899179097902423340,422942081544124698228334531101607518146630937103631809587174579504,422939871096938776314239607708708997511767731587002267001914858801,3464723424026122455566250866349744107616401260787500030123580160417074,85080734133488140559410610212701117756,233350577779496883288153406,3763492480381300654490329718079,93911739766462596016677571763032878432755954097472,2337507670653596743769121791299,51628402302359261766144395937650520429081897817780394208402756,51628402233513400217985945001386162732598440617743254895861062,31436566948994058132809,10385831759876343176705040727317836,631603954388920033909855359428586725711181,422941478819713548814327699992258826860558969042321697994515553654,28383014289621995155998722711784632735623998504669964103420062076799950214,1221301295644089947442708713989326584503088964294811015,304674839881480786272722312,232513653060583384317941572376823436723635901572399287528149170947909851749769,304672330313410112980163978,297428959638095574791593356,3464723424026122455566250866349744106967096717314255398582843865243043,3763488853161210035821440048548,28383297439827937469509695223662243840623762054630717262773289541063548327,33797912324418076843432,85080734133499023252970383310095785386,6302328132384908094017106152476701213240203116891843468715,304682955638128525574446508,51628917280737255113435020442573418948772717701129323259764141,422944692695739207243769523900148287079587731396184286171470634414,3763492480381408787072150281647,1188376586758299366501416102063377604950903163151588786,11062411092174306101507333247591457645662969268,422944693210810377437617121594827093167980488939639616085071109559,3090491791218555206848580389493223559860054278213656349916566211752568645075803591,2282726176699037427573749198072616714675642865186147775177310105713366652707610069,1904751845872299084332577434506650189700542076920876733511893330618146770957573605,5298254863455285011461121570935558327607719887551864354460350075018730,78947133719417417920058707955584836291233147841207614674214379,232513653060583384317941581360674715102214914407465280182723780241946481434092,2228525421439182096894270610925,28485177951572433968623,422939871096959735345228122871649257952135341419580637417498353136,28383014289621995155998728193531006012343580942249601504217433558028066293,11715939212418381262066940330641223930739533835447400209970257252723308971820076279675947162213887]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3343513431354909589239925240590281809901534717556474194748579406742372207457233092662863839458612246852038818660291529815519177146666196684210824556705158545529927334401947832420103912114907322887797825524869662163403865958740887907648376245594330561351422708478859671066455860114962925858595328856108454949035153256900228525003685560175424052853393602728675410072625851875853306943592372082062545927973471331599661564688504252300655722979141974597509931319565283172940054539828666306734170792023964868260955289695550342160094569216821730749971909813363101309773502642581403722695355526521764462079125641889099886010581388139662768418757990470228209399989328061996375045935608496073248406424610361752880531597939277957402456218179881975394555252143917230087010767535730133310415383015265400273543899781686584537360881147420499279568403079135031735337803836751579963319387091773636268572101672845921404268206097071235958526633403043998630650099500174901342417725387415950168362307617295794765698940864429113995223732838769922492842951780668031338929876938483737275916610344450167571423643799393440076743683142129618681958856189089434879213345102645953763343279291725984774808501731862872226566877482936453996988595210518448135559786586435363243206711616429156932467682867898154190259831473034897834514257274473589451223512393687631810543520833199814902249883032048882236866788377472223513362923837645673514965880223136994755024341906244503665067570495839056713831341755422987830798786941291743243601204448579392250367215308071136469368410441144053672172209920903177615029504481658333412055385406596510844926814175765889538403505271555175807620234853866179213179105525594732088500737320409015647450077011502348297715794501712415968867850501671185582614218032905530355399279561550754639647637613461035527855708806137995307260749583880705378827805863529540027952462660166904100069504645443029315488650235679907674659026222796141758445161689074294621112393934272677209282681055520780104504578910235721994335378656380930857561359304976289057020773049097758641374220186306569530927185234899649522511890425522133826285126458058772128994949588875705089202678168774015872763052945161764265130643820487729662988809896478925087459924819702899376898510121819549039220988675589041001251480484722642391734547799444690202851398286516005044549361200458074513074265544456723646872105577640477668197019949727675273102293992130356378045958616060863066808967758933165243422171503788305925641911363602152409480742001409294295453745488514383406549409882874149768758609121850808855566969246497469922021880577330640202714723416449626169867873120382441480206676171232434425521067725422763525547511942655519083244809694091205410525727840277936754994530352436690300699028373674707176428000211378119751152321414039200565798682190923445082172568576652241840861404260225374605267832410726231813322720665970734346244986989019511974684235281145647833299552384845693838001957468429687920202000751352019235121036285106599603056444343139724628920005232660364021944747200701097383652613938247834057427321565831143819219887219960499704422456157810136641573389275848816104927740355419977468068329285144813068047334828876034199292848048293441011564766203035980576538668780980005029758027309011292235421266410415274245673424830525125108646795030770747573427663972784154570392968)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1047148401282196116421013256783278303444582364585609598038685587534888043077703657919682387475,296214868171627981108354580,2228525421144070220511936749078,28383405305946495467063283109987953040706115129517423021902925465763356226,2297859734160186512993977278055,422944692818434642446053089073654318127801846836535597537407934057,769327164419186894554059664842685665562925585944420085,769323143862382094692525379813536705168274602214170369,127827129131071644682086592244356252869119198177661391251046201461941346553188818220916505,769327164419186894554059664842685665562901380582481885,8578357872777827082343228799315964108610142704527378655348206211150860381375090554563279457263596,8578239703304175655725951282363484994679784650524287198127602818968117532376385739626858305855487]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 217394996700912499098346375228274255264715780896911725167376603974890132219409136294707667902885793884228125891534573397470536170234201824452932488547424244757593675323458895740980951950425831920173387886435224623916300219090642018192198886805606254134336393489863961340660164600068202680829271104253251705898243887189118362902212735365296469753143954602628982564006698686132762619072900681489464787091456765421848363574826157474259842563718736436938418958586481933538883587416977408249581427264334887008561696866167552949830284321070338587584891087523293398113756634824698451943504169895062865503455786836643276114389450346100440969517476532028463583929110567305657487010555059824255018646510592370865742041711167587174020837802758613356637306842811195438659915668974644550689597514647237435814429971043308475168931767742178564630949733644339772504648255483768853236418519782405640896954697068346955410804121391885994562946218003119221612878265797527816343941268220134333554716457404337049489962552697036265290903322937298849386040983143391361632514298161114967480315347555184040123964288184981239695070117077059916472399289074087758508076729034739531361517035329799624317353433442941347068150014319832459646118659669646978532026318658406486171227946151178467310873582829903011785817718230915169302893054415497714212949512797489111380026425420545748276685239032664893133031215337928815384243200007089713248575717059151471324605494445775396433125048936609176348315323050459912225182877057419191109876882716803327525520260456219809481037426229403436971032154638363107319872179641312190107474874287794237613943432558587208757886638998840955905806187311892635383708254260560374796679724502574406841182928685947342788272505737825143371055476387118895260085732413060745572494881733044452390153876637013329968236162958387922175131728414682265282914755605514298744065124794478492374667112217248337283846016981517083488529178920068948211969525550439035077929720005451873951124710812700163653739950873191946718109622677267821683989239971555766976992720303812767310196840036682786393799998667224523058920002653878830510949221117623791424283730090450272029833873487991403296038257422963587165479557076901486686135991653518289822563171603226467272685315319614657678023224815309257848836841371912959422187537479361168495734073156106216250933391430623039964896892234430786190938802740716573164191500502555429454442992679648156942947214003624059163372624336660338575326592684586578381023018860265697745956346578028245868737153909650281478854745896771259765885939001059280742624108950319515726463917229457612952194298638764988221347030160221965358122090791693405991519571367553074440798186321925660234565499486780038746445619607722898493210017939746020543117200181883291888145805)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307092691520710045159006324,252571818856393613757007678943158771845,6302382013201020671069417819600693210369193527484714721414,19960307762851802840660115499065480,85080734143368687593267697176254226571,51628524928940929216536263869861685826298889293640953109029005,3464723424026122455566250687900221057627303727686504181140575135867023,257528356446190115055902865,93911516584763438725574076708369532742538070728850,297423793973223808626892950,162183666145628870042725544627421126808,233350430385732287898362011,459410260377588336681722028,14118062570362919285086777915646126,5621571819972005335964386885267637916518745934791155802593509756838063,35126762546024131371184,28485141944798668759217,31731696813386354172082,37339507038185021808819,28485069849815329579188,33208012896797813874869,27451998116492703867062,276877220704646869425496247,769327164597767100654210838665623473018921988851638456,287751354254497071139168441,6302328132384908088559295190388417288706878281386804256954,285340291827831633759871163,1257898213499882300444222693564,769325702917663905173378241120989641433191455865053373,2446402867910741228296811520190,1267801733813660833923711410367,1257893374253856096694876152000,10385831804610435641393031767040194,10385831759876785952599403114963139,8276074915343750101992632363327684,10385831803404314033122381105373381,51628672063491784451700992566114198992508659314408174241849542,51628990822562822564215464974811318130835186381410832414548167,85080734143377149040987331453011140808,51628524928940929484150660076075201649084534258872603001626825,422939871096938776314239607708708997432506923500221254217981173962,28383014289621995155998728193441786697995846472441148765344304979754819787,28383014289621995155998728193441737683375844043877620790390005534510981324,3090491791218555206848580389493224290789278889965696952899334390025724224608542927,187506463853610949966677960025694984227103837206123160031065361701889772736570901500469456,11463808182168729082364441101508548205567418578,6302319151456855964869490951280040086332404823871353921748,19797543378680824523145540501348566,27585344862694772468870785960681688,28383014289621995155998728193441781248160333587540338399600095729295761626,295005499630151183516180699,10884026937243897532069148304969246812118622574,2268149173217337386396398952815,307090182457185464495022449,37192960029470453768564,31288488529444641350006,37488251812315718525304,51628696580425821138706936572035688368825129248211106044191155,110348280337824833009084591246181799307020939502019,696982703330828668123036808334367241249227,85080409585223917352839868929964548557,3109852884902137712962876285416,1399390646588257532202811084014386243052019,3723878398533872721526152503797,6302307178834506302481558391411332715247119154567978557943,6302307178834506269813785903906807235648639155705643540990,422940876217884092141865117184696928633539342393135539684755513855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21746360896113602035558658704897022698192988424600474843686733689614253681712224257764935689207245905380738361862877156685255201582807386115375472774420746909498921751259802438179249121406522326926740392074270123221858250729162648432644312935289848287948836885589323084039544065800894614060398176239342546735362848198180544955542406675875736836458676815249210840284189378528127800960274583794251182231226036195877782459020737278279327978829566936191809265359738565875137046919019187141630324297979961176251753984983922113935946687779380243345327772874387521603853002645706381549831984878586346140884074818312505854014381162005421285462334102627169413167672881130754129139573177025056002505855175497528578668132899242260299213124403195382612534659651869508621846323974653805791694938776187763801055054176265150176824941820270289034740699115237312780063299238103409953937963753501219562391780559122340562046465263866059980932144546569192021051513266205349933534906085475677691332129921419530769984401372108982919669813472435885775191840508391223174666940657860667104351465020979522058066569123374582585658473724285174311935905821565304388558026449339030108267422544911479660707110512716558366042769177587458397451271792476367860594953937725757892417431712776664921145431347943182052859856598800763291189816668087332532320727531158381550246114837943452197805080957225068190180946714411532066439912055583843103229499716253463408594111062352751086183983965590491728885811021847697540391843961936091257518691652332327740304915713784917238491033913263741951982756396428384387637360586711986296657276265271062769856026126052943676066396768031873063599789735584524553464361681942794042467035155431435012774794316941359585088677077307796569512201877048199207306609626738490466703443229733316556672128636020787390086803442041702265060774843434314212049618566640479643199655195064284671851311238655609792941055614414795869741648936325553699653050491005552562873908908196789821818174362668191075856445411686585375663955561158943811162367447998241896694612037361736546950085292495964950495110376510602893671391130134132304598636654037800111580900367329990984499248947752219010246160991889800634300839021368162762019495230335468137999283869079038897192643064730341009326631066457317321001580085634700985963430614434966071886131783230129521718617648608543370240784790589045187047542502938908766363217215183747385279892742319831181856766035814216537988963077226139084171852043347124102863100402309513447560555562037160994971706783894455270560772412936062720590681400907563448985754491570582636277470215594578337271014051059995538518729910344876223611538975421649917358768800896823809278457084168775733973528984751999310669847682163490295619149376331640265395950817936505568492008605359399845679969848594618671949928363096292229468345639826863685930135820523820626996134196289074088287768342162010779180824781343188028928474334346094236397260925598407659867110590073312178559343714364909355404919371608981254105531616989639779819045749514800969636698673689827955359203572490476630670555132802022997166633198877915169028513754725654251298108925950677211733980630470000561)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51628500409019948647329384774027075436304633799529494713082386,422939871096941774585740861451355445105446425983490825254033826326,769333741845827723288538951477360943787243449525608983,295005647204103772118819363,295006385127916516320354913,166168915966501173867060172761350677090,2297893584083135722607916262043,207958264762254175902245532,6302352077627734123519219563684828651753940847088568246977,299841055262535713952670467,51628966314606790301474345213532451869116759859330003863216901,210378477620868030871773959,307098446670588099741786889,15416493386689754300513593473180429,81756933848534357692519516704634184469,257528356446190116398080800,299847253368544491636302631,3464741531808504159714453373115701422233188824700176389881181330875186,307103759765284067192120117,299840169710733784568505142,2416730996874286876269943759671,769323143862398430905404932246972346444327978418971466,256318839249705474810749771,28383405299362870373389770538204103562730554141149565040770848169995412326,2416739461273719729719708132226,3783299521305122776650426033029,51628868219926763805993180398506024807987229687817461277533062,11463808176851086932479046149758057863399744396,422941679686981057828788502741677977210443141067240290683347936141,1399390646588257527365632011892204219278224,769323143862382087380878848212456838098363680008184721,299840169386474611397239700,143571553181080818657935215054186259353,2139403409131531717223161471898,15983806569411477528863550913553307,3723878398533872699523302990748,3763492480676610742041685402525,297423793973223811311674271,280497946928776286155482016,422941478819650688897486196941989090630274902439016383526846473137,28383324394837286694499084389753964245186591876801384185818265440883188688,276877220794718876200477650,297423793991242609478181843,344690773634738609935629008800058309082540079434662925936195951279449823192021,2357267557714295065875093496791,379619974628471217819821016,2047347418577496177410013833326671870895066,2476164204180808097878546818011,11240904201946239534567874542024647284098212830,11151701189911689001160292525915354206762738656,20852545597970632786311944556454882,308304569089632041884656611,93912052025901353599648023738339662702570970162148,279289906697023172663288806,279290349526967332749222887,2287946543324916370087401497581,3723878399419406447471489754095,3109856503562993133414639051761,380829490689837608955847667,6302376029813362012614030314195947534791037968200999773173,28383378339416203247269912929435932712783026883071123851653647444752081910,51628892727878044939462339955943726899975141278136715923203067,11463808176851005763230178539142516882422506493,664311603554048732349734839238906694378494,85080896432395980567074139952998392831]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3627903133531028644990981659967501762024334355898054083621710706457720459836574660403084997656828215863709589557133267937843840226537171150969009121873273796195707532907616815745427075277779551181333604695904050359125782436593893191981732856039516284741823775485656192308814666029191632769930220382037356553127569222739935201643935050757781740569579828057142263485564227639145827810387917932679836336669169523198036422855084758853736002364382907508501887018041249256598796157650572697851099941148134674477813813732853052664254426099616446943376327998395091103149761952255413671835307723756804755032784150845813097449863149458259758438593683116940878671539008304899310584855929294837889534145309105148323809586836854516797875906696827340241561392452729946786834895435436891053614527181491622745955608416331208272135902582354654847450975896309603036515868175075055455508676340742322678667184318695569683813266482813839746951678311033350898830574361856211162847952906317515816226779263877086616125424993849963218745618608431744693388841657318059322647127522934757305225176351061626737124351571991965942493864526857866087925736729846856705610052910872605285281987911167927864565421932767755512920503438362837206784629117245006848839512143126178380141434145821074131928249797622416732522482900648857369715419871655819118205001791017035561853167389157009291145225833522214864970380249088103397435048844621794983716082512697784419320874767158392864544791587004810873562097555263126447953871971837348257251302376384857215348861354288977762314307672993251038211209954419448034242936347185837693541968610131933681490770938247540901538072203782344988920126190467318063897250153694459947024451249228068231525050190155704151814892789380993585262206258110337892546184983783718455668311695580207366150402813739006032796275234894032052375400383269761906656934949609926205630090640299146874685128436343231299001591332542335676938702300680490433617623474495180619059766775521289269348391357595271829526629885782512937469063868093312573790728035192252145656152401227303608583871837683568275471476161281746803491941441888116200129077531810629394176789419049766503968335899809090547575262374340533497831777915959488368989701626124070571468857286104511682532687908693101014626659872167209824515182801467859347409583944727676742670839122416670933556642082714686225688112471466504145447332628220667040129894715442505756451608647370302682648100730678306429169646810068928765547125017746291394451307704934913589812515526699562642360559563392318832783199707145780839092138245814162742827246185415692574896796623855621359147327616738785796232558446263415620091908222951817817423371173683756839916972377002523219157964542692127168130359640583216416223475611134853365540059690165481435394504750975461761945298619658750695252885226383163910856068454155924440805599667575570819004277417760759789755335813380754558712364008470493143314138026309883217350855388494988026464254153895618038770071573172500770567888240593239991005585358921834512684422340925310256988312134923564754726698622252853874665486340705608908984476694671850922142990648987739759106427801481213499179629)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1257893368645937763517066945544,276872497851709278186152973,6302313166608141825557930655420456251506245558036839408682,422945697399926560649413323910270210960817857775199054381322740780,18256298122621367925345027650790476,422944491828483676331531358095787673831392185252299565349568128275,769323143862387541204887205046855106511333812811998497,11463808176851086932486301623371323081934382480,6302376022505184629356388712037209275732661644909652354459,2268149173217463502580470621597,422945295665400518432886632697945580334786268355593317892257883647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15464370876568424987733925128327250293436544178330563762479511015684113010072859018269932401049418476689158135204793653501162498509829707375713875175321426571777531690915027626617266135294239819328872230898672018607321728812169525564991373732609021414873674356916699701281367745262019563234649580111501981144096980392403303669349845260212128963477404450592069770132319971907419463652195866660082539328433614726042950360549272304515402943711171108049307462944779455943273894663662054889719802804187140636521153819667334944514900690029029703624126547256251592674052694451349610120848652864170942623839053875893295431380328327805111338008415773078668634460173589955750597329668963800091324985016408440081551871119292344934437115354180291049539881767907630859417122905573099989253276414642287581886837348618219987845708909377229823060699103451587068930325169407106035989107502902947394527064026358762923110679872398448317402869116807045476267870264884065496339794099776935244269729312993384517565485883227965780406193378343864978499954711957685111034322935485964169928925030902130821414416665065158932752653137059563934833021647832394962571934116276532364178653228140954540534082454342365308211744151597437239159756849701796970732728421386763003527872517702780085567237902355400575260489516583314842883297951688828001117837645654160407958511303707578829875196754641989006141423936347559098567847870002953117608781808383208246283263033270188326107765910724386861701051910962121859251054709421895328163322729927226133229283105315845318695806948789838192888932282111686687535003025567703130023607506993133928233118661746642517639950572674542924443319128832278556035006561069806849994356810126288001196069041218143364166285212634119033706108371652277087635968482856649638244831941967329140072738996214819883614785702241096035513796823852352074246471865234372544921209357404970590417585900595881202381449552457086409319338558627824379081528888180712308553887553654884580641027256972494861825079553083734920586252525015040181834764310301311066248725590270803226345566932036016755315552039377496381539504229498150636497192339442624389808380915631012075682339169956040069203024033664744303718789654695648801904912058308951535735075123727493212936676084444910840785257588026459014789003052041599480618401030553855615662594463133184056404838794203109561416490625611332394748857717582012546668153765523608133810204219296188769011761268827898335939162903881961007123240502179525525247806746548689705451379420617461416754962143957382137437535799455615809456219108031357745109145968091596242636078298957318616494130394108122978959878874966007526806039540770065745106090096319859344915462029844455769960163294490076391216055730759688192478616928903470211664032950484414399375632384073417517039622308528)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [903974209010588070967430214778590519933714138139239951,2228525421439308221873092339216,170824053538605655638902003205808727726,127825732578393080617799469822177527281937403758569527871675904462680479939108528468469446,1267801728500530170732697528009,15659902110184014211002538731939530,226096285172231957805475531,671442195246449561757949729502954779987784319589525207666006566605,19960000754931576289883107172820689,20446392276790151813881690279814866,422941679785081730378799877326242743077172994684292382732072658645,304682955638128525574448854,15659872394787220599561012016981725,37488323869908682712800,3060342538362442688308166010593,19270005406217622384546416249007209552131204841,3109858921119466405711731140331,769323143862387541204481497430032229300091673141192428,11463808176851005664175625498873765632193832768,126291913823769722112944677404126488389,383170293469302632159964874336723370335976546242176838,170824053538605655196000001451684669331,93911516584766098074130323220891629699678202996629,9817280523466713163437383461611417,252571818856393613757007678942890338226,93911516584764104150987200391847026208900391348206,7009572407734861040952705763296774023917695136391980807868549289127221189179037625694649640749951793938802687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2998093495503720843321878979759365365612631673828637487316038703636839750293585069657689260005182432975378515465075810450038195391035409637939016660454396265163218765661184541416682234909994039692373363890596117480121697250780785801281356515621301678825699371630592260702984418746033562033324020633934709351940309304729499192334616419159950970273276794163703384094628252501838699241550219040231962394819939296177489245694769669025489346957967122882622274053855277944529455776490961164990876600833371088101693311689869150338017258009601199584396904912339630373516752085192574969960688615011636551601173221289647759645796007212321974472645179914556863997758562910206533751462938554624641372485983568959124882157168342090377312278407826146715829493275023013194892618746910106619811557861363383865539380899564838531066677915863841449155988319873529942920950064029093788293623267480684100768904337842735475514335525522677898034939770907165508434356696559915643975310557295207060047002811127846996800559478362405362381744536353869990076366042175025123322874205256326773121824115308017165885302717682865085432140976828467663549906579420628995241737384799062888262436441572385447185467604450848313102677111539446196346665383709179843830743284382886544691125026173627941381555071670811987660205032950517411546423601458913577723117755284630692738780216004911984197371003667891010051218390358408341717501834364043355222915798459643557060037440245326377752354824604563396621126424492287215758750323715977737146248015369010420165332088553878601747104830721286558518774420997725853326808197578744169828399231165984324786880629444428249605822329150681109546478022629591137314446890944553083509640173606963833968490491391760433195503769617509743897873323331235614026677586829788591524601484605642548858920403855080352862805358599793864813419790130491022620050408454922498196331889071949240439523895935521699492881640976696057520340817055390416614498165485444564892462920655356947120469842146397410107406927638083914935595810624683715493684511967291075405835414348648033714672739119080220180633978814049921653237657510729457472592289639686658410543519468065813357781864026800479352849830325507416892234897855738776697950908005695517205227166889937742377142553132708267396275911883181167907151842648403784150021811310253290272400705835883781962610415656564873527724298147479516310446748927054531867138480380157403690053967022092621771875539837079924748892925250445599175570654478811541955400644598626342968541089654002269876475665235348390827619074266085063994224989743928065389328015701380894490125638297385560674996023012930888401526537957381960930765390631748162864677757208405276779502152530956169312543323969888565457636693611942109852518152529574685348450811368512959419665432776928122951913375407490785168410203610754589748035075374552166019878648397386013141438161247897785364646504)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [170824053538605655196000001451684669473,277154422952923298767151708064971565092,10385831774383895787981550281205798,3050435389646270299072333752359,11463911643959009046610854221985858741452810280,170824053538605655195945863679632975914,473911613621687650901108906,11463873534994966209873980379807474609519208639,1399390646588316965415726045988934359853248,1399390646588257541874217749017810697595073,11463808176851005783033591799953949233601980610,769327164419186897877941020021018645422095749680081091,769327164419186897877941020021018645277945377232136388,769326799043777566481845222031240193687726511032248517,769323143862409319275964447398842157662532699126376646,769327164419186894554303063667495166858926430780532935,769330087913273981953537209402055066616436695569410248,11463808176851005783033591800080100600703232201,1399390646588257527366517581803104876505290,1399393307640496578594371840548429702244555,1399390646588257537039399986332426095175884,11463862643298172421568593706019820470873237710,1399390646588257537039399986332426095175887,11463873532333913851970835871657588595262630096,11463873538982974913852792710906522930240694481,1399390646588316970251724472352630411503826,11463808176851492580673538510707428147194112211,170824053538605656376771766154190792916,11463808176851330321401545295842457859273402581,11463808176851330321396709297308007772164860118,11463808176851005723614888356316887022600333527,11463862643298172381944841042330734640703613144,1399390646588257527366517455651737775253721,11463829976190947971845094117898931486791706842,51628868240879947449658377587384403462801265317370017458039004,145065501313268965637379895271408128788490279332064,6302334117232685585686140563733757490192109582247800482018,93912096632838927555528365796952329217784010909924,11463808176851005664186510996338719299449792742,93912007375389025619865838707168087357090914773223,11463917088476879771722748436252819912492722408,1399403276850464965465189578590051959711977,93911516584768091834974563603865638972269641738474,93912631796254584477353432715121875985669735983339,6302295194520634059820168351598380541706358147115187841261,93911962795697969717832188445363195018046277560559,769327164597767100654210838665623473018921988851640560,11463808176851492580671118739669837783617120497,6302295194520634059820168351538957001378616767911917922546,93912007375389025619865838705987297562596736379123,673073237361372436887624821026679842847015940284104038648832927988,51629015327524237213883792689922018632201703206557348126927094,11463808176851492580671118739669850979904661751,1399393307640496578596142800037099857127672,145065501313268965637379895271408399041858296228089,93912810202216172316512087798708121057792005384442,769330087422461559019244628474581132214983635682863356,11463808176851005664186510996933223037565020413,6302331125540261369471061593266075240335026698989134555391,769327895170005564658628117654395505547471385290746112,170824053538605655195945863689029429506,93912810202216172316630934878183282440062453033266,6302295194520634059820168351558814821614099250394853157171,143238624266605336989625289230513819963397619722548,142142498038607159800972525605976607698655670315317,147988504587930771473787264936841739777279400487222,149084630815928948662440028561379024108412554586423,144700125903936239907828974063230175049444756957496,146527002950599868555583580104125528824014672636217,147988504587930771473787264936841811843670605179194,143603999675938062719176210438692962784702807550267,83767947852194388746684594232851831861117295545919344412600637,6302295194520634059820169325302675329324122243925961746750,149084630815928948662440028563150037682063437867327,1176403965345284609795491515928280894273596836744702272,51628402233513034218046824453774378657769684509627371284506947,6302295194520634059820168351598448248341433096983467665732,144700125903936239907828974064706040645340198480197,6302295194520634059820168351558813614312097539404912011591,51628402233513034218046819135969949684876785547572408054065481,2794064042771025746564238667870983246372697311731027961240190315655327050709477707,3464723424026122455566251000175993369552715310790594074203400673601868,6302295194520634059820169325302675328142701879501978904910,422939871096938776314239624044921795993981457835598651936920611154,51628402233513034218046824453774408364697799151659127964576084,1221301295644089947442708713984489405340971772717443413,273225343558582520572643791477585174106746401823682097092834547181809012615510,273225343558582520572643791477585174106746401823682097092982175186392726317399,232513653060583384317941581361406001253118613294007161917970134954670350182744,1904751845872299084332577434512637962131759580352448164053897026108631520322922842,81963158599420112519280972839716159666477578074893208994064731,93912810202216172316630934878182796022696871995740,310727143599769303879657822,1154341480712457417853775097777874092927328,696982703574217583366856853408537700706658,276877220668611490638080355,664272391165903889725302217531119676828004,51628402233513034218046819135969949684876785547572408055146853,51628402233513034218046826447616411957688412993050597167343975,310731423478581585657080168,4576211425201858923,769325702917549564316566824765143338852254717079595373,93911739766460601119998594999336660705495769033070,93911739766460601119998594999336660674709443455343,93911739766460601119998594999336786826076544706928,93911739766460601119998594999336660683505536477553,93911739766460601119998594999336660714291862055283,34093276356190658505078,30256281531265033841015,34093528557769791252856,32322316867520503622009,276876482852898336198142330,284125610047548080298371451,2416692306967874087298039130492,10142403264407387126731452153735549,34156647478486546852598143961934206,9980015230933755707253020429003135,84415876746694950045612314105944189312,3464723424026122455566251000175998687519542211005147134511566937696653,2104869527630519751403144165054367814398589832582327059869053731879412394904136081,39881383658228796870613430416479365522,51628524928950429690857215575924626764313919926195795285911973,769323144977473801791281292839921688006995633046432170,769323143862382087380878848212455066868549084538874329,51628966287664737252946204613650230842392017992730718124780003,6302325137766625824616617278231127547385603270393093040612,422944491828483677062237531706722926406982755957610990452046440948,23071097847026405110635797138168609197248601794826651911037464960715812353357531982335]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 171373742077011235502950220722505021397774325432424262957642269537615617588171392883611312900820630359623099591386016518184447684430837328385192848256470895460766696266909830018355777007171268259697477882525255225671543545800868756899192597866823776401094438143946127908674842548915809311354131599104955494432228255052225021005320368830626437833219746979153450507849176346219180558371706076113586934817841718533566696629785843661675785214780755439003385070790487135237829061742200217852792981211743198399900629149442778251610943222206380720531067786284430486171997473906616148479074484074685074659983670047286530512899399824841141762700823804494729654777239595625324793768366015920012583509297897688699096094234942478695035023273565571892184713035116894783603031469411672259856407598163024571794666540843692922736157043437907211879190144423418210893058548033154354082219830120026728018868465411144932619828434942556481504559610521436374544261006758730821648549131579309466500444177052891070958435333211687164075619408439778722916809201083951379896476648290324412064062147567628930493645375488032903446308414761988422151184860141234069933463746210857748638114741181373428170930412396006873020410147005103875098866153245834135381584152326271754856824417411256312998176009497734156219761764697041561069565090773140807855511797003016814266880840005979028052460054885591811771334260933785516841697542460352804711861180636185155048004861918684949695168915710112638632822109186224340539323739018206089953958235264176199380714993787504190615972886324116672452133177718077571234413693524785989229794213874387319634081064588139677730728065664390704182354136013690323291874220925978443699873714373687399243417760676878901045877661073819066941416683611083530112984159862531668855830146249682522706666003613238956645902830335823536287450855778596413433037722570624682848678432189307230127087245260712445545409216276581157226692520114369217304898179315127193034071589743060468276622679899213529349063746151674946923958991682828741971966889724221392468904127702889292724399216585429624579653801201363620624536998458947000549977298511422534039804048143150556510507824470770988380093926736301502218043078963730332787721201555632344356222772297240678058454269507765704690732072619863605859374038380764447879647773255600479503645313524542241125540826129235882199639960214718686545148308319819695711592728976551873375622806048368818791714118841642223346767973703972431736900540257638834829780463341370999583172151301142753697893395268970253632131329580717629797875906794436754602149329164778480955603834323186318648484175866491255253877922470029648060743429954493563017385387123975408109262609947819875936554450016344258373421170650986059142435932440426859610655207828993805144516524792734499683102797645267656991951609780491378509621934636247696107138638494251991544717732146189036774892093648805414819673843134200028187201545722450952247503105166531260342835350831970103914992821509408146057568626479315061374506465211640498518517240039940356400653373530129425669263371410954912048757628073150883125890166849956726212883176533299087544259686441365460658119415458649672172817982471169052013076270431476938880310586586030669106676618578102223498688046504514646875063577273737487431388541552177755083966688579007774061842975878741537946012352549302286288591277174577295795382010134896510733021661567877738313581298221054391873292476368)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [671442195246449561757949729502954779987791573587543015992069106336,23042055352555132662802367977761441,6302310171990171782941055678683130070302571493667695373039,3464723424026122455566251000186890382122770906431259491201057951820588,11463808176851005664182884219474420947857320771,3783299521305122719464814521157,20284737160649179937807856760138567,3464734949790274892850313534206986534942226267516114557815382565333837,11463835420710522597656078491129963455897283409,164175317381547294760697213419210976087,1399405270692527979570752259647507831073625,93912498013582734452866825556440468636621340027766,11463857198782330095885479830963791041855368055,11463808176851005783033591799953977820904303481,3109815400085126236027799710591,93912587222008046770731803016925676238521991834497,6302295194520678737547112426927016981798055188339090664324,51628402233513400217996838689831325623829742911293107941550984,232513653060583384317941581361406001253118615646826111570559329674906770746251,2773112635984218767575747275661,310727586555814252458945422,32174923050122514115475,307104349664727077663746965,37488324131594597608342,217630704895485827718130583,93912007397188365156436185623094691203386384460696,93912364187312202028716385311838517098483138571162,297423793991242603572079515,2446464529916591988832194571164,1328608593064991703390450815850543376509853,6302295202194276011835190247890309765594617869669112359838,6302328133481212787869892856881049403735739863263195048865,11463927980173673639256297034009001285976992674,11463835420710766115317086396854599412421634979,769323144754466349805975061424565538406266536778410916,93911516693660443091549690115303410449978605579173,302259940063625287484910503,280499275220463577755429800,422939871096938776314239607703391517551820015948322529755370793899,1399390646588257539456365947606189204712365,30586745259802043801457001245649839,631625222361430574600788342190643834661808,46493628115405263794616081739298197665003636490770452615946206270716554174,340173277405336731981206702506161030654627551986788243259630865385718905711552,93911873592717175676538597450621233136088984726465,1532007229303493331265382046562244822259414344429940141581450435057737230527507594264951172044,23042055352555132662802367977925581,83083646369913287366921568327295609809,23042055352555133149195526585756627,2545511821136540349701912439764,422940675350688426163524388658029646244882777021168590963827157976,769332279674917556038479320805906071211447659819051993,646759626886631471125625191764594522413043281605309700505215085532,2515727510701000198672327748574,769333741176658336103686822016374908781051902968998911]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 324547426950432060387976966012798849345480118068190515575640608304575989448070396118439768844814457840090028404048070364684150322699377429266509697204291862325822217579608026772528049892771233200881633362428605452059203140713375503762475995490593916325566635427743334341525454310074339698001821062785793721045774136246423317320685252757706889449342641604898157540876645853538383187963189591415896829531550044412247854120634097528165504877185796441884127615127315707320421225622361136102980218216731017471483446720764984792639567424988014619722571480752066921624692380870288721727756619300156986000511383788271944692979302280277517483089490821296735546917131850545050946000430286985370546611033194120455148973370451765629786144547422444273249699804266739909194758425856435963148709189210315122147470249755426082041131873085968646129877570660519291515754260831751428414366841826247765955602723418119091995090287131764469313872172664509246701451292279513729522456275571953967247453900625409283190497414868241307785269456346899333151521621623976864589879024940473862476814223698849681831915861500097044275406245370194672529687719432075639204320670344788519400819896703838881006527733789756938923233715873492040717348810201825734800874048752712859390047681883399796850478532644423944392353445272751489377974355018478810467952221921592533977422783754127437594205457063436322084620677162821183972611684812242916755997890749266841106848251671132199958555726005626789098562703317542993119212135294397074160437942490435723460610586659991982704094079741384653189593479989423373815726508059468341797624705490298756061192447263953870552168425387920151324719534173909456890910383953763067541229431521337152967961395115723632616399253794567457504491479630404907076079313842617663370909141539713153511534429234802792368179951060941660379934219764915040252318046200981219156019422727197473762494505438614292974975730763024415906298051361758918052862477095930256623867982925256531143474966980729448754915920362813693575925303459067663078429813607558425200200358373569208239689457097791840785447024242759302969668205690821795485066500708730037088787251544028584824583899882561348231370445407124884548480472248713170725412038053089316101225946515203082322347071142563778097462093973405382372025046822729766994850545774436793119471781659642752902795901488547535340723065424003506910696317176671800914550993427547353634347286278408393313421160405191569090804690905855635432050786119224668634094219986495753438754969425205285518974093512948408516568908380012602599577884918117955477113330371413567177283894289429813690800393002055616698695334486738671767669831816761633022319005152929320290896751565939285226296729803139547679774183253845622190741261065098758806756040571109902781499078805252496883630890989620619438992536741511823107571180569270106901698457067366577965212840742619877555294798477980306551404959763882492849720309018589081961620361062401306626788638233948449151816244441705020653966844524514550211591725388726279161002406630766758459650753058902972716061)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302352077993287998719182474947291126831352070514031340545,1399390648210949347789116812073511234710535,93912810202216172316630934878182796049103673764922,11463966089137716347230478138909703565615246395,17850659869133548515177047356353597,256315298033360053704993855,3763492480381408793662777601089,310727143257405572244057154,37486918601672762567748,11463808176851005664175630073666254126963240007,2109704938332592719011907382344,26566248156187234839625,769324972166769016471728779729651625979280223798438997,93911516584763438400986187526967816388346461432918,93912587216563528575280151445474865251542998854764,34978377824552027761773,249915310332793356762895686434809457777,93911516584764104150927779271142550130966534696050,3464754697251131630729828068091776864647656236973844121690379459636345,769323143862403875423275726683510384006080622436428926,295011403236850093466463359,46494315646707849967627670522861068513097263302099915045746175813415644289,6302295197078708054406709227992716059434952298500957023364,51628500415010279687737561495627389072627169857626537492622593,93911918172426842717763224695306446416066037296386,93911516584766762931527051370728654222491827711317,769328625920824228116245156474242196272501146839363039,51628402302366569675749914525189491260302024821828347011411425,769323143862382095356814789824066794659366719670595042,769323143862387541204400367789199770835051437710781923,51629113470102058609139545054138816576579631520577981021892078,769333741845751470792493117604009422640775040695938552,232516856104521100772132173303917615936235949327082608346407772007908733038079]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3432305128526539179851415133471808374476829389676909920478963399713820025226658183915242344523701797983214989497811626218120243149058140121554459945952892248212438832511501293541644491118272634454258928137234131601696816307865832828193722463260436812238036831355224893233561939788979561503127447295584659723434700131131227463768336535934040974340858548724005771788369689852447038985409843988269067545704817669626391942370615719394873207799814342466587267773778595013205820617025174821424269663587054323197610665487448066907431012166157595390284369195260364560649946977407639053085616358807084310691756072199091474328737792956042382532820801845676553346951722329102788754794587715279352031510394268257212974919907694375588153857131546849719032354729298054229924638948362910664978319329040532094126014178742223711910464141566973441139143426794835999405415965881206055496239872415001679822737678726066546446661097554540798345235765121658161187153732238783582119973693762658501673353056162130540358921167599504823026948975798387435546095273146032852720034827110692571532472787582720482611301845140044731942117484461710655941987894259730602011105369594303463618622229249547267804246100128298739617228453577702923004431386350085585044353183207388122074236942767520614249520454824874898526689819578845091786123643499210257729030747695379317906776017235632417687607341107584226744426758424779177130812167036499610416368375675349018144807566410536121087412291982456555652142726224704993528998466106580164472244398437764841492987925328718820591794544631853877813145605457224489931870319525829743245331281972164369570006526282100449993935221653656945349461538287792279031718191546336004351872373069781933464408528603188251830303373632634127818015001535107058164879952859964075989213971711252729063082479595767836381110463255450055686543795745739759485586922833300136137474678418807110963882563189499518958810536557890923922953564473718805124556975801340941341880700883882931436272011794816267559693912271009038341953880177083792351106642114539883802066880781789853943552373217418716054619026274188546423235830508157009957129565368011904450254784439313890925725943174484656954338492641253507712989568408344021727773884277544616628121195234646758120930734645157134762591479548438016504155064325952519899730558312532452428951933133866237289189575438217018144518538871622948303150213863669137908562348373371152032429217733097747528860143822379324536483149268490599479262590815250852385939089480469869600576741058548603028937093107750160045776145488920083186124974588283245274083372364349186291679901245492311023177220378053158409366369026618893644457121638401493482978306532412626953814938793374228708797099934203277276967467377680879688449382986258296784702811182961420915906367475529458345949573616476692108072834627374419983830698028726887876603590325810458932601664442951118537948714422306461200934247933979974)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [127825732578393080617799469822177429202222788341786054065728519343244751599869855259045470,304684285785520988621418080,299847992139194518105271905,37192905966481296633442,12489854733686632744863739597915809468383669862,769330818173280226464545723979863747010802770309951079,10385851615278137120480061341609581,93911516584763439374611180398445653644933365902984,372367600248352166950612620,6302295194520946351938665531081976625791176946194532675214,769323144799105958475488584316868666936857586012925785,2069084293729183241472666051686196764880731,769324972345311108953754210206002110212119643083386716,11463808176851005664186511882557155144860315485,170824053538605655195945892285458558814,6302358062475511615197558570912372085966108393101342420831,93912453390292996394587953505039691195209777295202,6302310171989859556170734872498445368350742448757158588261,692809047034461256781460072685751284107677975589403894786007805806,93911516584763438887833352328657202670870382129007,769323144174646979297693997564960070532077045442555760,51628672060497167373797075983456722982060449741198828861009778,310731128330676405767253875,310727143257467144896130932,295011698492808666714124149,1399390646588257533411736849557232586993526,11463808193467167046536225578451020657248841591,93911516699104960962284698276572154635359054344056,1399390646588257527365189073927638806310777,769327895170005564658628107744830562220399235752669050,93911516584763438806703704238363598696459763855227,422939871611887217273021982290809037776049776242780070203937402748,93911516715438514574489744522814135792083928493949,11463840865226689511217492697511970279217573758,769323144754564357775492210943419367793763331350081409,11463808193467167046536225578451031652365119362,11463808176851411451047213162059731471164649354,769326799043777566481845222031239750965868742003011467,11463938869209415109287127861996439102559760268,769323144174646979297693997557704597098962409072504717,2228552016921553686429570740110,769323143862409321935069604829009135390738832946507663,6302295194520634108834126012025463873920143416867096506256,6302295194520634059820169487601566236252068254831606673297,51628868219926398341386313390366749644434866740183703448072082,85080734143377150074437397927974023059,11463927981502901436958715296786228663859687316,1399405270692458642837227812616414942343061,11463808176851654839955203427187082684620222358,170824053538605655195945892285458558871,1399406599920454427753100716423475222687640,1399390646588336772454583490389105307955097,93912141228885471360037521073141784653404405378970,233350282811790696022486939,11463911643959009036707333907702816542259818396,93911516584766097992980877766837604132135508520861,93911516584763438401005994567596328458136621297567,51628402233513034218046829107046107761853072085095868667834273,5068976840456377446371416784914747337320827780260400381754718798098339,11463808176851005664175626384317481171058831268,11463808176851005664175624317381416194021928869,11463808176851005664175626384317481173206314918,11463808176851005664175624317309325609802772391,11463808176851005664175626384317481174280056744,939944692438243164853480939475865882749888766225067945,11463808176851005664175624317993872754236895146,7013468918146169797935176387884282543677918079227741810603,11463808176851005664175624317093152824467369900,11463808176851005664175624317039085442904666029,7013468918146169797935176387884243855395143078502648459182,11463808176851005664175624317957885741612707759,11463808176851005664175624317957885741612511152,11463808176851005664175626384317551550540427185,11463808176851005664175624317957843957217734578,11463808176851005664175624317039076646274576307,11463808176851005664175624317813728766994395060,9367382068916175084373597421735750157247978796704121368501,51628402233513034218046828441701863830212083262531185263914934,3464761277058938285487004945315414357886642917809874592376598787927991,5621571819972005335964386885267639246720644000265645728518203792043963,51628402233513034218046829107046028499834879595497250075094972,9367382068916175084373597421735750157838364685649222971325,6302295194520634059820169487601575911791398381729363668926,57454337377453422984684964969547725681532670334794004561342399,86178354918582874159997537370146205261143002132967150173401024,6302295194520634059820169487561952156765769460721283674049,33352703071116030343340306576853658948577441628867443492777654685278973890,7700026920454088006479715856186293311634770811899880583107,6302295194520634059820169568731204650858695898628990349252,51628402233513034218046829107046028514341989430879397241335749,422939871096938776314239624046251267378685246077812582044952571846,422939871562847357406838076375391477749828787143405048429905588167,256942081009584930591204121710738258593577860422647346175421598125408473198536,7700026920454088006479715856107065149415672426870084644809,422939871096938776314239624046251267348971057913972105859504156618,9367382068916175084373597421735750157838274556486097448907,57454337377453422984684964969548042597811718784578067899133900,6302295194520634059820169487601566231824687514565353451469,3464723424026122455566250464892760430229540959219283381000173261565902,28383014289621995155998728193531006012343581011575453072578043172669239247,6302295194520634059820169487561952151157851156127287128016,187012601233336588289231206855742776154713665091545427439141898810758939273377391877861329,422939871096938776314239607703389813433232598099672791596590215122,422939871096938776314239591375155384841201624336448388400509923284,7700026920454088006479715856047617431161942651834694250453,1236267072410358393325114446678757698127699522226139094,3464723424026122455566250955509134859483313295638885981561645976399831,5351972353300498938017716734397442939984322142559438258687538591870936,6302295197444083431071662551228195504647754928174975561689,11463873534994966338619744465487023199028129755,7405787776607837345674913226834781037497483198161641582556,6302295194520678737549771450875573317361419188699422666720,51628402233513034708734020816393572341690099884750469948911586,12783594566490478470455462851936084613064969613240694540858465876168037546234787220698615702794239]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 34514217254183144683483393642089433695993411854321031327095019691827567205989949974813893163983985485891545538584407872263643471934026032280445471232434252635961185928466776771782548344007040734043951005986665462143886584519053156764804858182694049077867299679260848497637016857184655792061425399727489820538443796849049126796814078699201295374909226905000585640454392874933031587864449985848910625086626091081802965831351443509439669980699374088414355347700007619240972379786314220897444875185230872577763995132700066872432825214080557928500532691342456028466814049690050041021141227288353741107881669685245225828614153522282628300886233281507096955874252148721483069673980839719061135260118331473910296186137805297263668355545539198657350122977614998459983101458266959475676509849058398189889668851553526796038005882735668816118181656383477844009765909001238805430755170222757288851508604784688796000298645279252496437086290016593961817756539561702708234538766590804613410708281009309325547017428553516487039216724744669249319614312826663429989917876993360373469920162633158684056294019324909269725254035191439055470509474638525216680253265166261684940067033879198473713580893982981735525535692521194034533759577754484996592016293655980509537039503958869991644602034914625952375955009131109513235159418404790650974258529125580691682304567894591608173345792169717743342650378034417479217931599468857486519842701972262738557834114260384530923374332159709091659030722109140113738646036098419164768165832356241138254190686810371337232270425996977167223914081155422378225143969627450685052643393005884448730599227676079478383860025889287668233156211220020679101423571700395460822151128932314445174257002452075945440347527270285018046743668517973677781046744411826536166050462875383345177951282496432061312768142171970421733377199329987588796793038123563653326099249083752206140759833941231806007369982137097033960223696258155226753344725682331275658127832164448336467906661837333447965117264904576320824014495965022257098993523162477324624927277664560576046505875656933641343972302433047338590638804326943208563615414118947839274364193051831392042137721619498309189521301119987771395811359493123364493817244152487924333293109090320547583960232776330957009368940629323220525677112828828856937927004591615789310916831193888542544252699532748023170060628579465481281103218708303568408565908890919973435358253073169637791484192894232990599138284471800600024611784570012873128470295072591373058100661277990351213960293904936939369066027207621466690558987163470647196125463371456461288382449772534402328578446607083868662954795992833574860494760361929570919774951737450103265098082195810990143879028145105602081760365332156386359811878284321213173949216713352169803324826964863156000512210003737778016149613529626934832988406961626486492340999164431912440349318142141084694693327180374557246175987816192629604283107785225593826813908998175280592843491833222583633124538304273282132988514593163795809948935893778556089105732862158913423762819134109123955745982922669727765058770296749918113900055398247849363977420824453292386813778399172295892589835636441475099105288131388579311095051029603538848648811154929711805275235910575676525530434522682484347081397280207315066825933364781537161900179531544506)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93912096578369819417839858445907238644492627488852,93911516584763439293481534726151262817188549374112,232513653060588323644073965313980908979032337468009723593471601161243632349439,422939871096938776314239624046251267378681615167544484102887354772,422939871096938780699324507860622198692617095431408573060507152794,696982703574217565228836695883056333894108,21614096177857108213063346290821634555009529927155640513138771761536585242056310534628,960947837332125624989447652729092385356398388945273335880805249468752457002675881280448821507968339980783,6899605434328206704206201622371127473598620028847094968134003085947905623885575757918676254453898056909337077,189495756799250096535447790122135148983832781846493537766149492030400343660607372016923135]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 38012927650241636482095783058517353164737621933083403644224403025269543703031086800446336150222454762049256114815006137725286232834769827265486086999942603650304354841450692537328083480700549485169930203571505387943216827865842801558028437221443261005035012954959966603077389418212022932984588457779982600375515770600136560000219795740588120357024827661502777028747083878058547441178985808131517489313373463986663414803302002977467205316503943079840287743390603476281786426512997684283901461187703567681210551625467055599698762699017407416679398238801441029582315288483887885279954261981529849776632263824842474907066911057482605775238766535510834576587730937556761384428053648612679902926923720976327496637921929554155580103144893255478056884741415575558541518582027132886220351357230277188849378865210352703797414984697797129172428808552403974003249793458433282244569116880482787102945743536810798618606943854250225424332759948457242758892786891653076952328156175010943561214940942122566766983553758770949607104891721624744850452172437677869586699573350987272954635814316012634892452856603938021358869456684981871824103493529741115903002840610256501365870670066502223740413301393748807819749325453001797632390715756494198793746963068658840132706096674565839374082205938788147170730220253605054575922967462289234215705251631804829480862752991729360055517928886252334315224370731825554408137750523467990003166728385856360245852179975150522634630610056316995297557704994524710008714737539282940590363968055630121318564503749408733978807578909187200692984531807436603814852816432280445696030370533443706174327477490705629199779928726405666593021035927951543191763731175608601910018958261132654325778304720537409002588471458349363563606493859610892203942940167955435371012034453357748092359383303629210418319699421961877928458130420549755401306764017378951339406678396097209503828017095691213685282380202681117534256001037092129372752163452509610582783511145879933645143371343775032552073262354587223162325134178010441942873766190791809871122916862770548659343589477462747027087621509196867433183681023767878004458071057863546091603419682557999206824158017161243909239794398416394684178872653212663931549620368927090551028073198696998210380585580100872153877457861279817335002781528567162397578499867366289339024855041294796958909957858738896480795903485711628462927824653790310141991175618604909346923986630602508964250833927389526453375608864369925619366439727690883092274847679159280629386375432836601665998080244238333617039526583193884224019472467514199791521857781022073024862704770750444869056829829312297288019281189028592658275223157066097911083171666942486815823496912558384777984174066283606064980435086601633898488601648846244824009754760409386109109213)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [769330087422608580277913271323723531219023554355278448,6302295194520634059820169487561952151157851162728383558257,422939871096938776314239624042262853145321537223298678594804167285,6302322146074201597527790310956562415328705692956901126775,422944893636650309839022501245777147026125546578462910331267461800,10973120997769486507985186316298375037090181810,696982703249669319147487277569156067078835,1399390646588257527365188515281155373576930,37193103907136902574820,422945295861559947663586596642799051123057266749715499064040010471,51628402233513034441125078436054395034422301039717929544757993,28383378339413189355602750666547536334524407427374903002616456738621010710,28485069869609223140175,302259940063625287484388176,232514095203758095546630143665232724277788254035901213484068672003270297400249,11463808176851411451032704133636794481371952070,11463808176851005664184093145420173749993747401,6302295194520634059820169487601575911791110177740685226954,769323143862382087380392040675032228370412514111828948,127825732719205308933514106072410766931396512328604251786729730262342551622997206274683876,769323143862382087380392040675033409178326959915971583]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 886448841704562056852582676826939576156154765310548079330794944801347317580925338167896650729002244674221486986834973265889278344069669207943177976537945465459239401401635547130944112794366519855489586979183393352981261039636666955788630764216883798496445417541390072967346032463112736150064533016345151261666050186476304653490497769037997727938419555420600686166191321738050112872375345065568024959035410500930261224072540549281397841457735718539989325867489116435024077246636104542798951626920715125291436452820225033606666127757698499506983729476120046473456620098506643424893434811256178297219586769488219546045967924902655771836409803525126586576690596001490906665868363929325963671552993618960507308585342614229998129122748715219140524977720548431231280668798588974780571550337309490018378808763957558480835689443921610249674397951705879002426394771870165893597796075408605206928740471844153675932657900915938362799631697426497396484619585762736635098756558427014054313441902799614320750330996973104455519987005942399369833889311235517492030536030050130230706091269077912034700702940432349935665247265457614982089441939484557304563816514885681895959729828270752270611428323012868578231480051240698586474831745399021377478509879121346392551361106445405637242818530715767363969909131795351157547794252769217265153790887852567976227128840110120461376854692676650290058800185603717589812724697747404083647355903331976094998459126215065877618097554744618598712381966230761289191718198815142697551281175038082609063612967388729098962552472526179008736697404885394827044795994087259223997791472370536917613172248416121152131387263483412543758896607154452624503289733294426307808188186199574664998618402726083380073452942688954884863243551656415319432930371390487119173099414964083318686486486143996425216288091179545005611590477209699832094896112373135950931347323455601646387593385945021668306673521270468295296819907772052526461194552838846881395518229092455791263631994503541301042317360674747159131118768361324404772265255093600868787855457890621056601848368056649186458401974571103046400460541368541135570657503353560063689903596306843849944570141531312741142139948860473605764806501439588831425645711151027684275516927726912529441884699306091429154318920554197252585109189539442095819005025592382397303163174732203425537090164799518214338576289967358905101158808595205421060616433347851015554856098409215421062187616354451123928557856938463883612808885500729060452264647064820107038535737317038715797106490493876656303371645333790876867121529370004200325706933848572187067960013701782926253583618659694630326454220428452834784196170973214902976866962856425568928761003400925713546719870151936445582344849799971263145401448887297827226765080469940879668541405283060477549096957030275230145592469170285743108476771268375820087870196)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [70273840993089950362113676060184444080818927551221811266785195169225339022278013871360519281938936985,343786147937572077158882360472370292816757214022804872373193451619726951330972,189995812262150080717723734531672856487662306992186994395572966495365859850060808671474850,1399390646588257527365189163933642133517572,11463808176851005664175630073666284917047080419,1399390646588257527366517455680325077579236,11463808176851005664186510996338626938325087727,1399390646588297158373326358279682163881460,1904751845872366512178448417470290465129873230721663700040278546512408250163967487]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2836734948277580646322275746578043590188288625826724888241579080958485866066281826455696037678309994060780170977317820587614833255704620032658820093861368100838698439762022096412373678850785383087882916613224486939639697586308040936533176097345590095105853661870806957059128960085344169764018386013509287068635775533384335664575772050569084137006964281265809408828646960330534408459271649695172855194890611396493397109611368138612342929605527466031674242079595854592381532166480324959175936367648393682118247210068344734906690019330010222233546513967060800502994932188124067804468895787792809382996000592728842197775601879804754698126902750226833006718382774421952540109506674818850560737408152507016826698819815867858428296543761385539522956409851909868852052584107120172713396989663193505596107508617642021993734228722645491938979571113736389480636175936720776578877675911285454195816452469323900244721441791422951767398602713795519118417291017853664556912070175756520728322861008436721149754161543639679813906725429373046191100548049620094313289875540193359506495704786686591764754358093684254066533983637917151151389462781036275797922760729373870770654036988385639357439905304722875346715163223857948771516903490896306728136703676874639521430776032441322918093088467598533537476310310304067981407311564863522284082934971851917650613999163829835654171154651309544943307723340852003068175495749828175487110163722447848987587008712415485800665341379707192354300819402548645343103761509590681857312659616519550672573097566612302000353274755338663016856076292633900171739201942952209845900694755696382125362073832452495816278044099968929248064035769511665090907690497389150594146463986295445364483276730903835264163485337790266045293695168006518039339438410503653623032358326559044964346179999673916879292530876847044064118924704345160005820207870414001582594020910807430131453192615043292289407592264067814758346105702897362090612373695539581111614837788694775491096461677333228981778037899556224325970101321147202386594001661907399341575908557628030421926453592643187950855119506082300185028404205997800645558194672024032832439198189337594452534832782133816559531081909301505896075001482906198440338335599467183529215124360357930376190390493141883905554174775351986837071987177097848286473614532304979044793956383248605026206425726244489116828449839844533607445211805076999740804514776174468142112653898939312444451397042687936815209887707228673152647670845493124071878802616734485701077828883542250471694583558757140820789489544024998564677860327668481288356933743673169853813052976839573258557800541549726744684663342221086057356055125530251026099518269083479113492880951930577846822962999769214400612953963455988581638083807435936303465765167854337667222392721)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1399390646588257527365189217976837661800348,1399390646588257540665291767179020563003293,1399390646588287254853012075149507276715934,1399405935306456535295164264506750942984095,1399408593762448105126910072129667596695456,1399390646588257533411736849491243904153505,1399390646588257527365189073861649585682338,11463808176851005713708948271284618981501450147,93912542593273789949143332929249709574524344088485,1532001261424656413825676181975267060384798243429250012626962939979276968520993946254543730598,1399390646588287254853012075237482970888165,11463808176851005664175630073918607460444551145,51628402233513034218046845058025505526883169069129114194425846,93911516584765433378864127343633233894292885747711]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 13058112421055509002917301737775081905956612908111961936517172572460404154502796901879674443483571044005446244509589634891794528199896061164334185406261264838069527072877725753902954229587810927387390627004008212589663769023033922164627521532995685002314982012347031702297630192101717590220397930808837894225273915314951534899221587189828225095074439887255340655032205959081004238173344464885695254643427238663662091675865713921259257261993771270913627973091149242686949327570887778241735617934080486395873417815598527346186772256081155404270310146643589315294021994400043276070512474288573784786792526480783877565605983442857267235114992738045722190207232472374509687271986395833846154875231088146858189874274548054999381265437076713432377784537538313613100464846511277427011298926471771166817316790987049144958498842978761898568179018266505164127867500285140857790193313032216124065054453192113804680596271819608167453261326846961758866103169185411691538555363633242717256935703045780122638562609801582542762737531742146468324120278483406479580787493716702079876783499852566280047393077864364784852373122414529076168686322520793653967529171248765135573113035065716920856880262559453659839759275522041330427960455053530815978636996106421429123738503074712379482041504565473960864970116350038506859262041995747540673667335579534225499056945376631309318990083833591509479385808066728759338416479781832659736973999502395844133616449865248400621872419811582041717147465849317439003513072178435205225690162925055735057086070841860315100081367851257941942081151058891974387758063350146452192388615689382732367600812969571184700471317315574948224749981392085539276069653461596734528842875475035545510500062057090723150370525238236579009310540720534009682656942176554522576360385412222607715531341716274587651232441196571472944978873375274599672374062282858671997539324575935721016274659676112024515599482097821989739504009619070251323231112899790619678086714568617899724071288962843098697464436176806747537971195788143830307551102181831045545886400895099633922273558117998975384425930890351546369182203909435274949831357527498414963375848513984140670590378337335734993261108094030871419121507599281826653587302178566009816445370300854549826602157222133399833908449734752412099639260742659616728314214606227324740510378491206579629177563230458104577371550200222585567228826802932631678059783187871273528621700056121035138568788167256639934413605779642504431976418638867148705435669751990806579531485948424194462440290580794126344135579221339825326533695589439934069655687519733745543872296154957396010945346198235545893267492989139563329123610349431564097455753461262245355510803887362774757787773202421914467737142682970829272782334580116838732388142675443899376143395509362922895525943467979015110018092183533359400139246712830618260115570649406896836463256273336010408)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20852545597974323144036360312469562]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 59 s20 14336 (Replay.Compact.unpack 59 14336 46453194595525215969770499712747880459119630561369251574881116169489659161725047559427065826562506487270416698878049875405601050027223774497980577504912131080863242681805853656247087038082468492070908929361072282341195766509154846464404884894427400374528019425219561332381008957094647503178366674769079519378054876966447670804061)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194009713790190316684873162238456033952106904611089819893760 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14394
  rw [show get s21 14394 = 231584178528552284194009713790190316684873162238456033952106904611089819893760 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194009713790190316684873162238456033952106904611089819893760 : Nat).testBit i → i=44 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194009713790190316684873162238456033952106904611089819893760 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194009713790190316684873162238456033952106904611089819893760 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194009713790190316684873162238456033952106904611089819893760 : Nat).testBit i.val → i.val=44 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
